// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The processes of pinners.h.
#include "pinners.h"

#include <sched.h>
#include <sys/socket.h>
#include <sys/wait.h>

#include <climits>
#include <ctime>
#include <mutex>
#include <thread>

#include "arena.h"
#include "files.h"

namespace {

struct Opening {
  int device;
  cpu_set_t cpus;
};

struct Order : Stretch {
  char path[PATH_MAX];
};

std::vector<int> sockets;  // the prover's ends
std::vector<pid_t> children;
u8 *arena;                 // a pinner's view of its card's

constexpr i64 OPEN = -1, ADOPT = -2, DROP = -3;  // orders about the arena

// Sends or receives a file descriptor.
int pass(int socket, int file = -1) {
  alignas(cmsghdr) char room[CMSG_SPACE(sizeof file)] = {}, letter = 0;
  iovec body{&letter, 1};
  msghdr message{.msg_iov = &body, .msg_iovlen = 1, .msg_control = room, .msg_controllen = sizeof room};
  cmsghdr *head = CMSG_FIRSTHDR(&message);
  head->cmsg_len = CMSG_LEN(sizeof file), head->cmsg_level = SOL_SOCKET, head->cmsg_type = SCM_RIGHTS;
  memcpy(CMSG_DATA(head), &file, sizeof file);
  REQUIRE((file < 0 ? recvmsg(socket, &message, MSG_CMSG_CLOEXEC) : sendmsg(socket, &message, MSG_NOSIGNAL)) == 1);
  memcpy(&file, CMSG_DATA(head), sizeof file);
  return file;
}

u8 *pages(const std::string &path) {
  static std::mutex turn;
  static std::map<std::string, u8 *> files;
  std::lock_guard lock(turn);
  return files[path] ? files[path] : files[path] = File(path).map();
}

void serve(int socket, int device) {
  cudaStream_t stream;
  CUDA(cudaSetDevice(device));
  CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
  for (Order o; recv(socket, &o, sizeof o, 0) == sizeof o; send(socket, "", 1, MSG_NOSIGNAL)) {
    if (o.bytes == OPEN) {
      cudaIpcMemHandle_t handle;
      memcpy(&handle, o.path, sizeof handle);
      CUDA(cudaIpcOpenMemHandle((void **)&arena, handle, cudaIpcMemLazyEnablePeerAccess));
    }
    if (o.bytes == ADOPT) send(socket, "", 1, MSG_NOSIGNAL), arena = (u8 *)mapped->adopt(device, o.offset, pass(socket));
    if (o.bytes == DROP) mapped->release();
    if (o.bytes < 0) continue;
    u8 *from = pages(o.path) + o.offset;
    if (o.place < 0) {
      if (madvise(from, o.bytes, MADV_POPULATE_READ)) fail("can't read %s: %s", o.path, strerror(errno));
      CUDA(cudaHostRegister(from, o.bytes, cudaHostRegisterReadOnly));
      continue;
    }
    if (o.line == o.pitch && o.line == o.stride) CUDA(cudaMemcpyAsync(arena + o.place, from, o.bytes, cudaMemcpyHostToDevice, stream));
    else CUDA(cudaMemcpy2DAsync(arena + o.place, o.pitch, from, o.stride, o.line, o.bytes / o.line, cudaMemcpyHostToDevice, stream));
    // If these threads spun too, no CPU would be idle, and other programs would take the cards' own.
    while (o.bytes >> 20 && cudaStreamQuery(stream) == cudaErrorNotReady) usleep(200);
    CUDA(cudaStreamSynchronize(stream));
  }
}

void pinner(const std::vector<int> &own) {
  Opening opening;
  if (recv(own[0], &opening, sizeof opening, 0) != sizeof opening) return;
  sched_setaffinity(0, sizeof opening.cpus, &opening.cpus);
  CUDA(cudaSetDevice(opening.device));
  CUDA(cudaDeviceSetLimit(cudaLimitStackSize, 0));  // It runs no kernel.
  std::vector<std::jthread> threads;
  for (int socket : own) threads.emplace_back(serve, socket, opening.device);
  threads.clear();
  if (arena && !mapped->bytes) CUDA(cudaIpcCloseMemHandle(arena));
  for (int socket : own) close(socket);
}

}  // namespace

void startPinners() {
  for (int card = 0; card < MAX_CARDS; card++) {
    std::vector<int> own;
    for (int ends[2]; own.size() < UPLOAD_THREADS; sockets.push_back(ends[0]), own.push_back(ends[1]))
      REQUIRE(!socketpair(AF_UNIX, SOCK_SEQPACKET | SOCK_CLOEXEC, 0, ends));
    const pid_t child = fork();
    REQUIRE(child >= 0);
    for (int socket : child ? own : sockets) close(socket);
    if (!child) sockets.clear(), pinner(own), _exit(0);
    children.push_back(child);
  }
}

void openPinner(const Card &c) {
  Opening opening;
  CUDA(cudaGetDevice(&opening.device));
  std::jthread([&] { c.pinHelper(), sched_getaffinity(0, sizeof opening.cpus, &opening.cpus); }).join();
  send(sockets[c.id * UPLOAD_THREADS], &opening, sizeof opening, MSG_NOSIGNAL);
}

void askPinner(const Card &c, int thread, const std::string &path, const Stretch &stretch) {
  const int socket = sockets[c.id * UPLOAD_THREADS + thread];
  Order order{stretch};
  path.copy(order.path, PATH_MAX - 1);
  if (send(socket, &order, sizeof order, MSG_NOSIGNAL) < 0 || recv(socket, order.path, 1, 0) != 1) fail("the pinner of card %d has stopped", c.id);
}

void hideArena(const Card &c) { askPinner(c, 0, "", {0, DROP}); }

void showArena(const Card &c) {
  if (const Mapped &own = mapped[c.id]; own.bytes) {
    const int socket = sockets[c.id * UPLOAD_THREADS];
    char done;
    askPinner(c, 0, "", {(i64)own.bytes, ADOPT}), close(pass(socket, own.share()));
    if (recv(socket, &done, 1, 0) != 1) fail("the pinner of card %d has stopped", c.id);
    return;
  }
  cudaIpcMemHandle_t handle;
  CUDA(cudaIpcGetMemHandle(&handle, c.arenas[c.id]));
  askPinner(c, 0, {handle.reserved, sizeof handle}, {0, OPEN});
}

static bool hangs() { return fputs("a helper that pins weights hangs, and keeps its card\n", stderr), false; }

bool dismissPinners() {
  for (int socket : sockets) shutdown(socket, SHUT_WR);
  const time_t end = time(nullptr) + 300;
  for (char none; int socket : sockets)
    for (; recv(socket, &none, 1, MSG_DONTWAIT) < 0 && errno == EAGAIN; usleep(1000))
      if (time(nullptr) > end) return hangs();
  return true;
}

// This waits long. One that hangs gets no signal, since its card may be at work.
bool stopPinners() {
  for (int socket : sockets) shutdown(socket, SHUT_WR);
  const time_t end = time(nullptr) + 600;
  for (pid_t child : children)
    for (; !waitpid(child, nullptr, WNOHANG); usleep(1000))
      if (time(nullptr) > end) return hangs();
  return true;
}
