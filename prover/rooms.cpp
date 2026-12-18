// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Large rooms of pinned host memory, taken in steps and watched.
//
#include <sys/mman.h>

#include <cmath>
#include <deque>
#include <fstream>
#include <mutex>
#include <thread>

#include "care.h"
#include "runtime.h"

namespace {

std::recursive_mutex pinning;
std::vector<std::pair<char *, size_t>> pinned;
std::mutex listing;
std::vector<char *> seenByKernels;

constexpr size_t STEP = 64 << 20, LARGE = 16ul << 30;
void touch(char *p, size_t bytes) { checkDeadline(), madvise(p, bytes, MADV_POPULATE_WRITE), Pinning::did(bytes / 2); }

}  // namespace

void *reserveRoom(size_t bytes) {
  void *p = mmap(nullptr, bytes, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
  if (p == MAP_FAILED) failCode = NO_ROOM, fail("the host has no room for %zu bytes", bytes);
  madvise(p, bytes, MADV_NOHUGEPAGE);
  return p;
}

// Near this thread's card. It doesn't ask for huge pages.
void *pinRoom(const Card &c, void *p, size_t bytes, size_t part) {
  const Pinning watched(bytes >= LARGE);
  for (size_t at = 0; at < bytes; at += STEP) touch((char *)p + at, std::min(STEP, bytes - at));
  for (size_t at = 0, n; at < bytes; at += n) {
    std::unique_lock lock(pinning);  // one at a time
    if (const cudaError_t e = cudaHostRegister((char *)p + at, n = part ? std::min(part, bytes - at) : bytes, cudaHostRegisterMapped)) lock.unlock(), CUDA(e);
    Pinning::did(n), pinned.emplace_back((char *)p + at, n);
  }
  wipeRoom(c, (char *)p, bytes, !part);
  return p;
}

void *Card::hostRoom(size_t bytes) const { return roomInParts(*this, bytes, 0); }

void *roomInParts(const Card &c, size_t bytes, size_t part) {
  if (c.sizing) return nullptr;
  int device, same;
  CUDA(cudaGetDevice(&device)), CUDA(cudaDeviceGetAttribute(&same, cudaDevAttrCanUseHostPointerForRegisteredMem, device));
  REQUIRE(same);
  char *p = pinnedRoom(c, bytes, part);
  std::lock_guard lock(listing);
  for (size_t at = 0; at < bytes; at += part ? part : bytes) seenByKernels.push_back(p + at);
  return p;
}

static std::atomic<int> pins, timedPins;
static std::atomic<size_t> pinnedSoFar;

// The number behind a word of a file.
static double stated(const char *path, const std::string &word) {
  std::ifstream file(path);
  const std::string all((std::istreambuf_iterator<char>(file)), {});
  const size_t at = all.find(word);
  return at == all.npos ? NAN : atof(&all[at + word.size()]);
}

[[gnu::weak]] bool pinsAreReal = true;  // but in the prover without cards

Pinning::Pinning(bool timed) : timed(timed) {
  static const bool watching = (std::thread([] {
    std::deque<size_t> seen;
    for (; pinsAreReal; sleep(1)) {
      if (pins && pinnedSoFar > 1e11 && (stated("/proc/meminfo", "MemAvailable:") < 150 << 20 || stated("/proc/pressure/memory", "full avg10=") > 40)) failCode = NO_ROOM, fail("the host is short of memory for pinning");
      if (!timedPins) seen.clear();
      else if (seen.push_back(pinnedSoFar); seen.size() > 30 && (seen.pop_front(), seen.back() - seen.front() < 15e9)) failCode = NO_ROOM, fail("pinning crawls: %.1f GB in 30 s", (seen.back() - seen.front()) / 1e9);
    }
  }).detach(), true);
  pins += watching, timedPins += timed;
}

// Every 5 s, until the flag is set: what is free on the cards and on the host.
void watchLoad(int cards, const std::atomic<bool> &over) {
  std::thread([=, &over] {
    for (const double start = now(); !over; sleep(5)) {
      std::string cardsFree;
      for (int k = 0; k < cards; k++) {
        size_t free = 0, all;
        cudaSetDevice(k), cudaMemGetInfo(&free, &all), cardsFree += " " + std::to_string(free >> 20);
      }
      printf("after %.0f s: pinned about %.0f GB, free MB on cards%s, free GB by node %.0f %.0f\n", now() - start, pinnedSoFar / 1.5e9, cardsFree.c_str(),
             stated("/sys/devices/system/node/node0/meminfo", "MemFree:") / 1e6, stated("/sys/devices/system/node/node1/meminfo", "MemFree:") / 1e6);
    }
  }).detach();
}
Pinning::~Pinning() { pins--, timedPins -= timed; }
void Pinning::did(size_t bytes) { pinnedSoFar += bytes; }
void Pinning::await() {
  while (pins) usleep(1000);
}

static thread_local std::vector<std::jthread> roomPinners;
void awaitRooms() {
  const Pinning watched;
  roomPinners.clear();
}

// One room, which six threads touch. It is ready after awaitRooms.
char *pinnedRoom(const Card &c, size_t bytes, size_t part) {
  char *p = (char *)reserveRoom(bytes);
  int device;
  CUDA(cudaGetDevice(&device));
  roomPinners.emplace_back([=, &c] {
    {
      const Pinning watched(bytes >= LARGE);
      std::vector<std::jthread> threads;
      for (size_t i = 0, piece = STEP; i < 6; i++)
        threads.emplace_back([=, &c] {
          c.pinHelper();
          for (size_t at = i * piece; at < bytes; at += 6 * piece) touch(p + at, std::min(piece, bytes - at));
        });
    }
    CUDA(cudaSetDevice(device));
    pinRoom(c, p, bytes, part);
  });
  return p;
}

// In parts. After a failure, kernels and copies may still come.
void releaseRooms(bool failed) {
  std::lock_guard lock(pinning);
  for (auto [p, bytes] : pinned) {
    if (failed && std::ranges::count(seenByKernels, p)) continue;
    cudaHostUnregister(p), usleep(bytes >> 28 ? 4000 : 0);
    for (size_t at = 0, part = 1 << 30; at < bytes && !failed; at += part) munmap(p + at, std::min(part, bytes - at));
  }
}
