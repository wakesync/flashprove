// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// From the cards to the host: mail, the transcript, proofs of work and the proof. The instructions work and send (spec/MACHINE.md, sections 1 and 4).
#include <cstring>
#include <future>

#include "care.h"
#include "runtime.h"

#ifdef CHAIN
u64 searchTogether(Card &c, int bits);  // chain/search.cu

#endif
namespace {

constexpr int RING = 64;
constexpr size_t FETCH_BYTES = 32 << 20;
constexpr int CARD_WORK = 15;  // from this many bits on, the cards search

struct alignas(128) Mailbox {
  volatile u64 flag;
  Fe data[Mail::CAPACITY];
};

Mailbox *mailboxes[MAX_CARDS];
std::vector<u8 *> proofs;  // one goes to its file while the next is made; with --defer a third waits between them
u8 *fetched;
thread_local u8 *proof;
size_t proofRoom;
alignas(64) std::atomic<u64> worksFound;
thread_local size_t proofLength, lengthAtMail[RING], lengthBeforeWriter;
thread_local const Line *writer;  // the latest
struct alignas(64) {
  std::atomic<size_t> bytes;  // Mail comes after all that a card's earlier lines write to the proof.
} written[MAX_CARDS];
thread_local u64 tickets, fetches, works;

__global__ void deliver(uint4 *to, const uint4 *from, size_t n, Mail mail) {
  for (size_t i = threadIdx.x; i < n; i += blockDim.x) to[i] = from[i];
  __syncthreads();
  if (threadIdx.x == 0) mail.post();
}

// Brings the bytes of every card, or of the first, to pinned memory that all threads share.
void gather(Card &c, u8 *to, const void *from, size_t bytes, bool each) {
  Mail mail = c.mail();
  if (each) to += c.id * bytes;
  if (!each && c.id) bytes = 0;
  if (bytes > 32768 || ((size_t)to | (size_t)from | bytes) % 16) {
    CUDA(cudaMemcpyAsync(to, from, bytes, cudaMemcpyDeviceToHost, c.stream));
    bytes = 0;
  }
  deliver<<<1, 256, 0, c.stream>>>((uint4 *)to, (const uint4 *)from, bytes / 16, mail);
  for (int k = 0; k < c.cards; k++) c.await(mail, k);
}

// Mails the complement of the least i for which the nonce base + i passes, or 0.
__global__ void searchKernel(Digest s, u64 mask, u64 base, u32 first, Control *control, Mail mail) {
  u32 i = first + blockIdx.x * blockDim.x + threadIdx.x;
  if (!(hashNumber(s, base + i, TAG_WORK).w[0] & mask)) atomicMax(&control->nonce, ~i), __threadfence();
  __syncthreads();
  if (threadIdx.x || atomicInc(&control->blocks, gridDim.x - 1) != gridDim.x - 1) return;
  __threadfence();
  mail.data[0] = Fe{atomicExch(&control->nonce, 0)};
  mail.post();
}

u64 searchOnCards(Card &c, int bits) {
#ifdef CHAIN
  if (bits > 22) return searchTogether(c, bits);
#endif
  const u64 share = std::max((2ull << std::min(bits, 23)) / c.cards, std::min((8ull << bits) / c.cards, 1ull << 15)), bound = 512ull << bits;
  u64 least = bound;
  for (u64 base = 0; base < bound && least == bound; base += share * c.cards) {
    Mail mail = c.mail();
    searchKernel<<<share / 128, 128, 0, c.stream>>>(c.transcript.s, (1ull << bits) - 1, base, share * c.id, (Control *)c.arenas[c.id], mail);
    for (int k = 0; k < c.cards; k++)
      if (u32 found = c.await(mail, k)->lo) least = std::min(least, base + ~found);
  }
  return least;
}

}  // namespace

void openTranscript(Card &c) {
  CUDA(cudaHostAlloc(&mailboxes[c.id], RING * sizeof(Mailbox), cudaHostAllocPortable));
  for (int i = 0; i < RING; i++) mailboxes[c.id][i].flag = 0;
  wipeOnHost(c.id, [own = mailboxes[c.id]] {
    for (int i = 0; i < RING; i++) explicit_bzero(own[i].data, sizeof own[i].data);
  });
  if (c.id) return;
  proofRoom = program.proofBound();
  proofs.resize(given("batches") ? 2 + given("defer") : 1);
  for (u8 *&room : proofs) CUDA(cudaHostAlloc(&room, proofRoom + 8, cudaHostAllocPortable));
  CUDA(cudaHostAlloc(&fetched, 2 * FETCH_BYTES, cudaHostAllocPortable)), wipeOnHost(c, fetched, 2 * FETCH_BYTES);
}

void restartTranscript(Card &c) {
  const Octets options = program.optionBytes();
  proof = proofs[c.batch % proofs.size()] + 8 - options.size();  // so that what follows them is aligned to words
  written[c.id].bytes = proofLength = c.fillers = 0, c.transcript = {};
  c.write(options.data(), options.size());
}

std::string_view proofSoFar() { return {(char *)proof, proofLength}; }

size_t finalBytes() {
  size_t least = SIZE_MAX;
  for (int k = 0; k < program.cards; k++) least = std::min<size_t>(least, written[k].bytes);
  return least;
}

void rewindProof(size_t length) { proofLength = length; }

Mail Card::mail() {
  if (++tickets % (RING / 4) == 0) hostBarrier();  // so that no thread laps another
  Mailbox &box = mailboxes[id][tickets % RING];
  lengthAtMail[tickets % RING] = writer == currentLine ? lengthBeforeWriter : proofLength;
  return {box.data, &box.flag, tickets};
}

const Fe *Card::await(const Mail &m, int card) {
  Mailbox &box = mailboxes[card][m.ticket % RING];
  spinUntil(*this, [&] { return box.flag == m.ticket; });
  std::atomic_thread_fence(std::memory_order_acquire);
  if (card == id) written[id].bytes.store(lengthAtMail[m.ticket % RING], std::memory_order_release);
  return box.data;
}

const u8 *Card::fetch(const void *device, size_t bytes, bool each) {
  REQUIRE(bytes * (each ? cards : 1) <= FETCH_BYTES);
  u8 *to = fetched + fetches++ % 2 * FETCH_BYTES;
  gather(*this, to, device, bytes, each);
  return to;
}

void Card::help(std::function<void()> job) {
  atEnd([done = std::async(std::launch::async, [=, this] { pinHelper(), job(); }).share()] { Waiting{}, done.get(); });
}

u8 *Card::reserve(size_t n) {
  if (writer != currentLine) writer = currentLine, lengthBeforeWriter = proofLength;
  proofLength += n;
  REQUIRE(proofLength <= proofRoom);
  return proof + proofLength - n;
}

void Card::write(const void *bytes, size_t n) {
  u8 *to = reserve(n);
  if (id == 0) memcpy(to, bytes, n);
}

void Card::work(int bits) {
  REQUIRE(bits <= 30);
  if (!bits) return transcript.toss("");
  transcript.flush();
  u64 nonce = bits >= CARD_WORK ? searchOnCards(*this, bits) : id == 0 ? searchOnHost(transcript.s, bits) : 0;
  nonce = std::min<u64>(nonce, (512ull << bits) - 1);
  u8 *place = reserve(8);
  works++;
  if (id == 0) {
    memcpy(place, &nonce, 8);
    worksFound.store(works, std::memory_order_release);
  } else if (bits < CARD_WORK) {
    spinUntil(*this, [] { return worksFound >= works; });
    memcpy(&nonce, place, 8);
  }
  transcript.toss(octets(nonce));
}

INSTRUCTION(work) {
  return [&c, bits = j["bits"].num()] { c.work(bits); };
}

INSTRUCTION(send) {
  View in = c.view(j["in"]);
  size_t bytes = j["n"].num() * sizeof(Fe), total = bytes * (in.b->each ? c.cards : 1);
  return [=, &c] {
    if (total <= 1 << 18) return c.send(c.fetch(in.p, bytes, in.b->each), total);
    u8 *place = c.reserve(total);
    gather(c, place, in.p, bytes, in.b->each);
    c.absorb(place, total);
  };
}
