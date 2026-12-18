// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// prove --test-cards: fills the cards' free memory, reads it back, copies between cards, and leaves zeros.
// The pattern takes two constants of splitmix64.
#include <ctime>
#include <thread>

#include "care.h"
#include "runtime.h"

namespace {

constexpr size_t PIECE = 1ul << 30, SPARE = 1ul << 30, WORDS = PIECE / sizeof(u64), SENT = WORDS / 4, CRUMB = 32 << 20;

__device__ u64 pattern(u64 seed, u64 i) {
  u64 x = (seed + i) * 0x9e3779b97f4a7c15ull;
  return (x ^ x >> 29) * 0xbf58476d1ce4e5b9ull;
}

__global__ void fill(u64 *to, size_t n, u64 seed, u64 flip) {
  for (size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x; i < n; i += (size_t)gridDim.x * blockDim.x) to[i] = pattern(seed, i) ^ flip;
}

__global__ void count(const u64 *from, size_t n, u64 seed, u64 flip, unsigned long long *wrong) {
  u32 own = 0;
  for (size_t i = blockIdx.x * (size_t)blockDim.x + threadIdx.x; i < n; i += (size_t)gridDim.x * blockDim.x) own += from[i] != (pattern(seed, i) ^ flip);
  if (own) atomicAdd(wrong, own);
}

struct Tested {
  std::vector<u64 *> pieces;
  unsigned long long *wrong, found;
  int ecc;
  bool shared;
};

u64 seedOf(int card, size_t piece) { return (u64)card << 56 | piece << 40; }

void each(int gpus, auto job) {
  std::vector<std::jthread> threads;
  for (int k = 0; k < gpus; k++) threads.emplace_back([=] { CUDA(cudaSetDevice(k)), job(k), CUDA(cudaDeviceSynchronize()); });
}

}  // namespace

static void stamp(const char *what) {
  const time_t second = time(nullptr);
  char text[32];
  strftime(text, sizeof text, "%FT%TZ", gmtime(&second));
  fprintf(stderr, "CARD TEST %s %s\n", what, text);
}

int testCards(int gpus, double most) {
  const double start = now();
  stamp("begins");
  std::vector<Tested> cards(gpus);
  each(gpus, [&](int k) {
    Tested &t = cards[k];
    CUDA(cudaDeviceGetAttribute(&t.ecc, cudaDevAttrEccEnabled, k));
    t.shared = cardIsShared();
    const double gigabytes = t.shared ? 0 : most;
    CUDA(cudaMalloc(&t.wrong, sizeof *t.wrong)), CUDA(cudaMemset(t.wrong, 0, sizeof *t.wrong));
    for (int other = 0; other < gpus; other++)
      if (other != k) CUDA(cudaDeviceEnablePeerAccess(other, 0));
    for (size_t free, total; t.pieces.size() < 2 || (t.pieces.size() + 1) * PIECE <= gigabytes * 1e9;) {
      CUDA(cudaMemGetInfo(&free, &total));
      if (free < PIECE + SPARE && t.pieces.size() >= 2) break;
      CUDA(cudaMalloc(&t.pieces.emplace_back(), PIECE));
    }
    for (u64 flip : {~0ull, 0ull}) {
      for (size_t p = 0; p < t.pieces.size(); p++) fill<<<1024, 512>>>(t.pieces[p], WORDS, seedOf(k, p), flip);
      for (size_t p = 0; p < t.pieces.size(); p++) count<<<1024, 512>>>(t.pieces[p], WORDS, seedOf(k, p), flip, t.wrong);
    }
    CUDA(cudaGetLastError());
  });
  each(gpus, [&](int k) {
    Tested &t = cards[k];
    for (int other = 0; other < gpus; other++) {
      if (other == k) continue;
      CUDA(cudaMemcpy(t.pieces[1], cards[other].pieces[0], SENT * sizeof(u64), cudaMemcpyDefault));
      count<<<1024, 512>>>(t.pieces[1], SENT, seedOf(other, 0), 0, t.wrong);
      count<<<1024, 512>>>(cards[other].pieces[0] + SENT, SENT, seedOf(other, 0) + SENT, 0, t.wrong);
    }
    CUDA(cudaGetLastError());
  });
  each(gpus, [&](int k) {
    Tested &t = cards[k];
    for (u64 *piece : t.pieces) CUDA(cudaMemset(piece, 0, PIECE));
    for (size_t free, total; most > 1e3 && !t.shared && (CUDA(cudaMemGetInfo(&free, &total)), free > 4 * CRUMB);) {
      void *rest;
      CUDA(cudaMalloc(&rest, CRUMB)), CUDA(cudaMemset(rest, 0, CRUMB));
    }
    CUDA(cudaMemcpy(&t.found, t.wrong, sizeof t.found, cudaMemcpyDefault));
  });
  stamp("ends");
  bool well = true;
  for (int k = 0; k < gpus; k++) {
    const Tested &t = cards[k];
    if (t.found) printf("card %d FAILS: %llu words came back wrong, an uncorrectable fault\n", k, t.found);
    else if (!t.ecc) printf("card %d FAILS: ECC is off\n", k);
    else if (t.shared) printf("card %d FAILS: another program holds memory, which wasn't tested\n", k);
    else printf("card %d is well: %.1f GB tested and cleared\n", k, t.pieces.size() * PIECE / 1e9);
    well &= !t.found && t.ecc && !t.shared;
  }
  printf("tested in %.1f s\n", now() - start);
  return !well;
}
