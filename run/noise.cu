// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The writer's sampler: the first largest of (logit rounded down + the noise of spec/ENDS.md section 2), in the proof's numbers.
// The noise is that of functions/ends/gumbel.py, which names its sources.
#include "../prover/hash.h"

namespace {

constexpr int THREADS = 128, TOKEN_BITS = 20;
constexpr u64 LAST = (1 << TOKEN_BITS) - 1;

// A seat of the server. Temperature 0 leaves its rows alone.
struct Seat {
  u64 seed[4];
  i64 temperature;
};

// The model's number of the proof's token v: a and b change places.
HD int moved(int v, int a, int b) { return v == a ? b : v == b ? a : v; }

__device__ Blake hashed(const Seat &seat, u32 position, u64 group) {
  const u64 message[16] = {seat.seed[0], seat.seed[1], seat.seed[2], seat.seed[3], position | group << 32, 64};
  Blake words;
  words.block(message, 41, true);
  return words;
}

__device__ u32 noiseOf(const Blake &words, int n, const u32 *table, u32 temperature) {
  const u32 word = words.h[n / 2] >> n % 2 * 32, low = min(word, ~word), k = min(low, 0x7fffffff - low), e = 32 - __clz(k);
  return table[low >> 30 << 15 | e << 10 | ((u64)k << 11 >> e) % 1024] * temperature >> 8;
}

__device__ unsigned long long keyOf(float logit, u32 noise, int v) { return u64((u32)__float2int_rd(logit * 1024) ^ 0x80000000u) + noise << TOKEN_BITS | LAST - v; }

__device__ void offer(unsigned long long key, unsigned long long *best) {
  for (int s = 16; s; s /= 2) key = max(key, __shfl_xor_sync(~0u, key, s));
  if (threadIdx.x % 32 == 0) atomicMax(best, key);
}

// A thread takes 16 tokens of one row. A key orders by the noisy logit, then by the smaller token. Masked tokens get none.
__global__ void __launch_bounds__(THREADS) bestKernel(const float *logits, i64 stride, int width, const i32 *seats, const i64 *positions,
                                                      const Seat *all, const u32 *table, const unsigned short *masked, int a, int b,
                                                      unsigned long long *best) {
  const int row = blockIdx.y, v = 16 * (blockIdx.x * THREADS + threadIdx.x);
  const Seat seat = all[seats[row]];
  if (!seat.temperature) return;  // the whole block
  unsigned long long key = 0;
  if (v < width) {
    const Blake words = hashed(seat, positions[row], v / 16);
    const float *x = logits + row * stride;
    const u32 shut = masked[v / 16];
    const bool plain = a / 16 != v / 16 && b / 16 != v / 16;
#pragma unroll
    for (int i = 0; i < 4; i++) {
      const float4 four = ((const float4 *)(x + v))[i];
      const float logit[4] = {four.x, four.y, four.z, four.w};
#pragma unroll
      for (int j = 0; j < 4; j++) {
        const int n = 4 * i + j;
        const unsigned long long own = keyOf(plain ? logit[j] : x[moved(v + n, a, b)], noiseOf(words, n, table, seat.temperature), v + n);
        key = max(key, shut >> n & 1 ? 0 : own);
      }
    }
  }
  offer(key, best + row);
}

// The winner gets a logit that greedy sampling can't miss.
__global__ void markKernel(float *logits, i64 stride, int rows, int a, int b, const unsigned long long *best) {
  const int row = blockIdx.x * blockDim.x + threadIdx.x;
  if (row < rows && best[row]) logits[row * stride + moved(LAST - best[row] % (LAST + 1), a, b)] = 1e30f;
}

}  // namespace

// All pointers are the card's, and best has one entry a row. Gives CUDA's error number, or -1 for a shape that it doesn't take.
extern "C" int pick(float *logits, i64 stride, int rows, int width, const i32 *seats, const i64 *positions, const void *all, const u32 *table,
                    const unsigned short *masked, int a, int b, unsigned long long *best, cudaStream_t stream) {
  if (rows < 1 || rows > 65535 || width < 16 || width % 16 || width > (int)LAST + 1 || stride < width || stride % 4 || (size_t)logits % 16) return -1;
  if (a < 0 || b < 0 || a >= width || b >= width) return -1;
  cudaMemsetAsync(best, 0, 8 * rows, stream);
  bestKernel<<<dim3((width / 16 + THREADS - 1) / THREADS, rows), THREADS, 0, stream>>>(logits, stride, width, seats, positions, (const Seat *)all, table, masked, a, b, best);
  markKernel<<<(rows + 63) / 64, 64, 0, stream>>>(logits, stride, rows, a, b, best);
  return cudaGetLastError();
}
