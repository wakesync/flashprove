// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A row f has the same values on the coset of g as f(g X) has on the roots of unity. For a block of n positions, one
// kernel writes the n coefficients of that polynomial's remainder, and the plain transform then works in place.
#include "commit.h"
#include "halves.cuh"
#include "ntt.h"

namespace {

constexpr u32 RUN = 1 << 13, MOST_TURNS = 64;

// wrap is the n-th power of the block's points, and twists has RUN + 1 powers of g.
__global__ void __launch_bounds__(256, 4) remainders(const Row *rows, Fe *out, u32 n, Fe wrap, const Fe *twists, Fe half) {
  __shared__ Fe weights[MOST_TURNS];
  __shared__ int4 steps[MOST_TURNS][STEPS];
  const Row row = rows[blockIdx.y];
  if (const u32 turn = threadIdx.x; turn < MOST_TURNS) {
    weights[turn] = power(wrap, turn) * power(twists[RUN], blockIdx.x);
    storeSteps(steps[turn], 1, weights[turn] * power(half, 134 - Bf16::POWER));
  }
  __syncthreads();
  const u32 size = row.size(), halves = row.bf16.is ? row.len : 0, others = size - halves;
  for (u32 i = blockIdx.x * RUN + threadIdx.x; i < min(n, (blockIdx.x + 1) * RUN); i += 256) {
    SteppedSums sums;
    for (u32 first = 0; halves && first * n < size; first += 8) {
      u32 words[8];
#pragma unroll
      for (u32 k = 0, at = first * n + i - others; k < 8; k++, at += n) words[k] = at < halves ? __ldg((const u16 *)row.entries + at) : 0;
#pragma unroll
      for (u32 k = 0; k < 8; k++) {
        const Stepped entry({words[k], 0}, 0);
        sums.add(entry.integer, steps[first + k][entry.step]);
      }
    }
    Fe total = sums.value();
#pragma unroll 1
    for (u32 turn = 0; turn * n + i < others; turn++) total = mulAdd(weights[turn], rows[blockIdx.y].coefficient(turn * n + i), total);
    out[(i64)blockIdx.y * n + i] = total * twists[i % RUN];
  }
}

}  // namespace

Encode prepareOnCoset(Card &c, const std::vector<Row> &rows, i64 n, i64 all, int coset, Fe *code, int few) {
  for (const Row &row : rows) REQUIRE(n <= 1 << 27 && row.size() <= std::min<i64>(MOST_TURNS * n, 1ll << 31));
  std::vector<Fe> twists{Fe{1}, power(Fe{3}, coset)};
  while (twists.size() <= RUN) twists.push_back(twists.back() * twists[1]);
  std::vector<Row> plain;
  for (int r = 0; r < few; r++) plain.push_back({.entries = code + r * n, .len = n});
  static const Fe root = rootOfUnity(1ul << 32), half = inverse(Fe{2});

  return [=, rows = c.constant(rows), twists = c.constant(twists), encode = prepareEncode(c, plain, n, all)](int block, int first, int end, Fe *, cudaStream_t stream) {
    remainders<<<dim3(ceilDiv(n, RUN), end - first), 256, 0, stream>>>(rows + first, code, n, power(pointAt(coset * all + block * n, all, root), n), twists, half);
    encode(block, 0, end - first, code, stream);
  };
}
