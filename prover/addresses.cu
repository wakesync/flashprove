// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Instructions on lists of addresses: hot, pick and scatter (spec/MACHINE.md, section 17).
#include "machine.h"

namespace {

constexpr int BLOCK = 256;

__device__ __forceinline__ i64 thread() { return (i64)blockIdx.x * BLOCK + threadIdx.x; }

struct Digits {
  const u32 *list;
  i64 n;
  u32 shift, mask;

  Digits(Card &c, const Json &j) : list(c.at<u32>(j["in"])), n(j["n"].num()), shift(j["shift"].num()), mask((1ul << j["bits"].num()) - 1) {}
  __device__ u32 operator[](i64 i) const { return list[i] >> shift & mask; }
};

// A thread writes one word of each row.
template <class Word> __global__ void hotKernel(u8 *out, i64 stride, Digits digits) {
  constexpr Word ONES = Word(0x0101010101010101);
  const i64 first = thread() * sizeof(Word);
  if (first >= digits.n) return;
  Word own = 0;
  for (int k = 0; k < sizeof(Word); k++) own |= Word(digits[first + k]) << 8 * k;
  for (u32 row = 0; row <= digits.mask; row++) *(Word *)(out + row * stride + first) = (128 * ONES - (own ^ row * ONES)) >> 7 & ONES;
}

__global__ void pickKernel(Fe *out, const Fe *table, Digits digits) {
  if (thread() < digits.n) out[thread()] = table[digits[thread()]];
}

// Every card reads the whole list and adds up its own entries, in four limbs. The busy ones have spare totals for each thread of a block.
struct Scatter {
  static constexpr int DEPTH = 32, BUSY = 64;
  const u32 *list;
  const Fe *high, *low;
  unsigned long long *limbs;
  u32 rows, run, first, len, busy;

  HD i64 totals() const { return len + BUSY * BLOCK; }

  __device__ void add(u32 entry, Fe x) const {
    const u32 at = entry - busy < BUSY ? len + (entry - busy) * BLOCK + threadIdx.x : entry;
#pragma unroll
    for (int k = 0; k < 4; k++) atomicAdd(limbs + k * totals() + at, u32(wide(x) >> 32 * k));
  }

  __device__ Fe total(u32 at) const {
    auto half = [&](int k) { return limbs[k * totals() + at] + (u128(limbs[(k + 1) * totals() + at]) << 32); };
    const u128 lower = half(0), upper = half(2) + (lower >> 64);
    return reduceShort(upper << 64 | u64(lower), upper >> 64);
  }
};

// A thread goes down one column of the list, where an address often stays the same.
__global__ void __launch_bounds__(BLOCK) scatterKernel(Scatter s) {
  const u32 column = thread() % s.run, top = thread() / s.run * s.DEPTH;
  auto entryAt = [&](u32 row) { return row < min(s.rows, top + s.DEPTH) ? __ldcs(s.list + (i64)row * s.run + column) - s.first : ~0u; };
  const Fe low = s.low[column];
  Fe sum{};
  for (u32 row = top, entry = entryAt(top), next = entryAt(top + 1); row < top + s.DEPTH; row++) {
    const u32 coming = entryAt(row + 2);
    if (entry < s.len) sum += s.high[row];
    if (entry < s.len && next != entry) s.add(entry, sum * low), sum = {};
    entry = next, next = coming;
  }
}

__global__ void __launch_bounds__(BLOCK) scatteredKernel(Fe *out, Scatter s) {
  if (const u32 entry = thread(); entry < s.len && entry - s.busy >= s.BUSY) out[entry] = s.total(entry);
  if (blockIdx.x >= s.BUSY || s.busy + blockIdx.x >= s.len) return;
  const Fe sum = blockSum(s.total(s.len + thread()));
  if (threadIdx.x == 0) out[s.busy + blockIdx.x] = sum;
}

}  // namespace

INSTRUCTION(hot) {
  const Digits digits(c, j);
  u8 *out = c.at<u8>(j["out"]);
  const i64 stride = j["stride"].num(), word = ((size_t)out | stride | digits.n) % 8 ? 1 : 8;
  REQUIRE(c.buffer(j["out"]).digits == 1 && digits.mask < 128);
  return [=, &c] { (word == 1 ? hotKernel<u8> : hotKernel<u64>)<<<ceilDiv(digits.n, word * BLOCK), BLOCK, 0, c.stream>>>(out, stride, digits); };
}

INSTRUCTION(pick) {
  return [&c, digits = Digits(c, j), out = c.at<Fe>(j["out"]), table = c.at<Fe>(j["table"])] {
    pickKernel<<<ceilDiv(digits.n, BLOCK), BLOCK, 0, c.stream>>>(out, table, digits);
  };
}

INSTRUCTION(scatter) {
  const u32 run = j["run"].num(), rows = j["n"].num() / run, len = j["len"].num();
  Scatter s{c.at<u32>(j["in"]), c.at<Fe>(j["high"]), c.at<Fe>(j["low"]), nullptr, rows, run, u32(c.id) << ceilLog2(len), len, u32(j["busy"].num())};
  s.limbs = c.scratch<unsigned long long>(4 * s.totals());
  return [=, &c, out = c.at<Fe>(j["out"])] {
    CUDA(cudaMemsetAsync(s.limbs, 0, 4 * s.totals() * sizeof *s.limbs, c.stream));
    scatterKernel<<<ceilDiv(ceilDiv(rows, s.DEPTH) * run, BLOCK), BLOCK, 0, c.stream>>>(s);
    scatteredKernel<<<ceilDiv(len, BLOCK) + s.BUSY, BLOCK, 0, c.stream>>>(out, s);
  };
}
