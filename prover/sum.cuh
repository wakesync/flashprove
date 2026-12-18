// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The jobs of the instruction "sum". A dim is *kept* if the output has it, and otherwise *summed*.
//
// A thread covers a little of two dims by plain strides:
// a *tile* of outputs along a kept dim, and a *run* along a summed dim that at most two operands have.
#pragma once
#include <utility>

#include "views.h"

namespace tasks {

constexpr int MAX_OPERANDS = 7;

enum Mode { Set, Add, Scatter };  // The last adds where threads may meet.

struct Operand {
  Numbers numbers;
  i64 tileStride;
  Path path;
};

// Operands from first to end. Those before tiled are the same all over a tile.
struct Group {
  int first, tiled, end;
};

struct SumJob {
  // Thread (output, start) works from index number start * outputs + output.
  u32 outputs, starts;
  u32 distinct;  // outputs that read different entries of the largest operand
  u32 repeats;   // outputs / distinct; neighbouring blocks take the repeats, so that the cache serves them
  // The bits of a thread's number are: lowBits of its output, laneBits of its start, the rest of its output.
  int lowBits, laneBits;
  u32 tileSize, tileGap;    // the tile's dim, and the distance of members in it
  u32 runLength, longRuns;  // the first longRuns runs of the dim have one more term
  Path tile, run;           // where in their dims they begin
  i64 runStrides[2];  // of the first two operands
  Group inner, outer;  // other operands with and without a summed dim
  Mode mode;
  bool scaled;
  Fe scale;
  u32 splits, splitBlocks;  // the starts are split among so many sets of so many blocks
  i64 splitStride;          // and each set has its own outputs
  Operand out, in[MAX_OPERANDS];
  Paths paths;

  bool commutes() const { return mode == Scatter; }
  __device__ __forceinline__ Fe *find(const Operand &v, u32 index) const { return (Fe *)v.numbers.p + paths.follow(v.path, index); }
};

__device__ __forceinline__ void scatter(Fe *p, Fe x) {
#ifdef MOD_G
  return addAtomically((Bin *)p, inG(x));
#endif
  auto add = [](u64 &word, u64 y) -> u64 { return atomicAdd((unsigned long long *)&word, y); };
  u128 high;
  do {  // Each overflow past 2^128 comes back in as its residue, which is at most a quarter as large.
    high = (u128)x.hi + (add(p->lo, x.lo) + x.lo < x.lo);
    high += add(p->hi, high), x = reduceShort(0, 1);
  } while (high >> 64);
  if (high < fieldSize() >> 64) return;
  // The entry may need reducing. If another thread changes it meanwhile, that one will look again.
  if (const u128 seen = high << 64 | add(p->lo, 0); seen >= fieldSize()) atomicCAS(p, narrow(seen), reduceShort(seen, 0));
}

template <int T> struct Tile {
  int last;  // members past this one lie outside the dim, and repeat it
  bool one;  // x stands for 1, which saves the first product
  Fe x[T];

  __device__ __forceinline__ Tile(const SumJob &job, u32 output) : last(0), one(true), x{} {
    u32 first = T > 1 ? job.paths.follow(job.tile, output) : 0;
    for (int t = 1; t < T; t++) last += first + t * job.tileGap < job.tileSize;
  }

  template <class F> __device__ __forceinline__ void multiply(F factor) {
    if (one) {
      for (int t = 0; t < T; t++) x[t] = factor(t);
    } else {
#pragma unroll
      for (int t = 0; t < T; t++) x[t] *= factor(t);
    }
    one = false;
  }

  __device__ __forceinline__ void multiply(const SumJob &job, Group group, u32 index, bool scaled) {
    Fe common = signedScale(job.scale);
#pragma unroll 1
    for (int k = group.first; k < group.tiled; k++, scaled = true) {
      Fe y = job.in[k].numbers[job.paths.follow(job.in[k].path, index)];
      if (scaled) y *= common;
      common = y;
    }
#pragma unroll 1
    for (int k = group.tiled; T > 1 && k < group.end; k++) {
      const Fe *p = job.find(job.in[k], index);
      Fe y[T];
      for (int t = 0; t < T; t++) y[t] = p[min(t, last) * job.in[k].tileStride];
      multiply([&](int t) { return y[t]; });
    }
    if (scaled) multiply([&](int) { return common; });
  }

  __device__ __forceinline__ void finish(const SumJob &job, u32 output, u32 split) {
    Fe *out = job.find(job.out, output) + split * job.splitStride;
    multiply(job, job.outer, output, job.scaled);
    if (job.mode == Add) {
#pragma unroll
      for (int t = 0; t < T; t++) x[t] += out[min(t, last) * job.out.tileStride];
    }
    if (T > 1 || job.mode <= Add) {
      for (int t = 0; t < T; t++)
        if (t <= last) out[t * job.out.tileStride] = x[t];
    } else {
      scatter(out, x[0]);
    }
  }
};

// For sums without a summed dim.
template <int T> struct PER_FIELD Product : SumJob {
  static constexpr Kind KIND = T > 1 ? Kind::TiledProduct : Kind::Product;
  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    u32 output = block * BLOCK + threadIdx.x;
    if (T == 1 && mode > Add) return gather(output);
    if (output < outputs) Tile<T>(*this, output).finish(*this, output, 0);
  }
  // Lanes with the same target add up first.
  __device__ __forceinline__ void gather(u32 output) const {
    const u32 lane = threadIdx.x % 32, own = min(output, outputs - 1);
    Tile<T> tile(*this, own);
    tile.multiply(*this, outer, own, scaled);
    Fe *to = output < outputs ? find(out, own) : nullptr, total = tile.x[0];
    const u32 same = __match_any_sync(~0u, (u64)to);
    for (u32 more = same & (same - 1), turns = __reduce_max_sync(~0u, __popc(more)); turns--; more &= more - 1) {
      const int from = more ? __ffs(more) - 1 : lane;
      const Fe y{__shfl_sync(~0u, tile.x[0].lo, from), __shfl_sync(~0u, tile.x[0].hi, from)};
      if (more) total += y;
    }
    if (to && lane == __ffs(same) - 1) scatter(to, total);
  }
};

// The products of the first two operands, summed over a run. The first doesn't have the tile's dim.
template <int T> __device__ __forceinline__ void sumRun(const SumJob &job, u32 index, Tile<T> &tile) {
  const Fe *a = job.find(job.in[0], index), *b = job.find(job.in[1], index);
  int length = job.runLength + (job.paths.follow(job.run, index) < job.longRuns);
  const Fe *members[T];
  for (int t = 0; t < T; t++) members[t] = b + min(t, tile.last) * job.in[1].tileStride;
  Acc sums[T];
  auto next = [](const Fe *&p, i64 stride) { return *std::exchange(p, p + stride); };
  auto add = [&](Fe y) {
#pragma unroll
    for (int t = 0; t < T; t++) sums[t].add(y, next(members[t], job.runStrides[1]));
  };
  if constexpr (T == 1) {
#pragma unroll 4
    for (int i = 0; i < length; i++) add(next(a, job.runStrides[0]));
  } else {
    // Few of these threads fit on the card, so each reads ahead.
    Fe y = next(a, job.runStrides[0]), z{};
    if (length > 1) z = next(a, job.runStrides[0]);
#pragma unroll 1
    for (; length > 0; length -= 2) {
      Fe y0 = y, z0 = z;
      if (length > 2) y = next(a, job.runStrides[0]);
      if (length > 3) z = next(a, job.runStrides[0]);
      add(y0);
      if (length > 1) add(z0);
    }
  }
#pragma unroll
  for (int t = 0; t < T; t++) tile.x[t] = sums[t].value();
  tile.one = false;
}

template <int T, bool Runs> __device__ __forceinline__ void sumBlock(const SumJob &job, u32 block, u32 split) {
  int low = threadIdx.x & ((1 << job.lowBits) - 1), high = threadIdx.x >> (job.lowBits + job.laneBits);
  int lanes = 1 << job.laneBits, lane = threadIdx.x >> job.lowBits & (lanes - 1);
  u32 place = block / job.repeats * (BLOCK >> job.laneBits) + (high << job.lowBits) + low;
  u32 output = block % job.repeats * job.distinct + place;
  bool alive = place < job.distinct;

  __shared__ Fe totals[T][BLOCK];
  for (int t = 0; t < T; t++) totals[t][threadIdx.x] = Fe{};
  Tile<T> tile(job, output);
#pragma unroll 1
  for (u32 start = split * lanes + lane; alive && start < job.starts; start += job.splits * lanes) {
    u32 index = start * job.outputs + output;
    Tile<T> term = tile;
    if (Runs) sumRun(job, index, term);
    term.multiply(job, job.inner, index, false);
    for (int t = 0; t < T; t++) totals[t][threadIdx.x] += term.x[t];
    asm volatile("" ::: "memory");  // keeps the totals out of the registers
  }

  tile.one = false;
  for (int t = 0; t < T; t++) tile.x[t] = totals[t][threadIdx.x];
#pragma unroll 1
  for (int mask = 1 << job.lowBits; mask < lanes << job.lowBits; mask *= 2) {
    if (mask < 32) {
      for (int t = 0; t < T; t++) tile.x[t] += shuffleXor(tile.x[t], mask);
      continue;
    }
    for (int t = 0; t < T; t++) totals[t][threadIdx.x] = tile.x[t];
    __syncthreads();
    for (int t = 0; t < T; t++) tile.x[t] += totals[t][threadIdx.x ^ mask];
    __syncthreads();
  }
  if (alive && lane == 0) tile.finish(job, output, split);
}

template <int T, bool Runs> struct PER_FIELD Total : SumJob {
  static constexpr Kind KIND = T > 1 ? Kind::Alone : Runs ? Kind::TotalOfRuns : Kind::Total;
  __device__ __forceinline__ void run(u32 block, const Digest &) const { sumBlock<T, Runs>(*this, block % splitBlocks, block / splitBlocks); }
};

}  // namespace tasks
