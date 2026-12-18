// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The kernel of a sum-check over G.
//
// A trip to the card folds a summand's operands by the last trip's coins, and brings back a grid: the summand's
// polynomial in its next two variables X and Y, with all later ones summed. X and Y cut the first dim into cells.
// A warp adds up a run of cells along one dim. Operands that lack this dim are "late": they multiply the run's total.
//
#pragma once
#include "machine.h"

namespace {

constexpr int MAX_ROUNDS = 62, MAX_DIMS = 8, MAX_OPERANDS = 8;
constexpr int SIDE = 5, GRID = SIDE * SIDE;  // X^i Y^j has place i + SIDE j; without Y, i may pass SIDE
constexpr int WARPS = 4, WAVES = 8;          // in a block, and of blocks in a launch
constexpr int gridBlocks(bool folds) { return folds ? 3 : 4; }  // on a multiprocessor

struct Coins {
  Bin r[MAX_ROUNDS + 1];  // the last is 0
};

struct Array {
  const Bin *in;
  Bin *out;                                     // null if it isn't written
  i32 inStride[MAX_DIMS], outStride[MAX_DIMS];  // for the dims after the fold
  i32 foldStride;                               // between the entries that fold into one
  int late;
  const u32 *wires;  // If there are any, the strides lead through these, but for those from page to page.
  u32 size;
  i32 pageStride[MAX_DIMS];
};

// One summand's part of a trip.
struct alignas(16) Job {
  Array arrays[MAX_OPERANDS];
  u8 factors[2 * MAX_OPERANDS];  // their numbers, the late ones last; of the others only two may have the first dim
  int early, allFactors;
  int rounds[2];          // of the fold's coins
  u32 size, corners;      // the first dim's entries, and those of one cell
  u32 sources, lastOnes;  // how many entries fold into one, and into the last of the first dim
  int dims, along;
  u32 runs, counts[MAX_DIMS];  // a run's number has a digit for each dim
  u32 length, step;            // along the runs: the number of cells, and the distance between a lane's
};

// Where a lane stands in an array. Only one of the readers of an entry writes it; the others' out is negative.
struct Cursor {
  i32 in, out;
  u32 first;  // the index in the first dim
  i32 page;
};

__device__ __forceinline__ Bin load(const Bin *p) {
  ulonglong2 x = __ldg((const ulonglong2 *)p);
  return {x.x, x.y};
}

__device__ __forceinline__ Bin shuffle(Bin a, u32 lane) { return {__shfl_sync(~0u, a.lo, lane % 32), __shfl_sync(~0u, a.hi, lane % 32)}; }

// Reads N corners of a cell, folded by the coins r and s. An operand is 0 past the end of a dim.
template <bool FOLDS, bool WIRED, int N> __device__ __forceinline__ void readCell(const Job &job, const Array &a, Cursor at, const Bin *coins, Bin (&v)[N]) {
  const bool wired = WIRED && a.wires;
  auto load = [&](i32 i) {
    if (!wired) return ::load(a.in + at.in + i);
    const u32 wire = __ldg(a.wires + at.in + i);
    return wire < a.size ? ::load(a.in + at.page + wire) : Bin{1};
  };
  const i32 stride = a.inStride[0], foldStride = a.foldStride, mask = stride ? job.corners - 1 : 0, left = job.size - at.first;
  if (FOLDS && foldStride) {
    const i32 usual = job.sources, last = job.lastOnes;
    Bin x[N][4];
#pragma unroll
    for (int i = 0; i < N; i++) {
      const i32 corner = i & mask, sources = corner + 1 < left ? usual : corner < left ? last : 0;
#pragma unroll
      for (int k = 0; k < 4; k++) x[i][k] = k < sources ? load(corner * stride + k * foldStride) : Bin{0};
    }
#pragma unroll
    for (int i = 0; i < N; i++) {
      BinAcc sum;
      sum.add(x[i][0] + x[i][1], coins[0]);
      sum.add(x[i][0] + x[i][2], coins[1]);
      sum.add(x[i][0] + x[i][1] + x[i][2] + x[i][3], coins[2]);
      v[i] = x[i][0] + sum.value();
    }
  } else {
#pragma unroll
    for (int i = 0; i < N; i++) v[i] = (i & mask) < left ? load((i & mask) * stride) : Bin{0};
  }
  if (!FOLDS || at.out < 0) return;
  ulonglong2 *out = (ulonglong2 *)a.out + at.out;
  const i32 outStride = a.outStride[0];
#pragma unroll
  for (int i = 0; i < N; i++)
    if (i <= mask && i < left) __stcg(out + i * outStride, ulonglong2{v[i].lo, v[i].hi});
}

// For a whole warp. Lane i returns place i of the run's grid.
template <bool FOLDS, bool WIRED> __device__ __forceinline__ Bin sumRun(const Job &job, u32 run, const Bin *coins) {
  // Four lanes look after each operand.
  const u32 lane = threadIdx.x % 32;
  const Array &own = job.arrays[lane / 4];
  Cursor start{0, own.out ? 0 : INT32_MIN, 0, 0};
  u32 firstCell = 0;
  for (int d = 0; d < job.dims; d++) {
    int dim = d == 0 ? max(job.along, 0) : d - (d <= job.along);  // neighbouring warps read neighbouring memory
    i32 index = run % job.counts[dim];
    run /= job.counts[dim];
    if (dim == job.along) firstCell = index *= 32;
    if (dim == 0) start.first = index *= job.corners;
    start.in += index * own.inStride[dim], start.out += index * own.outStride[dim];
    if (WIRED) start.page += index * own.pageStride[dim];
    if (index && !own.outStride[dim]) start.out = INT32_MIN;
  }

  Bin late[1] = {Bin{0}};
  if (own.late) {
    i32 corner = own.inStride[0] ? lane & (job.corners - 1) : 0;
    i32 out = corner == lane % 4 ? start.out + corner * own.outStride[0] : -1;
    readCell<FOLDS, WIRED>(job, own, {start.in + corner * own.inStride[0], out, start.first + corner, start.page}, coins, late);
  }

  Bin grid{lane == 0 && !job.early};
  if (job.early) {
    Bin sum[3][3] = {};  // at 0, 1 and infinity, in Y and in X
    for (u32 cell = firstCell; cell < job.length; cell += job.step) {
      const bool live = cell + lane < job.length;
      const i32 moved = live ? (cell + lane - firstCell) * (job.along ? 1 : job.corners) : 0;
      auto read = [&](int factor, auto &v) {
        const int o = job.factors[factor];
        const Array &a = job.arrays[o];
        Cursor at{__shfl_sync(~0u, start.in, 4 * o) + moved * a.inStride[job.along],
                  FOLDS ? __shfl_sync(~0u, start.out, 4 * o) + moved * a.outStride[job.along] : -1,
                  !live ? job.size : job.along ? start.first : start.first + moved,
                  WIRED ? __shfl_sync(~0u, start.page, 4 * o) + moved * a.pageStride[job.along] : 0};
        readCell<FOLDS, WIRED>(job, a, at, coins, v);
      };
      Bin a[4], b[4] = {Bin{1}, Bin{1}, Bin{1}, Bin{1}};
      read(0, a);
      if (job.early > 1) read(1, b);
#pragma unroll 1
      for (int factor = 2; factor < job.early; factor++) {
        Bin weight[1];
        read(factor, weight);
#pragma unroll
        for (Bin &x : a) x = mulLoose(x, weight[0]);
      }
#pragma unroll
      for (int y = 0; y < 3; y++) {
        auto at = [y](const Bin *v, int x) { return y < 2 ? v[2 * y + x] : v[x] + v[2 + x]; };
        sum[y][0] = mulLoose(at(a, 0), at(b, 0), sum[y][0]);
        sum[y][1] = mulLoose(at(a, 1), at(b, 1), sum[y][1]);
        sum[y][2] = mulLoose(at(a, 0) + at(a, 1), at(b, 0) + at(b, 1), sum[y][2]);
      }
    }
    // The value at 0 counts in the coefficients 0 and 1, that at 1 in 1, and that at infinity in 1 and 2.
    auto counts = [](int point, u32 exponent) { return exponent == 1 || exponent == point; };
#pragma unroll
    for (int i = 0; i < 9; i++) {
      Bin total = warpSum(sum[i / 3][i % 3]);
      if (counts(i / 3, lane / SIDE) && counts(i % 3, lane % SIDE)) grid += total;
    }
  }

  for (int factor = job.early; factor < job.allFactors; factor++) {
    auto corner = [&](int i) { return shuffle(late[0], 4 * job.factors[factor] + i); };
    Bin timesX = shuffle(grid, lane - 1), timesY = shuffle(grid, lane - SIDE), timesBoth = shuffle(grid, lane - SIDE - 1);
    BinAcc product;
    product.add(corner(0), grid + timesX + timesY + timesBoth);
    product.add(corner(1), timesX + timesBoth);
    product.add(corner(2), timesY + timesBoth);
    product.add(corner(3), timesBoth);
    grid = product.value();
  }
  return grid;
}

// A row of blocks serves a job. The last block to end hands all grids to the host. The totals and their counter start at 0.
template <bool FOLDS, bool WIRED>
__global__ void __launch_bounds__(32 * WARPS, gridBlocks(FOLDS)) gridKernel(const Job *jobs, Coins all, Bin *totals, Bin *out, Mail mail) {
  __shared__ Job job;
  __shared__ Bin grids[WARPS][32], coins[WARPS][3];
  const u32 warp = threadIdx.x / 32, lane = threadIdx.x % 32, n = gridDim.y * GRID;
  static_assert(sizeof job <= 32 * WARPS * sizeof(uint4) && sizeof job % sizeof(uint4) == 0);
  if (threadIdx.x < sizeof job / sizeof(uint4)) ((uint4 *)&job)[threadIdx.x] = ((const uint4 *)&jobs[blockIdx.y])[threadIdx.x];
  __syncthreads();
  if (FOLDS && lane == 0) {
    Bin r = all.r[job.rounds[0]], s = all.r[job.rounds[1]];
    coins[warp][0] = r, coins[warp][1] = s, coins[warp][2] = r * s;
  }
  __syncwarp();

  grids[warp][lane] = Bin{0};
  for (u32 run = blockIdx.x * WARPS + warp; run < job.runs; run += gridDim.x * WARPS) grids[warp][lane] += sumRun<FOLDS, WIRED>(job, run, coins[warp]);
  __syncthreads();
  if (warp) return;
  if (lane < GRID && blockIdx.x * WARPS < job.runs) {
    for (int w = 1; w < WARPS; w++) grids[0][lane] += grids[w][lane];
    addAtomically(totals + blockIdx.y * GRID + lane, tighten(grids[0][lane]));
  }
  __syncwarp();
  u32 ended = 0;
  if (lane == 0) __threadfence(), ended = atomicAdd((u32 *)(totals + n), 1u) + 1, __threadfence();
  __syncwarp();
  if (__shfl_sync(~0u, ended, 0) < gridDim.x * gridDim.y) return;
  for (u32 i = lane; i < n; i += 32) ((uint4 *)out)[i] = __ldcg((const uint4 *)totals + i);
  __syncwarp();
  if (lane == 0) mail.post();
}

}  // namespace
