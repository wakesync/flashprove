// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The first six rounds of a sum-check on the product of two operands whose lines have 128 entries: the kernels.
//
// Pass p folds each 4^p neighbours into one number, and four of these are a *cell*. Its *grid* has the products at
// {first, second, their difference}^2, which give two rounds. A pass adds up the grids of all lines, cell by cell, under
// the lines' weights. From pass 1 on the corners follow from the pass before. This follows ../exact/passes.cuh.
//
#pragma once
#include "looks.cuh"
#include "sumcheck.h"

namespace far {

DEVICE void toCache([[maybe_unused]] const void *p) {
#ifdef __CUDA_ARCH__
  asm volatile("prefetch.global.L2 [%0];" ::"l"(p));
#endif
}

// A sum of a few elements.
struct Plain {
  Fe low = Fe(0);
  u32 top = 0;

  DEVICE void add(Fe x) {
#ifdef __CUDA_ARCH__
    asm("add.cc.u64 %0, %0, %3; addc.cc.u64 %1, %1, %4; addc.u32 %2, %2, 0;" : "+l"(low.lo), "+l"(low.hi), "+r"(top) : "l"(x.lo), "l"(x.hi));
#else
    low = narrow(wide(low) + wide(x)), top += wide(low) < wide(x);
#endif
  }
  DEVICE Fe value() const { return reduceShort(wide(low), top); }
};

HD constexpr bool isCorner(int point) { return point % 3 < 2 && point < 6; }

template <bool CORNERS, int VARIABLES = 2, class Sum = Acc> struct Grid {
  static constexpr int POINTS = VARIABLES == 1 ? 3 : CORNERS ? 9 : 5;
  Sum sums[POINTS];

  DEVICE void add(const Fe (&a)[2], const Fe (&b)[2]) { sums[0].add(a[0], b[0]), sums[1].add(a[1], b[1]), sums[2].add(a[1] - a[0], b[1] - b[0]); }
  DEVICE void add(const Fe (&a)[4], const Fe (&b)[4]) {
    int next = 0;
    UNROLL for (int y = 0; y < 3; y++) {
      const Fe a0 = y < 2 ? a[2 * y % 4] : a[2] - a[0], a1 = y < 2 ? a[2 * y % 4 + 1] : a[3] - a[1];
      const Fe b0 = y < 2 ? b[2 * y % 4] : b[2] - b[0], b1 = y < 2 ? b[2 * y % 4 + 1] : b[3] - b[1];
      if (CORNERS || y == 2) sums[next++].add(a0, b0), sums[next++].add(a1, b1);
      sums[next++].add(a1 - a0, b1 - b0);
    }
  }

  // Total number point x CELLS + cell. Thread threadOf(cell, k) is the k-th with that cell.
  template <int CELLS> DEVICE void leave(Fe *shared, const Totals &totals, Mail mail, auto threadOf) const {
    __syncthreads();
    UNROLL for (int i = 0; i < POINTS; i++) shared[i * blockDim.x + threadIdx.x] = sums[i].value();
    __syncthreads();
    for (u32 i = threadIdx.x; i < POINTS * CELLS; i += blockDim.x) {
      Plain sum;
      for (u32 k = 0; k < blockDim.x / CELLS; k++) sum.add(shared[i / CELLS * blockDim.x + threadOf(i % CELLS, k)]);
      totals.add(i, sum.value());
    }
    totals.leave(mail);
  }
};

struct Four {
  Fe at[4];

  DEVICE Fe fold(const Fe *x) const {
    Acc sum;
    UNROLL for (int i = 0; i < 4; i++) sum.add(at[i], x[i]);
    return sum.value();
  }
};

// ---- Two field arrays. Lines go by source, and those of idle sources are 0.

constexpr int THREADS = 384, WARPS = THREADS / 32;

struct Fields {
  const Fe *in[2];
  Fe *out[2];
  u32 lines, own, room;  // Of every "room" lines the first "own" are worked. They are "lines" in all.

  DEVICE u64 place(u32 line) const { return line / own * room + line % own; }
};

static __global__ void __launch_bounds__(THREADS, 1) firstOfFields(const Fields job, Totals totals, Mail mail) {
  extern __shared__ Fe grids[];
  Grid<true> grid;
  for (u32 line = blockIdx.x * WARPS + threadIdx.x / 32; line < job.lines; line += gridDim.x * WARPS) {
    Fe x[2][4];
    UNROLL for (int i = 0; i < 8; i++) x[i / 4][i % 4] = job.in[i / 4][job.place(line) * 128 + threadIdx.x % 32 * 4 + i % 4];
    grid.add(x[0], x[1]);
  }
  grid.leave<32>(grids, totals, mail, [](u32 cell, u32 k) { return 32 * k + cell; });
}

// The input has 16 entries for each cell. The folds lie without gaps.
template <int CELLS> __global__ void __launch_bounds__(THREADS, 1) laterOfFields(const Fields job, const Four coins, Totals totals, Mail mail) {
  extern __shared__ Fe grids[];
  Grid<false> grid;
  for (u32 item = blockIdx.x * THREADS + threadIdx.x; item < job.lines * CELLS; item += gridDim.x * THREADS) {
    Fe x[2][4];
    UNROLL for (int i = 0; i < 8; i++) {
      const Four four = ((const Four *)job.in[i / 4])[(job.place(item / CELLS) * CELLS + item % CELLS) * 4 + i % 4];
      x[i / 4][i % 4] = coins.fold(four.at);
    }
    UNROLL for (int i = 0; i < 8; i++) job.out[i / 4][4ull * item + i % 4] = x[i / 4][i % 4];
    grid.add(x[0], x[1]);
  }
  grid.leave<CELLS>(grids, totals, mail, [](u32 cell, u32 k) { return CELLS * k + cell; });
}

// From 2 n folds a worked line to two for every line. The others get zeros, or with "repeats" those of the last worked one.
static __global__ void lastFold(const Fe *in, Fe *out, u32 lines, u32 own, u32 room, bool repeats, u32 n, const Four coins) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x, line = i / 2 % room;
  if (i >= 2 * lines) return;
  Acc sum;
  UNROLL for (u32 k = 0; k < 4; k++)
    if (k < n && (line < own || repeats)) sum.add(coins.at[k], in[((u64)(i / 2 / room * own + min(line, own - 1)) * 2 + i % 2) * n + k]);
  out[i] = sum.value();
}

// ---- Two readings of the same looks

// An entry's value is table[look >> shift & (size - 1)]. A *double* one has two tables, for two factors of its token.
struct Reading {
  u32 shift, size;
  const Fe *table;  // (size), or (2, size)

  DEVICE u32 index(u32 look) const { return look >> shift & (size - 1); }
};

struct Looks {
  const u32 *looks;
  u32 tokens, width, worked, length;  // vectors of a token, and the period of the factors
  bool byHalf;                        // Each half of a row has a weight. Then a has at most 16 entries, and isn't double.
  Reading a, b;                       // Only a may be double. Its size is at most 32.
  const Fe *factors[2];
  Fe *weights;  // three for each row, by tile: its weight and that times each factor, or those of its halves
  Fe *tables;   // for the pass: a's and then b's, for each of the entries that a fold takes
  Fe *out[2];
};

constexpr int FEW_THREADS = 256;

template <bool DOUBLE> __global__ void __launch_bounds__(FEW_THREADS, 1) firstOfLooks(const Looks job, Totals totals, Mail mail) {
  extern __shared__ Fe grids[];
  const u32 lane = threadIdx.x % 32, upper = job.byHalf * (lane & 16), tiles = job.tokens / 8 * job.worked, step = gridDim.x * FEW_THREADS / 32;
  for (u32 i = threadIdx.x; i < 8 * job.b.size; i += FEW_THREADS) grids[i] = job.b.table[i / 8];
  const Fe own[2] = {job.a.table[lane % job.a.size], job.a.table[lane % job.a.size + DOUBLE * job.a.size]};
  __syncthreads();
  Grid<true, 2, Acc> grid;
  auto looksOf = [&](u32 tile) { return (const uint2 *)(job.looks + ((u64)tile / job.worked * job.width + tile % job.worked) * TILE + 16 * lane); };
  for (u32 tile = (blockIdx.x * FEW_THREADS + threadIdx.x) / 32; tile < tiles; tile += step) {
    const uint2 *from = looksOf(tile);
    const Fe *weights = job.weights + 24ull * tile + (DOUBLE ? 1 : upper / 16);
    toCache(looksOf(min(tile + step, tiles - 1))), toCache(job.weights + 24ull * min(tile + step, tiles - 1) + lane % 24);
    uint2 next[2] = {__ldg(from), __ldg(from + 4)};
    Fe by[2][2];
    UNROLL for (int i = 0; i < 4; i++) by[i / 2][i % 2] = weights[i / 2 * 3 + i % 2 * DOUBLE];
#pragma unroll 1
    for (int two = 1; two <= 4; two++) {
      Fe weighed[2];
      UNROLL for (int t = 0; t < 2; t++) {
        Acc sum;
        sum.add(by[t][0], own[0]);
        if (DOUBLE) sum.add(by[t][1], own[1]);
        weighed[t] = sum.value();
      }
      const uint2 low = next[0], high = next[1];
      next[0] = __ldg(from + two % 4), next[1] = __ldg(from + 4 + two % 4);
      UNROLL for (int i = 0; i < 4; i++) by[i / 2][i % 2] = weights[two % 4 * 6 + i / 2 * 3 + i % 2 * DOUBLE];
      UNROLL for (int t = 0; t < 2; t++) {
        Fe a[4], b[4];
        UNROLL for (int i = 0; i < 4; i++) {
          const u32 look = (i < 2 ? t ? low.y : low.x : t ? high.y : high.x) >> i % 2 * 16, entry = job.a.index(look) + upper;
          a[i] = {__shfl_sync(~0u, weighed[t].lo, entry), __shfl_sync(~0u, weighed[t].hi, entry)}, b[i] = grids[8 * job.b.index(look) + lane % 8];
        }
        grid.add(a, b);
      }
    }
  }
  grid.template leave<32>(grids, totals, mail, [](u32 cell, u32 k) { return 32 * k + cell; });
}

// How a later pass holds a reading's tables: one for each entry of a fold, or for each pair of neighbours, and so many
// copies that neighbouring lanes mostly read different banks.
template <int SHIFT, int SIZE, bool PAIRED, int COPIES, bool TWO = false> struct Held {
  static constexpr bool DOUBLE = TWO;
  static constexpr int STEP = 1 + PAIRED, ENTRIES = PAIRED ? SIZE * SIZE : SIZE, BYTES = 16 * COPIES;

  static HD constexpr int elements(int n) { return n / STEP * ENTRIES; }  // of one copy of one table
  static DEVICE u32 moved(u32 x, int by) { return by >= 0 ? x << by : x >> -by; }
  static DEVICE u32 offset(u32 word, int i) {
    constexpr int LOW = ceilLog2(BYTES) - SHIFT;
    if (PAIRED) return moved(word, LOW) & (SIZE - 1) * BYTES | moved(word, LOW + ceilLog2(SIZE) - 16) & (SIZE - 1) * SIZE * BYTES;
    return moved(word, LOW - i % 2 * 16) & (SIZE - 1) * BYTES;
  }
  static DEVICE void bring(Fe *to, const Fe *from, int n) {
    for (u32 i = threadIdx.x; i < (1 + TWO) * elements(n) * COPIES; i += blockDim.x) to[i] = from[i / COPIES];
  }
  // The folds of N entries.
  template <int N> static DEVICE void fold(const Fe *tables, const u32 *words, Fe (&out)[1 + TWO]) {
    Plain sums[1 + TWO];
    UNROLL for (int i = 0; i < N; i += STEP) {
      const char *entry = (const char *)tables + (offset(words[i / 2], i) | threadIdx.x % COPIES * 16);
      UNROLL for (int t = 0; t <= TWO; t++) sums[t].add(*(const Fe *)(entry + (t * elements(N) + i / STEP * ENTRIES) * BYTES));
    }
    UNROLL for (int t = 0; t <= TWO; t++) out[t] = sums[t].value();
  }
  static HD constexpr int room(int n) { return (1 + TWO) * elements(n) * COPIES; }
};

// A thread has a cell of one token. With SAVES it writes the folds, without the weights. With BY_CELL the totals go by cell.
template <class A, class B, int N, int VARIABLES, bool SAVES, bool BY_CELL = true>
__global__ void __launch_bounds__(THREADS, 1) laterOfLooks(const Looks job, Totals totals, Mail mail) {
  constexpr int FOLDS = 1 << VARIABLES, WORDS = N * FOLDS / 2, CELLS = 64 / WORDS;
  constexpr bool AHEAD = WORDS <= 16;  // whether the next cell waits in registers
  extern __shared__ Fe grids[];
  const u32 lane = threadIdx.x % 32, items = job.tokens / 8 * job.worked * CELLS, step = gridDim.x * THREADS / 8;
  A::bring(grids, job.tables, N), B::bring(grids + A::room(N), job.tables + (1 + A::DOUBLE) * A::elements(N), N);
  __syncthreads();
  Grid<!BY_CELL, VARIABLES> grid;
  auto looksOf = [&](u32 item) { return job.looks + ((u64)item / CELLS / job.worked * job.width + item / CELLS % job.worked) * TILE + item % CELLS * 8 * WORDS; };
  u32 item = (blockIdx.x * THREADS + threadIdx.x) / 8, looks[WORDS], next[WORDS];
  auto fetch = [&](u32 (&to)[WORDS], u32 item) {
    const u32 *from = looksOf(min(item, items - 1)) + lane % 8;
    UNROLL for (int i = 0; i < WORDS; i++) to[i] = __ldg(from + 8 * i);
  };
  if (AHEAD) fetch(next, item);
  for (; item < items; item += step) {
    const u32 row = item / CELLS * 8 + lane % 8, token = item / CELLS / job.worked * 8 + lane % 8;
    const Fe *weights = job.weights + 3ull * row + (job.byHalf && 2 * (item % CELLS) >= CELLS);
    Fe by[1 + A::DOUBLE], a[FOLDS], b[FOLDS];
    UNROLL for (int i = 0; i <= A::DOUBLE; i++) by[i] = SAVES && A::DOUBLE ? job.factors[i][token % job.length] : weights[A::DOUBLE + i];
    if (AHEAD) {
      UNROLL for (int i = 0; i < WORDS; i++) looks[i] = next[i];
      fetch(next, item + step);
    } else {
      fetch(looks, item);
      UNROLL for (int i = 0; i < WORDS; i += 8) toCache(looksOf(min(item + step, items - 1)) + 8 * (i + lane % 8));
    }
    toCache(job.weights + 3ull * (min(item + step, items - 1) / CELLS * 8 + lane % 8));
    UNROLL for (int q = 0; q < FOLDS; q++) {
      Fe x[1 + A::DOUBLE], y[1];
      A::template fold<N>(grids, looks + q * N / 2, x), B::template fold<N>(grids + A::room(N), looks + q * N / 2, y);
      a[q] = x[0], b[q] = y[0];
      if constexpr (A::DOUBLE) {
        Acc sum;
        sum.add(x[0], by[0]), sum.add(x[1], by[1]), a[q] = sum.value();
      }
      const u64 to = ((u64)token * job.worked + item / CELLS % job.worked) * (CELLS * FOLDS) + item % CELLS * FOLDS + q;
      if (SAVES) job.out[0][to] = a[q], job.out[1][to] = b[q];
      if (!A::DOUBLE) a[q] *= by[0];
      else if (SAVES) a[q] *= weights[0];
    }
    grid.add(a, b);
  }
  if (BY_CELL) grid.template leave<CELLS>(grids, totals, mail, [](u32 cell, u32 k) { return (k / 8 * CELLS + cell) * 8 + k % 8; });
  else grid.template leave<1>(grids, totals, mail, [](u32, u32 k) { return k; });
}

struct Coins {
  Fe at[32];
};

// Tables for folds of n entries: a's one or two, and then b's.
static __global__ void scaleTables(const Looks job, u32 n, u32 tablesOfA, bool pairsA, bool pairsB, const Coins coins) {
  u32 i = blockIdx.x * THREADS + threadIdx.x;
  for (u32 t = 0; t <= tablesOfA; t++) {
    const Reading x = t < tablesOfA ? Reading{0, job.a.size, job.a.table + t * job.a.size} : job.b;
    const bool pairs = t < tablesOfA ? pairsA : pairsB;
    const u32 entries = pairs ? x.size * x.size : x.size, count = (n >> pairs) * entries, at = i / entries << pairs;
    if (i < count) job.tables[blockIdx.x * THREADS + threadIdx.x] = coins.at[at] * x.table[i % x.size] + (pairs ? coins.at[at + 1] * x.table[i / x.size % x.size] : Fe(0));
    if (i < count) return;
    i -= count;
  }
}

// ---- Scale times top, if only halves of rows have weights
//
// The first pass makes a grid of three variables in doubles, which hold these numbers exactly. A thread adds up the grids
// of half a row, and then each lane weighs one point of all 32 threads. The last point only takes the numbers' raise off.
constexpr double RAISE = 0x1.8p52;

DEVICE void gridOfEight(const double (&a)[8], const double (&b)[8], double (&sums)[27]) {
  UNROLL for (int z = 0; z < 3; z++) {
    double x[4], u[4];
    UNROLL for (int i = 0; i < 4; i++) x[i] = z < 2 ? a[4 * z % 8 + i] : a[4 + i] - a[i], u[i] = z < 2 ? b[4 * z % 8 + i] : b[4 + i] - b[i];
    UNROLL for (int y = 0; y < 3; y++) {
      const double x0 = y < 2 ? x[2 * y % 4] : x[2] - x[0], x1 = y < 2 ? x[2 * y % 4 + 1] : x[3] - x[1];
      const double u0 = y < 2 ? u[2 * y % 4] : u[2] - u[0], u1 = y < 2 ? u[2 * y % 4 + 1] : u[3] - u[1];
      double *to = sums + 9 * z + 3 * y;
      to[0] = fma(x0, u0, to[0]), to[1] = fma(x1, u1, to[1]), to[2] = fma(x1 - x0, u1 - u0, to[2]);
    }
  }
}

static __global__ void __launch_bounds__(THREADS, 1) firstOfSquares(const Looks job, int floor, Totals totals, Mail mail) {
  extern __shared__ Fe grids[];
  __shared__ u32 tops[8][32];
  const u32 lane = threadIdx.x % 32, items = job.tokens / 8 * job.worked * 2, step = gridDim.x * THREADS / 8;
  if (threadIdx.x < 256) tops[threadIdx.x / 32][lane] = __double2hiint((threadIdx.x / 32 + 9) * (threadIdx.x / 32 + 9));
  Fe *weights = grids + threadIdx.x / 32 * (32 + 14 * 33);
  double(&raised)[28][33] = (double(&)[28][33])weights[32];
  raised[27][lane] = RAISE;
  __syncthreads();
  WordAcc low, high;
  for (u32 first = (blockIdx.x * THREADS + threadIdx.x) / 32 * 4; first < items; first += step) {
    const u32 item = min(first + lane / 8, items - 1);
    auto looksOf = [&](u32 item) { return job.looks + ((u64)item / 2 / job.worked * job.width + item / 2 % job.worked) * TILE + item % 2 * 256; };
    const u32 *from = looksOf(item) + lane % 8;
    UNROLL for (int i = 0; i < 32; i += 8) toCache(looksOf(min(item + step, items - 1)) + 8 * (i + lane % 8));
    const Fe weight = first + lane / 8 < items ? job.weights[3ull * (item / 2 * 8 + lane % 8) + job.byHalf * (item % 2)] : Fe(0);
    double sums[27];
    UNROLL for (double &x : sums) x = RAISE;
#pragma unroll 2
    for (int cell = 0; cell < 8; cell++) {
      double a[8], b[8];
      UNROLL for (int i = 0; i < 8; i++) {
        const u32 look = __ldg(from + 8 * (4 * cell + i / 2)) >> i % 2 * 16;
        a[i] = __hiloint2double((max(int(rankOf(look)), floor) << 21) + (1023 - 2 * floor << 20), 0), b[i] = __hiloint2double(tops[look >> 4 & 7][lane], 0);
      }
      gridOfEight(a, b, sums);
    }
    __syncwarp();
    UNROLL for (int i = 0; i < 27; i++) raised[i][lane] = sums[i];
    weights[lane] = weight;
    __syncwarp();
#pragma unroll 8
    for (int i = 0; i < 32; i++) {
      const double x = raised[min(lane, 27u)][i];
      low.add(weights[i], __double2loint(x)), high.add(weights[i], __double2hiint(x) & 0xfffff);
    }
  }
  const Fe own = mulAdd(high.value(), Fe(1ull << 32), low.value()), raise = {__shfl_sync(~0u, own.lo, 27), __shfl_sync(~0u, own.hi, 27)};
  if (lane < 27) totals.add(lane, own - raise);
  totals.leave(mail);
}

}  // namespace far
