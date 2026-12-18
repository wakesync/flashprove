// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The first two passes (passes.cuh) for a distance times B. Four threads share a cell, so that each needs few registers.
// A row's table has all levels, and is read where it lies.
#pragma once
#include "passes.cuh"

namespace exact {

// Moves an address without a multiplication.
template <class T> DEVICE const T *moved(const T *p, u32 bytes) {
  asm("{.reg .u32 l, h; mov.b64 {l, h}, %0; add.cc.u32 l, l, %1; addc.u32 h, h, 0; mov.b64 %0, {l, h};}" : "+l"(p) : "r"(bytes));
  return p;
}

DEVICE Residue fetched(const Fe *p) {
  const uint4 x = __ldg((const uint4 *)p);
  return {{x.x, x.y, x.z, x.w}};
}

// Brings a thread's runs of four entries to shared memory, two ahead, and then repeats the last. Its warp may read them.
// Only codes of three words may have highs.
template <int L> class Queue {
  static constexpr int STAGES = 3, BYTES = 1 + L / 3;
  const char *from[L + 2];
  u32 pitch, stage = 0, highs;
  int left;

 public:
  struct Stage {
    Run<u32, 4> words[L][THREADS];
    u32 levels[1 + L / 3][THREADS];
  };
  using Stages = Stage[STAGES];

  DEVICE Queue(const AnyCodes &codes, u32 first, u32 pitch, int count, Stages &stages) : pitch(pitch), highs(!!codes.highs), left(count) {
    UNROLL for (int l = 0; l < L; l++) from[l] = (const char *)(codes.words + l * codes.n + first);
    UNROLL for (int h = 0; h < 2; h++) from[L + h] = (const char *)codes.levels + h * highs * codes.n + first;
    UNROLL for (int i = 1; i < STAGES; i++) fetch(stages);
  }

  DEVICE void fetch(Stages &stages) {
    UNROLL for (int l = 0; l < L; l++) __pipeline_memcpy_async(stages[stage].words[l] + threadIdx.x, from[l], 16);
    UNROLL for (int h = 0; h < BYTES; h++) {
      asm volatile("{.reg .pred p; setp.eq.u32 p, %2, 0; cp.async.ca.shared.global [%0], [%1], 4, p;}"
                   ::"r"((u32)__cvta_generic_to_shared(stages[stage].levels[h] + threadIdx.x)), "l"(from[L + h]), "r"(h ? highs : 1) : "memory");
    }
    __pipeline_commit(), stage = stage + 1 < STAGES ? stage + 1 : 0, pitch = --left > 0 ? pitch : 0;
    UNROLL for (int l = 0; l < L + 2; l++) from[l] = moved(from[l], l < L ? 4 * pitch : pitch);
  }

  DEVICE const Stage &next(Stages &stages) { return __pipeline_wait_prior(STAGES - 2), __syncwarp(), fetch(stages), stages[stage]; }
  DEVICE ~Queue() { __pipeline_wait_prior(0), __syncwarp(); }
};

// For entry i and those under it, in so many rows.
static __device__ __noinline__ void addBoxedPairs(Fe *terms, const PassJob &job, u32 i, u32 row, int rows) {
  for (const AnyCodes &codes = job.codes; rows--; row++, i += 4 * job.pitch) {
    if (codes.top(i) < BOXED) continue;
    const Fe x = missing(codes, i, false);
#pragma unroll 1
    for (int d = 0; d < 4; d++) terms[d] += x * job.byRow[row * job.rowSize + 2 * (codes.site.last + codes.level(i) - codes.level(i ^ d)) + 1];
  }
}

// A distance times any B is its mantissa times a scale that follows from the difference of their levels. The block takes
// a quarter of its cells at a time. A thread has entry i, and a sum for each entry i ^ d.
template <int L> struct FirstPass<Gate<Distance<L>, Level>> {
  static constexpr int BLOCKS = 2;
  Queue<L>::Stages stages;
  Fe terms[THREADS][9];
  u32 firsts[THREADS];

  DEVICE void run(const PassJob &job, const Place &place, const Coins &) {
    const u32 t = threadIdx.x, i = t % 4, lane = t % 32, rowBytes = sizeof(Fe) * job.rowSize, pitch = 4 * job.pitch, rows = min(job.steps, job.rows - place.row);
    const Fe *table = job.byRow + place.row * job.rowSize;
    auto apart = [&](u32 bytes, int d, u32 sum) {  // adds 32 times byte i less byte i ^ d
      if (d) asm("dp4a.u32.s32 %0, %1, %2, %0;" : "+r"(sum) : "r"(bytes), "r"(0x20 << 8 * i | 0xe0 << 8 * (i ^ d)));
      return sum;
    };
    firsts[t] = 4 * place.run, __syncthreads();
#pragma unroll 1
    for (int quarter = 0; quarter < 4; quarter++) {
      const u32 cell = (quarter * THREADS + t) / 4, ahead = min(lane / 8, rows - 1);
      Queue<L> queue(job.codes, firsts[cell / 8 * 8 + lane % 8] + ahead * pitch, 4 * pitch, (rows - ahead + 3) / 4, stages);
      Products<L> sum[4];
      u32 boxed = 0;  // a bit for four rows of every 128
#pragma unroll(L < 3 ? 3 : 1)
      for (u32 row = 0, middle = 32 * job.codes.site.last; row < rows; row += 4) {
        const auto &stage = queue.next(stages);
        u32 highest = 0;
        UNROLL for (int r = 0; r < 4; r++, middle += rowBytes) {
          const u32 at = t - lane + lane / 4 + 8 * r;
          Words<L> x;
          UNROLL for (int l = 0; l < L; l++) x.w[l] = stage.words[l][at].at[i];
          const u32 own = middle - 16 * x.fill();
          highest = max(highest, x.w[L - 1]), x = magnitude(x);
          UNROLL for (int d = 0; d < 4; d++) sum[d].add(fetched(moved(table, apart(stage.levels[0][at], d, own) + (L > 2) * 256 * apart(stage.levels[L / 3][at], d, 0))), x);
        }
        boxed |= shiftedUp(0, highest >= BOXED, row / 4);
      }
      Fe totals[4];
      UNROLL for (int d = 0; d < 4; d++) totals[d] = reduced(sum[d].whole());
      for (; boxed; boxed &= boxed - 1)
        for (u32 row = 4 * __ffs(boxed) - 4; row < rows; row += 128) addBoxedPairs(totals, job, firsts[cell] + row * pitch + i, place.row + row, min(rows - row, 4));
      UNROLL for (int d = 0; d < 4; d++) {
        Fe x = totals[d];
        if (d & 1) x += shuffleXor(x, 1);
        if (d & 2) x += shuffleXor(x, 2);
        terms[cell][pointOf(i, i ^ d)] = x;
      }
    }
    __syncthreads(), putCrossTerms(job, place, [&](int point) { return terms[t][point]; });
  }
};

// The row's table is B's. A thread folds one corner, and takes the side that leads to the next one and every fourth row's middle.
template <int L> struct SecondPass<Gate<Distance<L>, Level>> {
  using A = Distance<L>;
  static constexpr int BLOCKS = 2;
  Queue<L>::Stages stages;
  Brought<4 * A::SCALES> ofA;

  DEVICE void run(const PassJob &job, const Place &given, const Coins &) {
    const u32 t = threadIdx.x, corner = t % 4, steps = job.steps;
    ofA.start(job.tables[0]), awaitTables();
#pragma unroll 1
    for (int quarter = 0; quarter < 4; quarter++) {
      Place place = given;
      place.run = __shfl_sync(~0u, given.run, 8 * quarter + t / 4 % 8), place.number = __shfl_sync(~0u, given.number, 8 * quarter + t / 4 % 8);
      Queue<L> queue(job.codes, 16 * place.run + 4 * corner, 16 * job.pitch, steps, stages);
      const Fe *table = job.byRow + place.row * job.rowSize;
      Products<4> side;
      TightSum middle;
#pragma unroll 1
      for (u32 step = 0; step < steps;) {
        Residue all[2] = {};
#pragma unroll 1
        for (const u32 end = min(step + 4, steps); step < end; step++, table += 4 * Level::SCALES) {
          const auto &stage = queue.next(stages);
          Entries<4, L> e;
          UNROLL for (int l = 0; l < L; l++) e.words[l] = stage.words[l][t];
          e.levels = {stage.levels[0][t]}, e.highs = {(L > 2) * stage.levels[L / 3][t]};
          Residue scales[4];
          UNROLL for (int j = 0; j < 4; j++) scales[j] = fetched(moved(table, Level::offset(e, j)) + j * Level::SCALES);
          Residue x[2][1] = {fold<A, 4>(e, 0, ofA.at), trimmed<2>(scales[0] + scales[1] + scales[2] + scales[3])};
          mend<A, 4>(x[0], e, job, 4 * (place.run + step * job.pitch) + corner);
          UNROLL for (int u = 0; u < 2; u++) {
            const Residue four = Corner::plusLane(*x[u] = Corner::plusLane(*x[u], 0x2031 >> 4 * corner & 3), 3 - corner);
            if (step % 4 == corner) all[u] = four;
          }
          side.add(*x[0], *x[1]);
        }
        middle.add(all[0], all[1]);
      }
      Fe total = reduced(middle.whole());
      total += shuffleXor(total, 1), total += shuffleXor(total, 2);
      putGrid(job, place, 0x5672 >> 4 * corner & 7, reduced(side.whole())), putGrid(job, place, 8, total);
    }
  }
};

}  // namespace exact
