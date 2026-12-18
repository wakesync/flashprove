// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The kernels of a sum-check.
//
// The next few variables cut a summand into cells. Its grid is the sum over cells of its values at the points
// 0, 1, infinity, 2, 3, ... of each of those variables, as many as the degree needs. The value at infinity is the
// leading coefficient. From one grid the host answers all those rounds; then one fold binds their variables.
#pragma once
#include <cuda_pipeline.h>

#include "machine.h"

namespace {

constexpr int MAX_ROUNDS = 62, MAX_DIMS = 12, MAX_OPERANDS = 8;
constexpr int MAX_STEP = 6;  // variables in one grid or fold
constexpr int FOLD_THREADS = 256, POINT_THREADS = 256, CELL_THREADS = 128, CELL_BLOCKS = 2;  // on a multiprocessor

#define FOR(i, n) _Pragma("unroll") for (int i = 0; i < n; i++)

__device__ __forceinline__ void toCache(const void *p) { asm volatile("prefetch.global.L2 [%0];" ::"l"(p)); }

// Starts a copy to shared memory, or of zeros. It goes through the first cache, since a thread's copies share sectors.
template <class T> __device__ __forceinline__ void startCopy(T *to, const void *from, bool wanted = true) {
  const u32 address = __cvta_generic_to_shared(to), bytes = wanted ? sizeof(T) : 0;
  asm volatile("cp.async.ca.shared.global [%0], [%1], %2, %3;" ::"r"(address), "l"(from), "n"(sizeof(T)), "r"(bytes) : "memory");
}

// An operand as a function of the unbound variables, which are the bits of a "place", the earliest lowest.
struct alignas(16) Array {
  struct alignas(16) Dim {
    i64 stride;
    u32 n;
    u16 shift, bits;

    HD u32 index(u64 place) const { return place >> shift & ((1ull << bits) - 1); }
  } dim[MAX_DIMS];
  void *p;
  i64 digitStride;
  int dims;
  i8 digits;  // none for elements
  Bf16 bf16;
  int pow;
  u32 varies;  // the variables of a cell that it has

  // False where the operand is padding.
  HD bool locate(u64 place, i64 &entry) const {
    bool inside = true;
    entry = 0;
#pragma unroll 1
    for (int d = 0; d < dims; d++) {
      Dim x = dim[d];
      inside &= x.index(place) < x.n;
      entry += x.index(place) * x.stride;
    }
    return inside;
  }

  // Four neighbouring integers, four digits at a time.
  template <class Word> __device__ __forceinline__ void readFour(Word wordOf, Fe (&x)[4]) const {
    constexpr u32 BIAS = 0x80808080;
    i128 sum[4] = {};
#pragma unroll 1
    for (int first = (digits - 1) / 4 * 4; first >= 0; first -= 4) {
      u32 w[4];
      FOR(d, 4) w[d] = first + d < digits ? wordOf(first, d) : 0;
      FOR(i, 4) {
        const u32 bytes = __byte_perm(__byte_perm(w[0], w[1], 0x40 + 0x11 * i), __byte_perm(w[2], w[3], 0x40 + 0x11 * i), 0x5410);
        sum[i] = (sum[i] << 32) + ((i64)(bytes ^ BIAS) - BIAS);
      }
    }
    FOR(i, 4) x[i] = fromSigned(sum[i]);
  }

  // Reads the first count of these entries, and fills up with zeros.
  template <int N> HD void read(const i64 (&entry)[N], u32 count, Fe (&x)[N]) const {
#ifdef __CUDA_ARCH__
    if constexpr (N == 4) {
      const bool adjacent = count == 4 && entry[1] == entry[0] + 1 && entry[2] == entry[0] + 2;
      auto wordOf = [&](int first, int d) { return load((const u32 *)((const i8 *)p + (first + d) * digitStride + entry[0])); };
      if (digits && !bf16 && adjacent && (((size_t)p + entry[0]) | digitStride) % 4 == 0) return readFour(wordOf, x);
    }
#endif
    if (bf16) {
#ifdef __CUDA_ARCH__
      u16 bits[N];
      FOR(i, N) bits[i] = i < count ? load((const u16 *)p + entry[i]) : 0;
      FOR(i, N) x[i] = bf16.element(bits[i]);
#endif
    } else if (digits) {
      i128 sum[N] = {};
#pragma unroll 1
      for (int d = digits; d--;) {
        const i8 *bytes = (const i8 *)p + d * digitStride;
        FOR(i, N) sum[i] = (sum[i] << 8) + (i < count ? load(bytes + entry[i]) : 0);
      }
      FOR(i, N) x[i] = fromSigned(sum[i]);
    } else {
      FOR(i, N) {
        ulonglong2 words = i < count ? load((const ulonglong2 *)p + entry[i]) : ulonglong2{0, 0};
        x[i] = {words.x, words.y};
      }
    }
  }

  HD Fe at(u64 place) const {
    i64 entry;
    Fe x[1];
    bool inside = locate(place, entry);
    read({entry}, inside, x);
    return x[0];
  }

  __device__ void prefetch(i64 entry) const {
    const i8 *first = (const i8 *)p + entry * (bf16 ? 2 : digits ? 1 : sizeof(Fe));
#pragma unroll 1
    for (int d = 0; d < max(digits, 1); d++) toCache(first + d * digitStride);
  }

  template <class T> static HD T load(const T *from) {
#ifdef __CUDA_ARCH__
    __builtin_assume(__isGlobal(from));
#endif
    return *from;
  }
};

// One launch serves many jobs, each with its own run of blocks.
template <class Job> struct Jobs {
  const uint4 *pieces;  // those of the jobs that aren't 0
  const u16 *places;
  const u32 *starts;   // of each job's pieces, and their end
  const u16 *ofBlock;
  bool waits;

  __device__ void pick(Job &shared) const {
    const u32 *own = starts + ofBlock[blockIdx.x], first = own[0], end = own[1];
    for (int i = threadIdx.x; i < sizeof(Job) / 16; i += blockDim.x) ((uint4 *)&shared)[i] = {};
    __syncthreads();
    for (u32 i = first + threadIdx.x; i < end; i += blockDim.x) ((uint4 *)&shared)[places[i]] = pieces[i];
    __syncthreads();
  }

  // A kernel starts once all blocks of the one before it have come this far. So only a trip's first grid kernel
  // has to wait for the fold, and the others run beside it.
  __device__ void awaitOperands() const {
    if (waits) cudaGridDependencySynchronize();
    cudaTriggerProgrammaticLaunchCompletion();
  }
};

__global__ void postKernel(Mail mail) { mail.post(); }

// ---- Folding. A thread binds up to two variables, and neighbouring lanes the rest.

struct Coins {
  Fe r[MAX_ROUNDS];
};

struct FoldJob {
  Array in;                   // one row: the dims that lose variables, without gaps between their bits
  Array::Dim rows[MAX_DIMS];  // the other dims; the last one in use has no n
  i64 abreast;                // rows that lie side by side, and aren't counted in those
  Fe *out;
  i64 threads;
  u32 columns;  // of a folded row
  int firstBlock, blocks;
  int variables, inThread;
  int round[MAX_STEP];
  int home;  // whether out is in host memory
  int flat;  // whether output i is made of the entries 4i to 4i + 3
};

__global__ void __launch_bounds__(FOLD_THREADS) foldKernel(Jobs<FoldJob> jobs, Coins coins, u32 *counter, Mail mail) {
  __shared__ FoldJob job;
  jobs.pick(job);
  Fe r = job.inThread > 0 ? coins.r[job.round[0]] : Fe{}, s = job.inThread > 1 ? coins.r[job.round[1]] : Fe{}, rs = r * s;
  Fe weight[4] = {Fe{1} - r - (s - rs), r - rs, s - rs, rs};
  int inLanes = job.variables - job.inThread;
  jobs.awaitOperands();
  for (i64 i = (blockIdx.x - job.firstBlock) * FOLD_THREADS + threadIdx.x; job.flat && i < job.threads; i += job.blocks * FOLD_THREADS) {
    Fe x[4];
    job.in.read({4 * i, 4 * i + 1, 4 * i + 2, 4 * i + 3}, 4, x);
    Acc sum;
    FOR(k, 4) sum.add(x[k], weight[k]);
    job.out[i] = sum.value();
  }
  for (i64 base = (blockIdx.x - job.firstBlock) * FOLD_THREADS; !job.flat && base < job.threads; base += job.blocks * FOLD_THREADS) {
    i64 i = base + threadIdx.x, entry;
    u32 target = i >> inLanes, lane = i & ((1 << inLanes) - 1), abreast = job.abreast, row = target / abreast / job.columns;
    u64 place = (u64(target / abreast % job.columns) << inLanes | lane) << job.inThread;
    u32 count = job.in.locate(place, entry) && i < job.threads, d = 0;
    for (; job.rows[d].n; row /= job.rows[d++].n) entry += row % job.rows[d].n * job.rows[d].stride;
    entry += row * job.rows[d].stride + target % abreast;
    Array::Dim low = job.in.dim[0];
    if (count && job.inThread) count = min(1 << job.inThread, low.n - low.index(place));
    Fe x[4];
    job.in.read({entry, entry + low.stride, entry + 2 * low.stride, entry + 3 * low.stride}, count, x);
    Acc sum;
#pragma unroll
    for (int k = 0; k < 4; k++) sum.add(x[k], weight[k]);
    Fe value = sum.value();
    for (int v = 0; v < inLanes; v++)
      value = mulAdd(coins.r[job.round[job.inThread + v]], shuffleXor(value, 1 << v) - value, value);
    if (i < job.threads && lane == 0) job.out[target] = value;
  }
  if (!counter) return;
  if (lastToArrive(counter, gridDim.x) && threadIdx.x == 0) mail.post();
}

// ---- Grids

// A thread for each point of a cell: any degree, and many variables at once if the summand is small.

struct PointJob {
  Array in[MAX_OPERANDS];  // those without dims come last
  i64 cells;
  int firstBlock, blocks;
  int operands, constants, variables, points, out;
  int side[MAX_STEP];
};

__global__ void __launch_bounds__(POINT_THREADS) pointKernel(Jobs<PointJob> jobs, Totals totals, Mail mail) {
  __shared__ PointJob job;
  __shared__ Fe values[MAX_OPERANDS][POINT_THREADS];
  jobs.pick(job);
  u32 me = threadIdx.x, points = job.points, cell = me / points, point = me % points, cells = POINT_THREADS / points;

  // A point that isn't a corner lies on the line through two earlier ones, along the last variable that isn't 0 or 1.
  int corner = 0, along = -1, position = 0, step = 0;
  for (u32 v = 0, rest = point, unit = 1; v < job.variables; rest /= job.side[v], unit *= job.side[v++]) {
    int digit = rest % job.side[v];
    if (digit > 1) along = v, position = digit, step = unit;
    else corner |= digit << v;
  }

  Fe sum{};
  jobs.awaitOperands();
  for (i64 base = (blockIdx.x - job.firstBlock) * cells; base < job.cells; base += job.blocks * cells) {
    bool live = cell < cells && base + cell < job.cells;
    for (int o = 0; along < 0 && o < job.operands; o++) {
      i64 entry;
      Fe x[1];
      bool inside = job.in[o].locate((base + cell) << job.variables | corner, entry) && live;
      if (inside && !job.in[o].digits) __pipeline_memcpy_async(&values[o][me], (const Fe *)job.in[o].p + entry, sizeof(Fe));
      else job.in[o].read({entry}, inside, x), values[o][me] = x[0];
    }
    __pipeline_commit(), __pipeline_wait_prior(0);
    for (int v = 0; v < job.variables; v++) {
      __syncthreads();
      for (int o = 0; v == along && o < job.operands; o++) {
        Fe value = values[o][me - (position - 1) * step], slope = value - values[o][me - position * step];
#pragma unroll 1
        for (int x = 2; x < position; x++) value += slope;
        values[o][me] = position == 2 && job.in[o].varies >> v & 1 ? slope : value;
      }
    }
    Fe product = values[0][me];
#pragma unroll 1
    for (int o = 0; o < job.operands; o++)
#pragma unroll 1
      for (int i = o == 0; i < job.in[o].pow; i++) product *= values[o][me];
    sum += product;
    __syncthreads();
  }

  for (u32 left = cells; left > 1; left = (left + 1) / 2) {
    if (cell >= (left + 1) / 2 && cell < left) values[0][me] = sum;
    __syncthreads();
    if (cell < left / 2) sum += values[0][me + (left + 1) / 2 * points];
  }
  if (cell == 0) {
    for (int o = job.operands; o < job.operands + job.constants; o++)
      for (int i = 0; i < job.in[o].pow; i++) sum *= job.in[o].at(0);
    totals.add(job.out + point, sum);
  }
  totals.leave(mail);
}

// A thread for each pair of entries, for a product of many long rows. It takes the factors two at a time.
template <int N> __device__ __forceinline__ void sumPairs(const PointJob &job, Fe (*sums)[CELL_THREADS]) {
  Fe total[N + 1] = {};  // at 0, 1, ..., N - 1 and infinity
  for (i64 i = (blockIdx.x - job.firstBlock) * CELL_THREADS + threadIdx.x; i < job.cells; i += job.blocks * CELL_THREADS) {
    Fe product[N + 1];
    FOR(o, (N + 1) / 2) {
      Fe a[2], b[2];
      job.in[2 * o].read({2 * i, 2 * i + 1}, 2, a);
      Fe value = a[0], step = a[1] - a[0], lead = step, bend{};
      if (2 * o + 1 < N) {
        job.in[2 * o + 1].read({2 * i, 2 * i + 1}, 2, b);
        value = a[0] * b[0], lead *= b[1] - b[0], step = a[1] * b[1] - value, bend = lead + lead;
      }
      FOR(x, N + 1) {
        const Fe y = x < N ? value : lead;
        if (2 * o + 2 < N) product[x] = o ? product[x] * y : y;
        else total[x] = mulAdd(product[x], y, total[x]);
        value += step;
        if (2 * o + 1 < N) step += bend;
      }
    }
  }
  FOR(x, N + 1) sums[x < 2 ? x : x < N ? x + 1 : 2][threadIdx.x] = total[x];
}

__global__ void __launch_bounds__(CELL_THREADS, 3) pairKernel(Jobs<PointJob> jobs, Totals totals, Mail mail) {
  __shared__ PointJob job;
  __shared__ Fe sums[MAX_OPERANDS + 1][CELL_THREADS];
  jobs.pick(job);
  jobs.awaitOperands();
  if (job.operands == 5) sumPairs<5>(job, sums);
  else if (job.operands == 6) sumPairs<6>(job, sums);
  else if (job.operands == 7) sumPairs<7>(job, sums);
  else sumPairs<8>(job, sums);
  __syncthreads();
  if (const u32 point = threadIdx.x / 8; point <= job.operands) {
    Fe share{};
    for (int i = threadIdx.x % 8; i < CELL_THREADS; i += 8) share += sums[point][i];
    totals.add(job.out + point, share);
  }
  totals.leave(mail);
}

// A thread for each cell: one or two variables of degree up to 4. A thread's cells lie on a line along one dim, so
// the operands without that dim can wait till the end. The others have a degree up to 3.

struct CellJob {
  // First those on the line, then the others. In both, the ones that vary in a cell come first, with a square as two.
  Array in[MAX_OPERANDS + 4];
  i64 lineStride[4], cornerStride[3][2];
  Array::Dim start[MAX_DIMS];  // a thread's number, in the radix of these n, is its first cell
  Array::Dim line;
  u64 edgeMask, edge;  // a place is padding if these bits of it reach the edge
  int threads, dims, along, step;
  int firstBlock, blocks;
  int degree, onLine, operands, variables, side[2], out;
  bool inWords[3];  // each digit of a cell's corners fills a word
  bool small, squares;  // shapes with sums of their own
};

// A factor's values at the points, from its corners.
__device__ __forceinline__ void extend(const Fe (&x)[4], Fe (&g)[4][4], u32 varies = 3) {
  g[0][0] = x[0], g[0][1] = x[1], g[1][0] = x[2], g[1][1] = x[3];
  auto along = [](Fe zero, Fe one, Fe &infinity, Fe &two, bool has) { infinity = has ? one - zero : one, two = one + (one - zero); };
  FOR(i, 2) along(g[0][i], g[1][i], g[2][i], g[3][i], varies & 2);
  FOR(i, 4) along(g[i][0], g[i][1], g[i][2], g[i][3], varies & 1);
}

// From 3 x 3 to 4 x 4 points of a product of two factors.
__device__ __forceinline__ void extendProduct(Fe (&g)[4][4]) {
  auto atTwo = [](Fe zero, Fe one, Fe infinity) { return (one + infinity) - (zero - (one + infinity)); };
  FOR(i, 3) g[3][i] = atTwo(g[0][i], g[1][i], g[2][i]);
  FOR(i, 4) g[i][3] = atTwo(g[i][0], g[i][1], g[i][2]);
}

// Puts the point 3 in the place of 2, along these variables.
__device__ __forceinline__ void moveToThree(Fe (&g)[4][4], u32 variables, bool cubic) {
  if (!variables) return;
#pragma unroll 1
  for (int v = 0; v < 2; v++) {
    FOR(y, 4) {
      const Fe third = g[y][3] - g[y][1] + (cubic ? g[y][2] + g[y][2] : Fe{});
      if (variables >> v & 1) g[y][3] = g[y][0] + third + third + third;
    }
    FOR(y, 4) FOR(x, y) g[y][x] = std::exchange(g[x][y], g[y][x]);
  }
}

// A thread's sums, but for the operands that aren't on its line. Elements and words come a cell ahead, into "staged".
template <int DEGREE>
__device__ __forceinline__ void sumLine(const Jobs<CellJob> &jobs, const CellJob &job, u64 start, u32 cells, Fe (&sum)[4][4], Fe (*staged)[CELL_THREADS]) {
  bool weighted = job.onLine > DEGREE;
  i64 entry[DEGREE + 1];
  FOR(o, DEGREE + 1) job.in[o].locate(start, entry[o]);

  Acc lazy[3][3];
  Fe corner[DEGREE][4], a[4][4], b[4][4];
  auto own = [&](int o, int i) { return &staged[4 * o + i][threadIdx.x]; };
  auto at = [&](int o, int i) { return entry[o] + i % 2 * job.cornerStride[o][0] + i / 2 * job.cornerStride[o][1]; };
  u32 count;
  auto fetch = [&](u64 place) {
    count = min(u64(1) << job.variables, job.edge - (place & job.edgeMask));
    FOR(o, DEGREE) {
      const Array &in = job.in[o];
      if (!in.digits) {
        const Fe *from[4];
        FOR(i, 4) from[i] = (const Fe *)in.p + (i < count ? at(o, i) : entry[o]);
        FOR(i, 4) startCopy(own(o, i), from[i], i < count);
      } else if (job.inWords[o]) {
#pragma unroll 1
        for (int d = 0; d < in.digits; d++) startCopy((u32 *)own(o, d >> 2) + (d & 3), (const i8 *)in.p + d * in.digitStride + entry[o]);
      } else if (threadIdx.x % 4 < count) {
        in.prefetch(at(o, threadIdx.x % 4));  // Either the corners or the threads share sectors.
      }
    }
    if (weighted && !job.in[DEGREE].digits) startCopy(own(DEGREE, 0), (const Fe *)job.in[DEGREE].p + entry[DEGREE]);
  };

  jobs.awaitOperands();
  if (cells) fetch(start);
  for (u64 place = start; cells; cells--, place += u64(job.step) << job.line.shift) {
    Fe weight[1] = {1};
    asm volatile("cp.async.wait_all;" ::: "memory");
    FOR(o, DEGREE) {
      if (!job.in[o].digits) {
        FOR(i, 4) corner[o][i] = *own(o, i);
      } else if (job.inWords[o]) {
        job.in[o].readFour([&](int first, int d) { return ((const u32 *)own(o, first >> 2))[d]; }, corner[o]);
      } else {
        job.in[o].read({at(o, 0), at(o, 1), at(o, 2), at(o, 3)}, count, corner[o]);
      }
    }
    if (weighted && job.in[DEGREE].digits) job.in[DEGREE].read({entry[DEGREE]}, 1, weight);
    else if (weighted) weight[0] = *own(DEGREE, 0);
    FOR(o, DEGREE + 1) entry[o] += job.lineStride[o];
    if (cells > 1) fetch(place + (u64(job.step) << job.line.shift));
#pragma unroll 1
    for (int o = DEGREE; o < job.onLine; o++)
#pragma unroll 1
      for (int i = o == DEGREE; i < job.in[o].pow; i++) weight[0] *= job.in[o].at(place);

    if constexpr (DEGREE == 1) {
      FOR(i, 4) lazy[i / 2][i % 2].add(corner[0][i], weight[0]);
    } else {
      if (weighted) {
        FOR(i, 4) corner[0][i] *= weight[0];
      }
      extend(corner[0], a), extend(corner[1], b);
      if constexpr (DEGREE == 2) {
        FOR(x, 3) lazy[0][x].add(a[0][x], b[0][x]);
        if (job.variables == 1) continue;
        FOR(y, 2) FOR(x, 3) lazy[y + 1][x].add(a[y + 1][x], b[y + 1][x]);
      } else {
        FOR(y, 3) FOR(x, 3) a[y][x] *= b[y][x];
        extendProduct(a), extend(corner[2], b);
        FOR(y, 4) FOR(x, 4) sum[y][x] = mulAdd(a[y][x], b[y][x], sum[y][x]);
      }
    }
  }
  if constexpr (DEGREE == 1) {
    extend({lazy[0][0].value(), lazy[0][1].value(), lazy[1][0].value(), lazy[1][1].value()}, sum);
  } else if constexpr (DEGREE == 2) {
    FOR(y, 3) FOR(x, 3) sum[y][x] = lazy[y][x].value();
    if (max(job.side[0], job.side[1]) > 3) extendProduct(sum);
  }
}

#ifdef LONG
__device__ __noinline__ void addCubic(const Fe *weights, const Fe *x, Fe *sum) {
  Fe a[4][4], b[4][4];
  extend({weights[0], weights[1], weights[2], weights[3]}, a), extend({x[0], x[1], x[2], x[3]}, b);
  FOR(y, 3) FOR(k, 3) a[y][k] *= b[y][k];
  extendProduct(a);
  FOR(y, 4) FOR(k, 4) sum[4 * y + k] = mulAdd(a[y][k], b[y][k], sum[4 * y + k]);
}

// The same for public weights times a square. Where a cell has one weight, nothing is cubic.
__device__ __forceinline__ void sumSquares(const Jobs<CellJob> &jobs, const CellJob &job, u64 start, u32 cells, Fe (&sum)[4][4], Fe (*staged)[CELL_THREADS]) {
  i64 entry[2];
  FOR(o, 2) job.in[o].locate(start, entry[o]);
  auto fetch = [&](u64 place) {
    const u32 count = min(u64(4), job.edge - (place & job.edgeMask));
    FOR(o, 2) {
      FOR(i, 4) startCopy(&staged[4 * o + i][threadIdx.x], (const Fe *)job.in[o].p + entry[o] + (i < count) * (i % 2 * job.cornerStride[o][0] + i / 2 * job.cornerStride[o][1]), i < count);
      entry[o] += job.lineStride[o];
    }
  };
  Acc lazy[3][3];
  Fe cubic[16] = {}, w[4], x[4], a[4][4], b[4][4];
  jobs.awaitOperands();
  if (cells) fetch(start);
  for (u64 place = start; cells; cells--) {
    asm volatile("cp.async.wait_all;" ::: "memory");
    FOR(i, 4) w[i] = staged[i][threadIdx.x], x[i] = staged[4 + i][threadIdx.x];
    if (cells > 1) fetch(place += u64(job.step) << job.line.shift);
    if (w[0] != w[1] || w[0] != w[2] || w[0] != w[3]) {
      Fe given[8] = {w[0], w[1], w[2], w[3], x[0], x[1], x[2], x[3]};
      addCubic(given, given + 4, cubic);
      continue;
    }
    FOR(i, 4) w[i] *= x[i];
    extend(w, a), extend(x, b);
    FOR(y, 3) FOR(k, 3) lazy[y][k].add(a[y][k], b[y][k]);
  }
  FOR(y, 3) FOR(k, 3) sum[y][k] = lazy[y][k].value();
  extendProduct(sum);
  FOR(y, 4) FOR(k, 4) sum[y][k] = y == 2 || k == 2 ? cubic[4 * y + k] : sum[y][k] + cubic[4 * y + k];
}

// The same for integers of up to three digits times elements. The integers are raised, so that none is negative.
__device__ __forceinline__ void sumSmall(const Jobs<CellJob> &jobs, const CellJob &job, u64 start, u32 cells, Fe (&sum)[4][4], Fe (*staged)[CELL_THREADS]) {
  constexpr u32 RAISE = 1 << 26, BIAS = 0x808080;
  const bool weighted = job.onLine > 2;
  i64 entry[3];
  FOR(o, 3) job.in[o].locate(start, entry[o]);
  u32 *words = (u32 *)&staged[4][threadIdx.x];
  auto fetch = [&] {
    FOR(i, 4) startCopy(&staged[i][threadIdx.x], (const Fe *)job.in[1].p + entry[1] + i % 2 * job.cornerStride[1][0] + i / 2 * job.cornerStride[1][1], true);
    FOR(d, 3) if (d < job.in[0].digits) startCopy(words + d, (const i8 *)job.in[0].p + d * job.in[0].digitStride + entry[0]);
    if (weighted) startCopy(&staged[5][threadIdx.x], (const Fe *)job.in[2].p + entry[2]);
    FOR(o, 3) entry[o] += job.lineStride[o];
  };
  WordAcc lazy[3][3];
  Fe plain[4] = {}, x[4], b[4][4];
  FOR(d, 3) if (d >= job.in[0].digits) words[d] = 0;
  jobs.awaitOperands();
  if (cells) fetch();
  for (; cells; cells--) {
    asm volatile("cp.async.wait_all;" ::: "memory");
    FOR(i, 4) x[i] = staged[i][threadIdx.x];
    const Fe weight = staged[5][threadIdx.x];
    u32 a[3][3];
    FOR(i, 4) {
      const u32 bytes = __byte_perm(__byte_perm(words[0], words[1], 0x40 + 0x11 * i), __byte_perm(words[2], 0, 0x40 + 0x11 * i), 0x5410);
      a[i / 2][i % 2] = (bytes ^ BIAS) + (RAISE - BIAS);
    }
    if (cells > 1) fetch();
    if (weighted) {
      FOR(i, 4) x[i] *= weight;
    }
    FOR(i, 4) plain[i] += x[i];
    extend(x, b);
    FOR(i, 2) a[2][i] = a[1][i] - a[0][i] + RAISE;
    FOR(i, 3) a[i][2] = a[i][1] - a[i][0] + RAISE;
    FOR(y, 3) FOR(k, 3) lazy[y][k].add(b[y][k], a[y][k]);
  }
  extend(plain, b);
  FOR(y, 3) FOR(k, 3) sum[y][k] = lazy[y][k].value() - b[y][k] * Fe{RAISE};
  if (max(job.side[0], job.side[1]) > 3) extendProduct(sum);
}

#endif
template <bool SMALL> __global__ void __launch_bounds__(CELL_THREADS, CELL_BLOCKS + SMALL) cellKernel(Jobs<CellJob> jobs, Totals totals, Mail mail) {
  __shared__ CellJob job;
  __shared__ Fe sums[16][CELL_THREADS], scales[CELL_THREADS];
  jobs.pick(job);
  u32 me = (blockIdx.x - job.firstBlock) * CELL_THREADS + threadIdx.x;
  u64 start = 0;
  for (u32 d = 0, rest = me; d < job.dims; rest /= job.start[d++].n) start |= u64(rest % job.start[d].n) << job.start[d].shift;
  u32 cells = me < job.threads ? (job.line.n - 1 - job.line.index(start)) / job.step + 1 : 0;

  Fe line[4][4] = {};
#ifdef LONG
  if (SMALL) sumSmall(jobs, job, start, cells, line, sums);
  else if (job.squares) sumSquares(jobs, job, start, cells, line, sums);
  else
#endif
  if (job.degree == 1) sumLine<1>(jobs, job, start, cells, line, sums);
  else if (job.degree == 2) sumLine<2>(jobs, job, start, cells, line, sums);
  else sumLine<3>(jobs, job, start, cells, line, sums);

  // A fifth point takes further turns.
  const u32 five = (job.side[0] == 5) + 2 * (job.side[1] == 5);
#pragma unroll 1
  for (u32 moved = 0; moved <= five; moved += five == 2 ? 2 : 1) {
    Fe sum[4][4], a[4][4], scale{1};
    FOR(y, 4) FOR(x, 4) sum[y][x] = line[y][x];
    moveToThree(sum, moved, job.degree == 3);
#pragma unroll 1
    for (int o = job.onLine; o < job.operands; o++) {
      const Array &in = job.in[o];
      if (in.varies) {
        extend({in.at(start), in.at(start | 1), in.at(start | 2), in.at(start | 3)}, a, in.varies), moveToThree(a, moved, false);
        FOR(y, 4) FOR(x, 4) sum[y][x] *= a[y][x];
      } else {
#pragma unroll 1
        for (int i = 0; i < in.pow; i++) scale *= in.at(start);
      }
    }

    constexpr int TEAM = CELL_THREADS / 16;  // threads that total one point
    FOR(y, 4) FOR(x, 4) sums[4 * y + x][threadIdx.x] = sum[y][x];
    scales[threadIdx.x] = scale;
    __syncthreads();
    const int point = threadIdx.x / TEAM, y = moved / 2 ? 7 - point / 4 : point / 4, x = moved % 2 ? 7 - point % 4 : point % 4;
    Acc share;
    for (int i = threadIdx.x % TEAM; i < CELL_THREADS; i += TEAM) share.add(sums[point][i], scales[i]);
    __syncthreads();
    Fe total = share.value();
    for (int mask = 1; mask < TEAM; mask *= 2) total += shuffleXor(total, mask);
    if (threadIdx.x % TEAM == 0 && x < job.side[0] && y < job.side[1]) totals.add(job.out + y * job.side[0] + x, total);
  }
  totals.leave(mail);
}

#undef FOR

}  // namespace
