// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Inner folds: every entry of the output is the product of a row of x with a line of a table of weights.
#include <cuda_pipeline.h>

#include "../functions/ints/contract.cuh"
#pragma GCC diagnostic ignored "-Wmissing-field-initializers"

#include "coded.cuh"
#include "limbs.cuh"

namespace {

struct Job {
  Paths paths;
  Path xRow, xColumn, outEntry;
  Weights weights;
  Numbers x;
  Fe *out;
  i64 entries, results;  // of the table, and of the output
  u32 len, lines;
  bool add;
  void *table;

  __device__ __forceinline__ void store(i64 i, Fe value) const {
    Fe *to = out + paths.follow(outEntry, i);
    if (add) value += *to;
    *to = value;
  }
};

// ---- Short rows. The table has each line once for every digit.

__global__ void pairWeights(const Job job) {
  u32 i = blockIdx.x * 256 + threadIdx.x;
  if (i >= job.entries) return;  // whole warps
  uint4 *to = (uint4 *)job.table + i / job.len * job.len * job.x.digits + i % job.len / 32 * 32 + i % 4 * 8 + i % 32 / 4;
  Fe weight = job.weights.at(job.paths, i);
  for (int d = 0; d < job.x.digits; d++, weight = times256(weight)) to[d * job.len] = paired(weight);
}

// A warp takes 32 rows under one line, 32 M entries at a time. A thread has eight rows, and four of every 32 entries.
template <int M> __global__ void __launch_bounds__(128, 4) shortRows(const Job job) {
  constexpr int PITCH = 8 * (M | 1);  // four rows in a row share no bank
  __shared__ alignas(16) u32 stages[4][2][32][PITCH];
  auto &stage = stages[threadIdx.x / 32];
  u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, line = warp % job.lines;
  u32 each = (u32)job.results / job.lines, first = line * each + warp / job.lines * 32, end = (line + 1) * each;
  if (first >= end) return;

  i32 place = job.paths.follow(job.xRow, min(first + lane, end - 1)) >> 4;
  i32 column = job.paths.follow(job.xColumn, lane % (2 * M) * 16) >> 4, from[2 * M];
#pragma unroll
  for (int i = 0; i < 2 * M; i++)
    from[i] = __shfl_sync(~0u, place, (32 * i + lane) / (2 * M)) + __shfl_sync(~0u, column, (32 * i + lane) % (2 * M));
  const i8 *source = (const i8 *)job.x.p;
  u32 done = 0, turns = job.len / (32 * M) * job.x.digits;
  auto fetch = [&](u32 turn) {
#pragma unroll
    for (int i = 0; i < 2 * M; i++) {
      u32 piece = 32 * i + lane;
      __pipeline_memcpy_async((uint4 *)stage[turn % 2] + piece + (M % 2 ? 0 : piece / (2 * M) * 2), (const uint4 *)source + from[i], 16);
    }
    source += 32 * M, done += 32 * M;
    if (done == job.len) source += job.x.n - done, done = 0;
  };
  fetch(0);
  __pipeline_commit();

  // sum[i] belongs to row 4 (i ^ part) + lane / 8, so that all lanes give away the same sums at the end.
  u32 part = lane % 8;
  const uint4 *weights = (const uint4 *)job.table + line * job.len * job.x.digits + part;
  Limbs sum[8] = {};
#pragma unroll 1
  for (u32 turn = 0; turn < turns; turn++, weights += 32 * M) {
    if (turn + 1 < turns) fetch(turn + 1);
    __pipeline_commit();
    __pipeline_wait_prior(1);
    __syncwarp();
#pragma unroll
    for (int m = 0; m < M; m++) {
      uint4 w[4];
#pragma unroll
      for (int k = 0; k < 4; k++) w[k] = __ldg(weights + 32 * m + 8 * k);
#pragma unroll
      for (int i = 0; i < 8; i++) {
        u32 bytes = stage[turn % 2][4 * (i ^ part) + lane / 8][8 * m + part];
        sum[i].add(w[0], w[1], bytes, false), sum[i].add(w[2], w[3], bytes, true);
      }
    }
    __syncwarp();
    if (turns * M > 8 && (turns - turn) % 8 == 1) {
#pragma unroll
      for (int i = 0; i < 8; i++) sum[i].carry();
    }
  }
#pragma unroll
  for (int i = 7; i; i--) {
    int half = i >= 4 ? 4 : i >= 2 ? 2 : 1;
#pragma unroll
    for (int l = 0; l < 9; l++) sum[i - half].limb[l] += __shfl_xor_sync(~0u, sum[i].limb[l], half);
  }
  if (u32 row = first + 4 * part + lane / 8; row < end) job.store(row, sum[0].value());
}

// ---- Short rows of bfloat16 numbers. A block takes one line, and its warps 16 or 32 rows at a time, in so many turns.

// The table is [line][64 entries][step][entry], and the cache holds the steps that occur.
__global__ void stepWeights(const Job job) {
  const u32 len = roundUp(job.len, 64), at = blockIdx.x * 64 + threadIdx.x, line = at / len, i = at % len;
  storeSteps((int4 *)job.table + 64ll * STEPS * blockIdx.x + i % 4 * 16 + i % 64 / 4, 64,
             i < job.len ? job.weights.at(job.paths, line * job.len + i) : Fe{});
}

// A thread has eight rows, and four of every 64 entries. Rows of up to 32 need only a team of eight.
__global__ void __launch_bounds__(128, 3) shortHalves(const Job job, int turns, u32 team) {
  u32 line = blockIdx.x % job.lines, each = (u32)job.results / job.lines, end = (line + 1) * each, len = roundUp(job.len, 64);
  u32 lane = threadIdx.x % 32, part = lane & (team - 1), rows = 256 / team, first = line * each + (blockIdx.x / job.lines * turns * 4 + threadIdx.x / 32) * rows;
#pragma unroll 1
  for (; turns-- && first < end; first += 4 * rows) {
    // sum[i] belongs to the row of lane ^ i, so that all lanes give away the same sums at the end.
    u32 row = first + (team == 8 ? lane : lane / 16 * 8 + lane % 8);
    i32 place = job.paths.follow(job.xRow, min(row, end - 1)) >> 4, from[8] = {};
    uint2 x[8];
    auto load = [&](int i, u32 column) { return loadFourHalves((const u16 *)job.x.p + min(column + 4 * part, job.len - 4) + 16ll * from[i]); };
#pragma unroll
    for (int i = 0; i < 8; i++) from[i] = __shfl_xor_sync(~0u, place, i), x[i] = load(i, 0);

    SteppedSums sum[8];
#pragma unroll 1
    for (u32 column = 0; column < len; column += 64) {
      uint2 now[8];
#pragma unroll
      for (int i = 0; i < 8; i++) now[i] = std::exchange(x[i], load(i, column + 64));
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const int4 *steps = (const int4 *)job.table + ((i64)line * len + column) * STEPS + part;
#pragma unroll
        for (int i = 0; i < 8; i++) {
          const Stepped entry(now[i], k);
          sum[i].add(entry.integer, __ldg(steps + 16 * k + 64 * entry.step));
        }
      }
    }
#pragma unroll
    for (int i = 7; i; i--) {
      int half = i >= 4 ? 4 : i >= 2 ? 2 : 1;
      sum[i - half].addAcross(sum[i], half);
    }
    const Fe half = sum[0].value(), total = team == 8 ? half : half + shuffleXor(half, 8);
    if (part < 8 && row < end) job.store(row, total);
  }
}

// ---- The product of a pair of forms. A team of four threads takes a row's slots in turn.

// The table is [line][four slots][lane][slot].
__global__ void teamWeights(const Job job) {
  const u32 len = roundUp(job.len, 128), at = blockIdx.x * 128 + threadIdx.x, line = at / len, i = at % len;
  if (i < job.len) ((Fe *)job.table)[128 * blockIdx.x + i % 32 * 4 + i / 32 % 4] = job.weights.at(job.paths, line * job.len + i);
}

__global__ void __launch_bounds__(128) productRows(const Job job, const Pair pair) {
  const u32 own = blockIdx.x * 32 + threadIdx.x / 4, row = min(own, (u32)job.results - 1), first = job.paths.follow(job.xRow, row) >> 5;
  const auto *weights = (const ulonglong2 *)job.table + row / ((u32)job.results / job.lines) * roundUp(job.len, 128) + threadIdx.x % 4;
  CodedSum<false> sum;
#pragma unroll 1
  for (u32 at = threadIdx.x % 4; at < job.len / 32; at += 4, weights += 128) {
    PairSlot slot;
    u32 u[8], d[8];
    slot.load(pair, first + at), slot.unpack(pair, u, d);
    if (at % 32 >= 28) sum.add(std::exchange(sum, {}).value(), 1);
#pragma unroll
    for (int i = 0; i < 32; i++) {
      const ulonglong2 w = __ldg(weights + 4 * i);
      sum.add({w.x, w.y}, PairQuad<true>(pair, u[i % 8], d[i % 8]).product(pair, i / 8));
    }
  }
  Fe total = sum.value();
  total += shuffleXor(total, 1), total += shuffleXor(total, 2);
  if (threadIdx.x % 4 == 0 && own == row) job.store(row, total);
}

#ifdef MOD_Q
// The table is [line][entry].
__global__ void listWeights(const Job job) {
  if (const u32 i = blockIdx.x * 64 + threadIdx.x; i < job.entries) ((Fe *)job.table)[i] = job.weights.at(job.paths, i);
}

// Like shortHalves, by windows (limbs.cuh), with a new one for each turn.
__global__ void __launch_bounds__(128, 3) shortSifted(const Job job, int turns) {
  __shared__ SignedWords weights[1024];
  const u32 line = blockIdx.x % job.lines, each = (u32)job.results / job.lines, end = (line + 1) * each;
#pragma unroll 4
  for (u32 i = threadIdx.x; i < job.len; i += 128) weights[i] = SignedWords::of(((const Fe *)job.table)[line * job.len + i / 64 * 64 + i % 16 * 4 + i / 16 % 4]);
  __syncthreads();

  const u32 lane = threadIdx.x % 32, part = lane % 16;
#pragma unroll 1
  for (u32 first = line * each + (blockIdx.x / job.lines * turns * 4 + threadIdx.x / 32) * 16; turns-- && first < end; first += 64) {
    const u32 row = first + lane / 16 * 8 + lane % 8;
    i32 place = job.paths.follow(job.xRow, min(row, end - 1)) >> 4, from[8] = {};
    auto at = [&](int i, u32 column) { return (const u16 *)job.x.p + column + 16ll * from[i]; };
    uint2 x[8];
#pragma unroll
    for (int i = 0; i < 8; i++) from[i] = __shfl_xor_sync(~0u, place, i), x[i] = loadFourHalves(at(i, 4 * part));

    const Window window = Window::around((u32(&)[16])x);
    WordSums sum[8];
    u32 unusual = 0;  // a bit for each 64 columns
#pragma unroll 1
    for (u32 column = 0; column < job.len; column += 64) {
      uint2 now[8];
#pragma unroll
      for (int i = 0; i < 8; i++) now[i] = std::exchange(x[i], loadFourHalves(at(i, min(column + 64, job.len - 64) + 4 * part)));
      if (window.sift((u32(&)[16])now)) unusual |= 1 << column / 64;
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const SignedWords w = weights[column + 16 * k + part];
#pragma unroll
        for (int i = 0; i < 8; i++) sum[i].add(window.whole(k < 2 ? now[i].x : now[i].y, k), w);
      }
    }
#pragma unroll
    for (int i = 7; i; i--) {
      const int half = i >= 4 ? 4 : i >= 2 ? 2 : 1;
      sum[i - half].addAcross(sum[i], half);
    }
    Fe total = sum[0].value() * twoTo(window.shift + 1);
    for (unusual = __reduce_or_sync(~0u, unusual); unusual; unusual &= unusual - 1) {  // Each lane looks at 32 numbers of its own row.
      const u32 start = 64 * (__ffs(unusual) - 1);
      const u16 *own = at(0, start + part / 8 * 32);
      uint4 words[4] = {loadEightHalves(own), loadEightHalves(own + 8), loadEightHalves(own + 16), loadEightHalves(own + 24)};
      for (u32 found = window.sift((u32(&)[16])words), i; i = Window::firstOf(found), found; found &= found - 1)
        total += timesUnusual(weights[start + i % 4 * 16 + part / 8 * 8 + i / 4], own[i]);
    }
    total += shuffleXor(total, 8);
    if (part < 8 && row < end) job.store(row, total);
  }
}
#endif

// ---- Long rows, of up to 2^16 digits: the library multiplies x with the weights' sixteen signed bytes.

// The table is [line][byte][digit][entry], with the bytes in the order that gives each thread the sums of one word.
__global__ void splitWeights(const Job job) {
  u32 i = blockIdx.x * 256 + threadIdx.x;
  if (i >= job.entries) return;
  constexpr u128 BIAS = ~(u128)0 / 255 * 128;
  const i64 pitch = job.len * job.x.digits;
  u8 *to = (u8 *)job.table + i / job.len * 16 * pitch + i % job.len;
  Fe weight = job.weights.at(job.paths, i);
  for (int d = 0; d < job.x.digits; d++, to += job.len, weight = times256(weight)) {
    u128 biased = wide(weight) + BIAS;
    biased += WRAP & -(u64)(biased < BIAS);  // a weight that is too large gives up p
#pragma unroll
    for (int k = 0; k < 16; k++) to[(k / 4 * 2 + k / 2 % 2 * 8 + k % 2) * pitch] = (u8)(biased >> 8 * k) ^ 128;
  }
}

template <int V> struct LongRows {
  using Shape = cute::tuple<int, int, cute::tuple<int, int>, int>;
  using Tile = cute::tuple<cute::_128, cute::Int<16 * V>, cute::tuple<cute::_128, cute::_1>>;
  using Cluster = cute::tuple<cute::_1, cute::_1, cute::_1>;
  using StrideA = cute::tuple<i64, cute::tuple<cute::_1, i64>, i64>;
  using StrideB = StrideA;
  using SwizzleA = cute::GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedPingpong;
  using Order = void;

  Job job;
  int vectors, rows;
  i64 first;  // of the results

  template <class S, class T> __device__ __forceinline__ void operator()(const S &sums, T tile, int thread) const {
    const int row = 128 * cute::get<0>(tile) + thread / 2 % 2 * 64 + thread / 32 * 16 + thread % 2 * 8 + thread % 32 / 4;
#pragma unroll
    for (int v = 0; v < V; v++) {
      // Four lanes have a word each of four rows, and trade them.
      SteppedSums total;
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const int i = 8 * (k / 2 * V + v) + k % 2 * 2;
        total.word[k] = ofBytes(sums(i), sums(i + 1), sums(i + 4), sums(i + 5));
      }
      auto &w = total.word;
      trade(w[0], w[1], 1), trade(w[2], w[3], 1), trade(w[0], w[2], 2), trade(w[1], w[3], 2);
      const int vector = V * cute::get<1>(tile) + v;
      if (row < rows && vector < vectors) job.store(first + vector + vectors * (row + (i64)rows * cute::get<3>(tile)), total.value());
    }
  }
};

// Dims that follow one another both in x and in the table.
struct Level {
  std::vector<int> dims;
  i64 n = 1, xStride = 0, lineStride = 0;
};

// The table has a line for each index of the weights' dims outside the run. Those that x lacks, the vectors, count
// the fastest. The library can take one level for its rows and one for its batch, and the host loops over the rest.
struct Shape {
  std::vector<int> vectors, lineDims, loops;
  View lines;
  Level rows, batch;
  i64 calls;

  Shape(const Fold &f) : lines(listView(nullptr, Dims(f.dims.size()))) {
    auto isVector = [&](int d) { return f.weighted(d) && !has(f.x, d); };
    vectors = f.others(f.x, isVector);
    lineDims = vectors + f.others(f.x, [&](int d) { return f.weighted(d) && has(f.x, d); });
    for (i64 stride = 1; int d : lineDims) lines.s[d] = stride, stride *= f.dims[d];

    std::vector<Level> levels;
    for (int d : f.others(f.x, std::not_fn(isVector))) {
      auto continues = [&](Level &l) { return f.x.stride(d) == l.n * l.xStride && lines.s[d] == l.n * l.lineStride; };
      if (levels.empty() || !continues(levels.back())) levels.push_back({{}, 1, f.x.stride(d), lines.s[d]});
      levels.back().dims.push_back(d), levels.back().n *= f.dims[d];
    }
    std::ranges::stable_sort(levels, std::greater(), &Level::n);
    const bool pieces = !f.unbroken(f.x);  // Then rows that follow each other go together.
    if (pieces) std::ranges::stable_partition(levels, [](const Level &l) { return l.xStride == 128 && l.n >= 128; });
    i64 len = f.size(f.run);
    for (Level &l : levels) {
      if (rows.n == 1 && !l.lineStride && l.xStride >= (f.unbroken(f.x) ? len : 128) && !((l.n | l.xStride) >> 30)) rows = l;
      else if (batch.n == 1 && l.xStride > 0 && l.n < 1 << (pieces ? 20 : 16)) batch = l;
      else loops = loops + l.dims;
    }
    calls = f.size(loops);
  }
};

// The most entries that shortRows can take at a time, over 32. A row with gaps has to go at once.
int shortWidth(const Fold &f) {
  i64 len = f.size(f.run);
  int m = 5;
  while (m && (f.unbroken(f.x) ? len % (32 * m) : len - 32 * m)) m--;
  return m;
}

double shortCost(const Fold &f, const Shape &s) {
  i64 len = f.size(f.run), lines = f.size(s.lineDims), rows = lines * roundUp(volume(f.dims) / len / lines, 32), bytes = len * f.x.b->digits;
  if ((len > 1024 && !f.pair) || std::max(lines * bytes, rows) >> 30) return INFINITY;
  if (f.pair) return f.unbroken(f.x) ? (1.3 * rows + 30. * lines + 4000) * (roundUp(len, 128) + 32) + 2 * LAUNCH_COST : INFINITY;
  if (f.x.b->bf16) return f.unbroken(f.x) ? 100 * rows + (.8 * rows + 200. * lines) * roundUp(len, 64) + LAUNCH_COST : INFINITY;
  if (!shortWidth(f)) return INFINITY;
  return 15. * lines * bytes + rows * (15 + (.35 + .15 / shortWidth(f)) * bytes) + 2 * LAUNCH_COST;
}

double longCost(const Fold &f, const Shape &s) {
  double len = f.size(f.run), results = volume(f.dims) / len, entries = len * f.size(s.lineDims), digits = f.x.b->digits;
  if (len * digits > 1 << 16 || f.pair || f.x.l || f.x.b->bf16 || !(f.unbroken(f.x) || (digits == 1 && f.apart())) || std::max(entries, results) >= 1 << 30) return INFINITY;
  double tiles = s.calls * std::max<i64>(132, s.batch.n * ceilDiv(s.rows.n, 128) * ceilDiv(f.size(s.vectors), 2));
  return 25 * entries * digits + digits * (.22 * extent(f.dims, f.x) + .12 * tiles * 128 * roundUp(len, 128)) + 10 * results + (2 + 2 * s.calls) * LAUNCH_COST;
}

}  // namespace

double innerCost(const Fold &f) {
  Shape s(f);
  return std::min(shortCost(f, s), longCost(f, s));
}

Step prepareInner(Card &c, const Fold &f) {
  Shape s(f);
  i64 len = f.size(f.run);
  int vectors = f.size(s.vectors);
  bool isShort = shortCost(f, s) < longCost(f, s);
  Walk walk{f.dims, isShort ? f.others(f.x, [&](int d) { return !f.weighted(d); }) + s.lineDims
                            : s.vectors + s.rows.dims + s.batch.dims + s.loops};
  Job job{};
  job.weights = Weights::along({f.dims, f.run + s.lineDims}, f, job.paths);
  job.outEntry = job.paths.add(walk, f.out);
  job.x = Numbers::of(f.x), job.out = (Fe *)f.out.p;
  job.entries = len * f.size(s.lineDims), job.results = f.size(walk.order), job.len = len, job.add = f.add;
  if (f.pair) {
    job.xRow = job.paths.add(walk, f.x), job.lines = f.size(s.lineDims), job.table = c.scratch<Fe>(job.lines * roundUp(len, 128));
    return [=, pair = *f.pair, &c] {
      teamWeights<<<job.lines * ceilDiv(len, 128), 128, 0, c.stream>>>(job);
      productRows<<<ceilDiv(job.results, 32), 128, 0, c.stream>>>(job, pair);
    };
  }
  if (f.piece) {
    job.xRow = job.paths.add(walk, f.x), job.lines = f.size(s.lineDims), job.x.bf16 = f.piece;
    int team = len <= 32 ? 8 : 16, rows = 1024 / team, turns = std::clamp<i64>(job.results / (rows * 12 * c.sms), 1, 8);
#ifdef MOD_Q
    if (len % 64 == 0 && len > 128) {
      job.table = c.scratch<Fe>(job.entries);
      return [=, &c] {
        listWeights<<<job.entries / 64, 64, 0, c.stream>>>(job);
        shortSifted<<<job.lines * ceilDiv(job.results / job.lines, rows * turns), 128, 0, c.stream>>>(job, turns);
      };
    }
#endif
    job.table = c.scratch<int4>(STEPS * job.lines * roundUp(len, 64));
    return [=, &c] {
      stepWeights<<<job.lines * ceilDiv(len, 64), 64, 0, c.stream>>>(job);
      shortHalves<<<job.lines * ceilDiv(job.results / job.lines, rows * turns), 128, 0, c.stream>>>(job, turns, team);
    };
  }
  job.table = c.scratch<Fe>(job.entries * job.x.digits);
  if (isShort) {
    job.xRow = job.paths.add(walk, f.x), job.xColumn = job.paths.add({f.dims, f.run}, listView(nullptr, f.x.s));
    job.lines = f.size(s.lineDims);
    auto kernel = std::array{shortRows<1>, shortRows<2>, shortRows<3>, shortRows<4>, shortRows<5>}[shortWidth(f) - 1];
    return [=, &c] {
      pairWeights<<<ceilDiv(job.entries, 256), 256, 0, c.stream>>>(job);
      kernel<<<ceilDiv(job.lines * ceilDiv(job.results / job.lines, 32), 4), 128, 0, c.stream>>>(job);
    };
  }

  std::vector<Step> products;
  for (i64 call = 0; call < s.calls; call++) {
    i64 rest = call, place = 0, line = 0, pitch = len * job.x.digits;
    for (int d : s.loops) place += rest % f.dims[d] * f.x.stride(d), line += rest % f.dims[d] * s.lines.s[d], rest /= f.dims[d];
    const bool whole = f.unbroken(f.x);  // Else the pieces take the place of the digits.
    const int piece = whole ? len : 128;
    auto prepare = [&]<class Kind>(Kind) {
      return ints::Contraction<Kind>::prepare(c, {job, vectors, (int)s.rows.n, call * job.results / s.calls},
                                              {(int)s.rows.n, 16 * vectors, {piece, int(pitch / piece)}, (int)s.batch.n}, (i8 *)f.x.p + place,
                                              {std::max<i64>(s.rows.xStride, piece), {{}, whole ? roundUp(job.x.n, 16) : f.apart()}, s.batch.xStride},
                                              (i8 *)job.table + line * 16 * pitch, {pitch, {{}, piece}, s.batch.lineStride * 16 * pitch});
    };
    products.push_back(vectors > 1 ? prepare(LongRows<2>{}) : prepare(LongRows<1>{}));
  }
  return [=, &c] {
    splitWeights<<<ceilDiv(job.entries, 256), 256, 0, c.stream>>>(job);
    for (const Step &product : products) product();
  };
}
