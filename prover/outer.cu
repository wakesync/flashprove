// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Outer folds: every row of the output is a weighted sum of rows of x.
//
// First a table lists each row's weight and place, with the rows of one output row side by side as a group. Groups
// are cut into segments, and a warp adds up some columns of one segment. Last, the segments of a group are joined.
#include <cuda_pipeline.h>

#include <numeric>

#include "coded.cuh"
#include "limbs.cuh"

namespace {

constexpr int BLOCKS = 4;  // of four warps, on one multiprocessor
constexpr int MOST_ROWS = 1 << 15;  // digits of rows in a segment

struct alignas(128) Group {  // a cache line each, since many threads count here
  u32 count, first, named;
};
// Some entries that are added up, and where the total goes: into out, or into partial row ~to.
struct alignas(16) Range {
  u32 first, count;
  i64 to;
};
struct Tally {
  u32 found, rows, segments, partials, joins;
};

struct Job {
  Paths paths;
  Path xRow, xColumn, outRow, outColumn;
  Weights weights;
  Numbers x;
  Fe *out, *partial;
  u32 rows, len, keys, cuts, segmentBound, tiles, band;
  bool add, contiguous;
  Fe *weight;  // the table
  i64 *place;

  // With a list on out, or with zeros to skip, the rows are sorted into groups by their key, which is the place of
  // their output row over the spacing. Then there are about "cuts" cuts in all. Otherwise each group has that many.
  Tally *tally;
  Group *groups;
  Range *segments, *joins;
  u32 *found, *rank;
  u32 spacing;
  // If not 0, so many rows in a row are the same row of x, and neighbours among them with one key count as one.
  u32 repeats;
  // Output rows that have to be set even if all their weights are 0.
  Path name;
  u32 names;

  __device__ u32 live() const { return found ? tally->found : rows; }
  __device__ u32 row(u32 i) const { return found ? found[i] : i; }
  __device__ u32 key(u32 row) const { return (u32)paths.follow(outRow, row) / spacing; }
  __device__ bool follows(u32 row) const { return repeats && row % repeats && key(row - 1) == key(row); }
  __device__ Range segment(u32 s) const {
    if (tally) return s < tally->segments ? segments[s] : Range{};
    u32 each = rows / keys, most = (each + cuts - 1) / cuts, start = s / cuts * each, skip = s % cuts * most;
    return {start + skip, min(most, each - skip), cuts > 1 ? ~(i64)s : paths.follow(outRow, start)};
  }
  __device__ Range join(u32 g) const { return tally ? joins[g] : Range{g * cuts, cuts, paths.follow(outRow, g * (rows / keys))}; }
  __device__ __forceinline__ void store(i64 row, u32 column, Fe value) const {
    Fe *to = out + row + (contiguous ? column : paths.follow(outColumn, column));
    if (add) value += *to;
    *to = value;
  }
};

// Finds the rows whose weight isn't 0, eight for each thread. Only field operands are tested, since they are public.
// With repeats it finds the rows that follow none.
__global__ void findRows(const Job job) {
  __shared__ u32 count, first, found[2048];
  if (!threadIdx.x) count = 0;
  __syncthreads();
  u32 start = blockIdx.x * 2048 + threadIdx.x, zeros = 0;
#pragma unroll 1
  for (int k = 0; k < job.weights.count; k++) {
    if (job.weights.factor[k].digits || job.repeats) continue;
    Fe w[8];
#pragma unroll
    for (int i = 0; i < 8; i++)
      w[i] = ((const Fe *)job.weights.factor[k].p)[job.paths.follow(job.weights.path[k], min(start + 256 * i, job.rows - 1))];
#pragma unroll
    for (int i = 0; i < 8; i++) zeros |= (w[i] == Fe{}) << i;
  }
#pragma unroll 1
  for (u32 row = start; row < min(start + 2048, job.rows); row += 256, zeros >>= 1) {
    if (zeros % 2 == 0 && !job.follows(row)) found[atomicAdd(&count, 1)] = row;
    if (row >= job.names) continue;
    u32 &named = job.groups[(u32)job.paths.follow(job.name, row) / job.spacing].named;
    if (!named) named = 1;
  }
  __syncthreads();
  if (!threadIdx.x) first = atomicAdd(&job.tally->found, count);
  __syncthreads();
  for (u32 i = threadIdx.x; i < count; i += 256) job.found[first + i] = found[i];
}

// Gives every row its rank in its group.
__global__ void countRows(const Job job) {
  u32 n = job.live(), lane = threadIdx.x % 32;
  for (u32 start = blockIdx.x * 256; start < n; start += gridDim.x * 256) {
    u32 i = start + threadIdx.x, key = i < n ? job.key(job.row(i)) : ~0u;
    u32 peers = __match_any_sync(~0u, key), before = __popc(peers & ((1u << lane) - 1)), first = 0;
    if (i < n && !before) first = atomicAdd(&job.groups[key].count, __popc(peers));
    first = __shfl_sync(~0u, first, __ffs(peers) - 1);
    if (i < n) job.rank[i] = first + before;
  }
}

// Gives every group its part of the table, and cuts it.
__global__ void placeGroups(const Job job) {
  u32 key = blockIdx.x * 64 + threadIdx.x;
  if (key >= job.keys) return;
  Group &g = job.groups[key];
  u32 count = g.count, most = max(256u / max(job.x.digits, 1), (job.live() + job.cuts - 1) / job.cuts), cuts = (count + most - 1) / most;
  if (!count && !g.named) return;
  u32 first = g.first = atomicAdd(&job.tally->rows, count), segment = atomicAdd(&job.tally->segments, cuts), partial = 0;
  i64 to = (i64)key * job.spacing;
  if (cuts != 1) {
    partial = atomicAdd(&job.tally->partials, cuts);
    job.joins[atomicAdd(&job.tally->joins, 1)] = {partial, cuts, to};
  }
  for (u32 i = 0; i < cuts; i++) {
    u32 some = count / cuts + (i < count % cuts);
    job.segments[segment + i] = {first, some, cuts > 1 ? ~(i64)(partial + i) : to};
    first += some;
  }
}

__global__ void listRows(const Job job) {
  for (u32 i = blockIdx.x * 256 + threadIdx.x, n = job.live(); i < n; i += gridDim.x * 256) {
    u32 row = job.row(i), at = job.tally ? job.groups[job.key(row)].first + job.rank[i] : i;
    i64 place = job.paths.follow(job.xRow, row);
    Fe weight{};
    do weight += job.weights.at(job.paths, row);
    while (job.follows(++row));
    job.place[at] = place, job.weight[at] = weight;
  }
}

#ifdef LONG
// Rows of elements.
__global__ void __launch_bounds__(128, BLOCKS) addElements(const Job job) {
  u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, unit = warp / job.band;
  u32 tile = unit / job.segmentBound * job.band + warp % job.band, left = tile * 128;
  if (tile >= job.tiles) return;
  const Range rows = job.segment(unit % job.segmentBound);
  Acc sum[4];
#pragma unroll 2
  for (u32 at = rows.first; at < rows.first + rows.count; at++) {
    const Fe weight = job.weight[at], *x = (const Fe *)job.x.p + job.place[at];
#pragma unroll
    for (int i = 0; i < 4; i++) sum[i].add(x[min(left + 32 * i + lane, job.len - 1)], weight);
  }
#pragma unroll
  for (int i = 0; i < 4; i++) {
    const u32 column = left + 32 * i + lane;
    if (column >= job.len || !rows.count) break;
    if (rows.to < 0) job.partial[~rows.to * job.len + column] = sum[i].value();
    else job.store(rows.to, column, sum[i].value());
  }
}

#endif
// A thread has C columns. A warp takes one digit of 32 rows at a time, and fetches the next eight by eight.
template <int C> __global__ void __launch_bounds__(128, BLOCKS) addRows(const Job job) {
  struct alignas(C) Bytes {
    u32 word[C / 4];
  };
  struct Stage {
    uint4 limbs[32];
    union {
      Bytes x[32][32];
      Fe totals[32 * C];
    };
  };
  __shared__ Stage stages[4];
  Stage &stage = stages[threadIdx.x / 32];

  // Segments change faster than bands of columns, so that a row which is used twice is found in the cache.
  u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, unit = warp / job.band;
  u32 tile = unit / job.segmentBound * job.band + warp % job.band, left = tile * 32 * C;
  if (tile >= job.tiles) return;
  Range rows = job.segment(unit % job.segmentBound);
  if (!rows.count) return;

  const i8 *source = (const i8 *)job.x.p + job.paths.follow(job.xColumn, min(left + lane % (2 * C) * 16, job.len - 16));
  Fe weight;
  i64 place;
  int waiting = rows.count, digit = 0;
  auto look = [&] {
    weight = {}, place = 0;
    u32 at = rows.first + rows.count - waiting + lane;
    if ((int)lane < waiting) weight = job.weight[at], place = job.place[at];
  };
  auto fetch = [&](int first) {
#pragma unroll
    for (int i = 0; i < C / 2; i++) {
      int row = first + (32 * i + lane) / (2 * C);
      i64 from = __shfl_sync(~0u, place, row);
      if (row < waiting) __pipeline_memcpy_async((uint4 *)stage.x[first] + 32 * i + lane, source + from, 16);
    }
    __pipeline_commit();
  };
  look();
#pragma unroll
  for (int first = 0; first < 32; first += 8) fetch(first);

  Limbs sum[C];
#pragma unroll 1
  for (int turn = 1; waiting > 0; turn++) {
    stage.limbs[lane] = paired(weight);
    int here = waiting;
    if (++digit < job.x.digits) weight = times256(weight), place += job.x.n;
    else digit = 0, waiting -= 32, look();
#pragma unroll 1
    for (int first = 0; first < 32; first += 8) {
      if (first < here) {
        __pipeline_wait_prior(3);
        __syncwarp();
#pragma unroll
        for (int pair = 0; pair < 4; pair++) {
          int row = first + 2 * pair;
          uint4 low = stage.limbs[row], high = stage.limbs[row + 1];
          Bytes a = stage.x[row][lane], b = stage.x[row + 1][lane];
#pragma unroll
          for (int i = 0; i < C; i++) sum[i].add(low, high, __byte_perm(a.word[i / 4], b.word[i / 4], i & 2 ? 0x7362 : 0x5140), i & 1);
        }
        __syncwarp();
      }
      fetch(first);
    }
    if (turn % 8 == 0) {
#pragma unroll
      for (int i = 0; i < C; i++) sum[i].carry();
    }
  }

  // The totals change lanes, so that neighbours write neighbours.
  auto slot = [&](u32 column) -> Fe & { return stage.totals[column ^ column / 8 % 8]; };
#pragma unroll
  for (int i = 0; i < C; i++) slot(lane * C + i) = sum[i].value();
  __syncwarp();
#pragma unroll
  for (int i = 0; i < C; i++) {
    u32 column = left + 32 * i + lane;
    if (column >= job.len) break;
    if (rows.to < 0) job.partial[~rows.to * job.len + column] = slot(32 * i + lane);
    else job.store(rows.to, column, slot(32 * i + lane));
  }
}

// A sum of up to 512 products of an element and a number under 2^23 - 1.
struct ShortSum {
  Fe low{};
  u32 top = 0;

  __device__ __forceinline__ void add(uint4 w, u32 x) {
    asm("{.reg .u32 s<4>, t<4>; .reg .u64 w; mov.b64 {s0,s1}, %0; mov.b64 {s2,s3}, %1;"
        "mul.wide.u32 w, %3, %5; mov.b64 {t0,t1}, w; mul.wide.u32 w, %3, %7; mov.b64 {t2,t3}, w;"
        "mad.lo.cc.u32 s0, %3, %4, s0; madc.hi.cc.u32 s1, %3, %4, s1; madc.lo.cc.u32 s2, %3, %6, s2; madc.hi.cc.u32 s3, %3, %6, s3;"
        "addc.u32 %2, %2, 0; add.cc.u32 s1, s1, t0; addc.cc.u32 s2, s2, t1; addc.cc.u32 s3, s3, t2; addc.u32 %2, %2, t3;"
        "mov.b64 %0, {s0,s1}; mov.b64 %1, {s2,s3};}"
        : "+l"(low.lo), "+l"(low.hi), "+r"(top) : "r"(x), "r"(w.x), "r"(w.y), "r"(w.z), "r"(w.w));
  }
};

// Like addRows, for the product of a pair of forms. A thread has the 32 columns of a slot.
template <bool EXTRA> __global__ void __launch_bounds__(128, 2) addProducts(const Job job, const Pair pair) {
  u32 warp = blockIdx.x * 4 + threadIdx.x / 32, column = warp % job.tiles * 1024 + threadIdx.x % 32 * 32;
  if (column >= job.len || warp / job.tiles >= job.segmentBound) return;
  Range rows = job.segment(warp / job.tiles);
  if (!rows.count) return;

  i64 start = job.paths.follow(job.xColumn, column);
  auto place = [&](u32 row) { return job.place[min(row, rows.first + rows.count - 1)]; };
  PairSlot slot;
  slot.load(pair, (start + place(rows.first)) >> 5);
  i64 next = place(rows.first + 1);
  ShortSum sum[32];
  for (u32 row = rows.first, left = rows.count; left;) {
#pragma unroll 1
    do {
      uint4 weight = *(const uint4 *)&job.weight[row];
      u32 u[8], d[8];
      slot.unpack(pair, u, d);
      slot.load(pair, (start + next) >> 5);
      next = place(++row + 1);
#pragma unroll
      for (int i = 0; i < 32; i++) sum[i].add(weight, PairQuad<EXTRA>(pair, u[i % 8], d[i % 8]).product(pair, i / 8));
    } while (--left % 512);
#pragma unroll
    for (ShortSum &s : sum) s = {reduceShort(wide(s.low), s.top)};
  }
#pragma unroll
  for (int i = 0; i < 32; i++) {
    if (rows.to < 0) job.partial[~rows.to * job.len + column + i] = sum[i].low;
    else job.store(rows.to, column + i, sum[i].low);
  }
}

// These go before and after the kernel that keeps a pair's grids.
__global__ void listSegments(const Job job, const KeptGrids kept) {
  for (u32 s = threadIdx.x; s < kept.segments; s += blockDim.x) kept.ranges()[s] = {job.segment(s).first, job.segment(s).count};
}

__global__ void takeCorners(const Job job, const KeptGrids kept, const Fe toBias) {
  const Range rows = job.segment(blockIdx.x);
  const u32 column = blockIdx.y * 256 + threadIdx.x;
  if (!rows.count || column >= job.len) return;
  const Fe *slot = kept.cells(blockIdx.x) + column / 32 * kept.inSlot();
  const u32 eight = column / 8 % 4, i = column % 8;
  const Fe total = kept.slopes ? slot[14 * i + eight] - slot[7 * 14 + 7] * toBias : slot[27 * eight + i / 4 * 18 + i / 2 % 2 * 6 + i % 2 * 2];
  if (rows.to < 0) job.partial[~rows.to * job.len + column] = total;
  else job.store(rows.to, column, total);
}

// Like addRows, for a coded buffer.
template <bool MARK, bool MANY> __global__ void __launch_bounds__(128, 3 + MARK) addCoded(const Job job, const Coded x) {
  __shared__ Fe totals[4][256];
  auto slot = [&](u32 column) -> Fe & { return totals[threadIdx.x / 32][column ^ column / 8 % 8]; };
  u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, left = warp % job.tiles * 256;
  if (warp / job.tiles >= job.segmentBound) return;
  Range rows = job.segment(warp / job.tiles);
  if (!rows.count) return;
  addCodedRows<MARK, MANY>(x, job.paths.follow(job.xColumn, min(left + 8 * lane, job.len - 8)), job.place + rows.first, job.weight + rows.first, rows.count,
                     [&](int i, Fe total) { slot(8 * lane + i) = total; });
  __syncwarp();
  for (u32 column = left + lane; column < min(left + 256, job.len); column += 32) {
    if (rows.to < 0) job.partial[~rows.to * job.len + column] = slot(column - left);
    else job.store(rows.to, column, slot(column - left));
  }
}

// The same for bfloat16 numbers. A thread has four columns, and reads sixteen rows ahead.
__global__ void __launch_bounds__(128, BLOCKS) addHalves(const Job job) {
  constexpr int AHEAD = 16;
  __shared__ int4 allWeights[4][32][STEPS + 1];
  __shared__ i64 allPlaces[4][32];
  __shared__ Fe allTotals[4][128];
  auto &weights = allWeights[threadIdx.x / 32];
  auto &places = allPlaces[threadIdx.x / 32];
  auto slot = [&](u32 column) -> Fe & { return allTotals[threadIdx.x / 32][column ^ column / 8 % 4]; };

  u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, unit = warp / job.band;
  u32 tile = unit / job.segmentBound * job.band + warp % job.band, left = tile * 128;
  if (tile >= job.tiles) return;
  Range rows = job.segment(unit % job.segmentBound);
  if (!rows.count) return;

  const u16 *source = (const u16 *)job.x.p + job.paths.follow(job.xColumn, min(left + 4 * lane, job.len - 4));
  auto look = [&](u32 first) { places[lane] = job.place[rows.first + min(first + lane, rows.count - 1)]; };
  uint2 x[AHEAD];
  look(0), __syncwarp();
#pragma unroll
  for (int r = 0; r < AHEAD; r++) x[r] = loadFourHalves(source + places[r]);

  SteppedSums sum[4];
#pragma unroll 1
  for (u32 first = 0; first < rows.count; first += 32) {
    __syncwarp();
    const Fe weight = first + lane < rows.count ? job.weight[rows.first + first + lane] : Fe{};
    storeSteps(weights[lane], 1, weight);
    look(first + AHEAD), __syncwarp();
#pragma unroll
    for (int r = 0; r < 32; r++) {
      if (r % 4 == 0 && first + r >= rows.count) break;
#pragma unroll
      for (int i = 0; i < 4; i++) {
        const Stepped entry(x[r % AHEAD], i);
        sum[i].add(entry.integer, weights[r][entry.step]);
      }
      x[r % AHEAD] = loadFourHalves(source + places[r]);
    }
    if (first % 256 < 224 && first + 32 < rows.count) continue;
#pragma unroll
    for (int i = 0; i < 4; i++) {
      Fe value = std::exchange(sum[i], {}).value();
      slot(4 * lane + i) = first < 256 ? value : value + slot(4 * lane + i);
    }
  }

  __syncwarp();
#pragma unroll
  for (int i = 0; i < 4; i++) {
    u32 column = left + 32 * i + lane;
    if (column >= job.len) break;
    if (rows.to < 0) job.partial[~rows.to * job.len + column] = slot(32 * i + lane);
    else job.store(rows.to, column, slot(32 * i + lane));
  }
}

#ifdef MOD_Q
// The same by windows (limbs.cuh), with a new one every 256 rows.
__global__ void __launch_bounds__(128, BLOCKS) addSifted(const Job job) {
  __shared__ struct {
    SignedWords weights[32];
    i64 places[64];
    Fe totals[128];
  } stages[4];
  auto &stage = stages[threadIdx.x / 32];
  auto slot = [&](u32 column) -> Fe & { return stage.totals[column ^ column / 8 % 4]; };

  const u32 lane = threadIdx.x % 32, warp = blockIdx.x * 4 + threadIdx.x / 32, unit = warp / job.band;
  const u32 left = (unit / job.segmentBound * job.band + warp % job.band) * 128;
  if (left >= job.len) return;
  const Range rows = job.segment(unit % job.segmentBound);
  if (!rows.count) return;

  auto eight = [&](u32 i) { return (const u16 *)job.x.p + job.paths.follow(job.xColumn, min(left + 8 * i, job.len - 8)); };
  auto row = [&](u32 first) { return rows.first + min(first + lane, rows.count - 1); };
  Fe weight = job.weight[row(0)];
  i64 place = job.place[row(32)];
  stage.places[lane] = job.place[row(0)], __syncwarp();
  for (int i = 0; i < 4; i++) slot(4 * lane + i) = {};

  Window window;
  WordSums sum[4];
  goDown<4>(rows.count, [&, source = eight(lane % 16)](u32 r) { return source + stage.places[r % 64]; }, [&](u32 first, u32 (&words)[16]) {
    if (first % 32 == 0) {
      if (first % 256 == 0) window = Window::around(words);
      stage.weights[lane] = SignedWords::of(first + lane < rows.count ? weight : Fe{}), stage.places[(first + 32) % 64 + lane] = place;
      weight = job.weight[row(first + 32)], place = job.place[row(first + 64)];
      __syncwarp();
    }
    u32 found = window.sift(words);
#pragma unroll
    for (int r = 0; r < 8; r++) {
      const SignedWords w = stage.weights[first % 32 + r];
#pragma unroll
      for (int i = 0; i < 4; i++) sum[i].add(window.whole(words[2 * r + i / 2], i), w);
    }
    for (; found; found &= found - 1) {
      const u32 i = Window::firstOf(found) % 4, r = first + Window::firstOf(found) / 4;
      slot(4 * lane + i) += timesUnusual(stage.weights[r % 32], eight(lane / 2)[stage.places[r % 64] + lane % 2 * 4 + i]);
    }
    if (first % 256 < 248 && first + 8 < rows.count) return;
#pragma unroll
    for (int i = 0; i < 4; i++) slot(4 * lane + i) = mulAdd(std::exchange(sum[i], {}).value(), twoTo(window.shift + 1), slot(4 * lane + i));
  });

  __syncwarp();
  for (u32 column = left + lane; column < min(left + 128, job.len); column += 32) {
    if (rows.to < 0) job.partial[~rows.to * job.len + column] = slot(column - left);
    else job.store(rows.to, column, slot(column - left));
  }
}

#endif
// A block joins "width" columns at a time.
__global__ void joinSegments(const Job job, u32 width) {
  __shared__ Fe totals[256];
  u32 part = threadIdx.x / width, len = job.len, tiles = (len + width - 1) / width;
  u32 units = (job.tally ? job.tally->joins : job.keys) * tiles;
  for (u32 unit = blockIdx.x; unit < units; unit += gridDim.x) {
    Range parts = job.join(unit / tiles);
    u32 column = unit % tiles * width + threadIdx.x % width;
    const Fe *from = job.partial + (i64)parts.first * len + min(column, len - 1);
    Fe total{};
    for (u32 i = part, step = 256 / width; i < parts.count; i += 4 * step) {
      Fe some[4] = {};
#pragma unroll
      for (int k = 0; k < 4; k++)
        if (i + k * step < parts.count) some[k] = from[(i64)(i + k * step) * len];
      total += (some[0] + some[1]) + (some[2] + some[3]);
    }
    totals[threadIdx.x] = total;
    __syncthreads();
    if (!part && column < len) {
      for (u32 i = threadIdx.x + width; i < 256; i += width) total += totals[i];
      job.store(parts.to, column, total);
    }
    __syncthreads();
  }
}

bool sorted(const Fold &f) { return f.sparse || f.out.l; }
i64 tileWidth(i64 len) { return len < 1024 && (len - 1) % 256 < 128 ? 128 : 256; }

// A bound on the number of groups.
i64 keyCount(const Fold &f) {
  if (!sorted(f)) return extent(f.dims, f.out) / f.size(f.run);
  i64 lastRow = 0, lastColumn = 0;
  for (size_t d = 0; d < f.dims.size(); d++) (f.inRun(d) ? lastColumn : lastRow) += (f.dims[d] - 1) * f.out.stride(d);
  return (f.out.l ? f.out.b->n - 1 - f.out.o - lastColumn : lastRow) / rowSpacing(f) + 1;
}

// Into how many segments equal groups are best cut, when each takes "warps" warps and "room" run at once.
i64 evenCuts(i64 rows, int digits, i64 warps, i64 room) {
  i64 fewest = ceilDiv(rows * digits, MOST_ROWS), best = fewest;
  auto time = [&](i64 cuts) { return ceilDiv(cuts * warps, room) * (ceilDiv(rows, cuts) * digits + 16) + (cuts > 1) * (24 + 32 * cuts * warps / room); };
  for (i64 cuts = fewest; cuts <= std::min(rows / 16, 8 * room / warps); cuts++)
    if (time(cuts) < time(best)) best = cuts;
  return ceilDiv(rows, ceilDiv(rows, best));
}

}  // namespace

i64 rowSpacing(const Fold &f) {
  i64 spacing = f.out.l ? f.out.ls : 0;
  for (int d : f.others(f.out, [](int) { return true; })) spacing = std::gcd(spacing, f.out.stride(d));
  return spacing ? spacing : ~0u;
}

double outerCost(const Fold &f) {
  i64 len = f.size(f.run), rows = volume(f.dims) / len, keys = keyCount(f);
  if (std::max({rows, len, keys}) >> 30 || (sorted(f) && (keys - 1) * rowSpacing(f) >> 31)) return INFINITY;
  double live = f.sparse ? rows / 16. : rows;
  return live * (25 + (f.x.b->bf16 ? .8 : .5 * f.x.b->digits) * roundUp(len, tileWidth(len))) + 10. * std::min(keys, rows) * len +
         (sorted(f) ? 10. * (rows + 8 * keys) + 6 * LAUNCH_COST : 3 * LAUNCH_COST);
}

Step prepareOuter(Card &c, const Fold &f) {
  // Rows come group after group. If they are sorted anyway, they come in the order that is the cheapest to read.
  const View *lead = &f.x;
  if (f.sparse) lead = &*std::ranges::max_element(f.in, {}, [&](const View &v) { return extent(f.dims, v); });
  auto kept = [&](int d) { return !sorted(f) && has(f.out, d); };
  Walk walk{f.dims, f.others(*lead, [&](int d) { return !kept(d); }) + f.others(*lead, kept)};
  auto repeated = std::ranges::find_if(walk.order, [&](int d) { return !has(f.x, d) && listHas(f.out, d); });
  const bool merges = repeated != walk.order.end() && !f.sparse && c.option("padding") == "skip";
  if (merges) std::rotate(walk.order.begin(), repeated, repeated + 1);
  i64 len = f.size(f.run), rows = f.size(walk.order), keys = keyCount(f);
  i64 width = f.pair ? 1024 : f.coded ? 256 : f.piece || f.x.b->kind == Buffer::Field ? 128 : tileWidth(len), tiles = ceilDiv(len, width);
  i64 room = c.sms * 4 * BLOCKS;  // tiles on the card

  const Buffer *host = f.pair && f.pair->plain() ? f.pair->u : f.coded && f.coded->part == Coded::PRODUCT && f.coded->codes->sloped ? f.coded->codes : nullptr;
  const bool keeps = !DRAWN_PRIME && host && sorted(f) && !c.attached<KeptGrids>(*host).rows && !f.sparse && !f.x.l && f.unbroken(f.x) &&
                     rows * len == f.x.b->n && extent(f.dims, f.x) == f.x.b->n;

  Job job{};
  job.xRow = job.paths.add(walk, f.x);
  job.outRow = job.paths.add(walk, f.out);
  job.xColumn = job.paths.add({f.dims, f.run}, listView(nullptr, f.x.s));
  job.outColumn = job.paths.add({f.dims, f.run}, listView(nullptr, f.out.s));
  job.weights = Weights::along(walk, f, job.paths);
  job.x = Numbers::of(f.x), job.x.bf16 = f.piece, job.out = (Fe *)f.out.p;
  job.rows = rows, job.len = len, job.keys = keys, job.tiles = tiles, job.band = std::gcd(tiles, 4);
  job.add = f.add, job.contiguous = f.unbroken(f.out);
  job.weight = c.scratch<Fe>(rows), job.place = c.scratch<i64>(rows);
  if (sorted(f)) {
    const i64 lines = rows * std::max(job.x.digits, 1);
    job.cuts = std::clamp(ceilDiv(4 * room, tiles), ceilDiv(lines, MOST_ROWS), ceilDiv(lines, 256));
    if (keeps) job.cuts = ceilDiv(rows, 1200);
    job.segmentBound = std::min(keys, rows) + job.cuts;
    job.groups = c.scratch<Group>(keys + 1), job.tally = (Tally *)(job.groups + keys);
    job.segments = c.scratch<Range>(job.segmentBound), job.joins = c.scratch<Range>(keys);
    job.rank = c.scratch<u32>(rows), job.spacing = rowSpacing(f);
    if (job.cuts > 1) job.partial = c.scratch<Fe>(2 * job.cuts * len);
  } else {
    job.cuts = evenCuts(rows / keys, job.x.digits, keys * tiles, room);
    job.segmentBound = keys * job.cuts;
    if (job.cuts > 1) job.partial = c.scratch<Fe>(job.segmentBound * len);
  }
  if (f.sparse) {
    Walk named{f.dims, f.others(f.out, [&](int d) { return has(f.out, d); })};
    job.name = job.paths.add(named, f.out), job.names = f.add ? 0 : f.size(named.order);
    job.found = c.scratch<u32>(rows);
  }
  if (merges) job.repeats = f.dims[walk.order[0]], job.found = c.scratch<u32>(rows);
  REQUIRE(job.segmentBound * tiles < 1ll << 31);
  i64 rowBlocks = std::min<i64>(ceilDiv(rows, 256), 16 * c.sms);
  i64 joinWidth = 256 >> std::min(5, ceilLog2(job.cuts / (sorted(f) ? keys : 1) / 8));
  auto kernel = f.piece ? addHalves : width == 128 ? addRows<4> : addRows<8>;
#ifdef LONG
  if (f.x.b->kind == Buffer::Field) kernel = addElements;
#endif
#ifdef MOD_Q
  if (f.piece.is) kernel = addSifted;
#endif

  auto coded = f.coded;
  if (coded) coded->p += 2 * (f.x.o + f.x.c * c.id);

  Step fromGrids;
  if (const KeptGrids kept{(int)rows, int(len / 32), (int)job.segmentBound, !keeps ? nullptr : f.pair ? f.pair->room : coded->room, keeps && host->sloped};
      keeps && kept.bytes() <= host->bytes - (f.pair ? 0 : roundUp(host->n, 256))) {
    c.attached<KeptGrids>(*host) = kept, job.weight = kept.weight, job.place = kept.place();
    fromGrids = [=, add = f.pair ? kept.prepare(c, *f.pair) : kept.prepare(c, *coded), toBias = inverse(Fe{128}), &c] {
      listSegments<<<1, 256, 0, c.stream>>>(job, kept);
      add();
      takeCorners<<<dim3(kept.segments, ceilDiv(len, 256)), 256, 0, c.stream>>>(job, kept, toBias);
    };
  }

  return [=, pair = f.pair, &c] {
    if (job.tally) {
      CUDA(cudaMemsetAsync(job.groups, 0, (keys + 1) * sizeof(Group), c.stream));
      if (job.found) findRows<<<ceilDiv(rows, 2048), 256, 0, c.stream>>>(job);
      countRows<<<rowBlocks, 256, 0, c.stream>>>(job);
      placeGroups<<<ceilDiv(keys, 64), 64, 0, c.stream>>>(job);
    }
    listRows<<<rowBlocks, 256, 0, c.stream>>>(job);
    if (fromGrids) fromGrids();
    else if (pair) (pair->extra ? addProducts<true> : addProducts<false>)<<<ceilDiv(job.segmentBound * tiles, 4), 128, 0, c.stream>>>(job, *pair);
    else if (coded) (coded->part == Coded::MARK ? coded->many ? addCoded<true, true> : addCoded<true, false> : coded->many ? addCoded<false, true> : addCoded<false, false>)<<<ceilDiv(job.segmentBound * tiles, 4), 128, 0, c.stream>>>(job, *coded);
    else kernel<<<ceilDiv(job.segmentBound * tiles, 4), 128, 0, c.stream>>>(job);
    if (job.tally || job.cuts > 1) joinSegments<<<std::min<i64>(keys * ceilDiv(len, joinWidth), 8 * c.sms), 256, 0, c.stream>>>(job, joinWidth);
  };
}
