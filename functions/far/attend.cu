// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call far_attend (CALLS.md). A card works its own queries, some sources at a time, and fetches the keys that they see.
// The noise of the start's test has constants of Knuth and of MurmurHash3 (THIRD_PARTY.md).
#include "weigh.cuh"

#include <chrono>
#include <numeric>

#include "layout.cuh"
#include "refusal.cuh"
#include "rungs.cuh"
#include "../exact/quick.cuh"
#include "words.cuh"

namespace far {
namespace {

using namespace exact;

constexpr int MEAN = 24, GRID = -133, SAFE = 500, MOST_KEYS = 1 << 18, SLOW_BLOCKS = 528, FINISHERS = 4, TRIED = 8;
constexpr u32 CUTS_DIFFER = 0x22, NO_SOURCE = 1 << 16;

// Of all keys of a source that are here.
struct alignas(16) Source {
  float scales[HEAD];
  u32 columns[HEAD];  // v's largest sizes
  u32 largest;        // k's
  u64 longest;        // a double: the largest square of a length

  DEVICE int lift() const { return max(int(largest >> 7), 1) - 126; }
  DEVICE int unit(int d) const { return 127 - (__float_as_int(scales[d]) >> 23); }
};

struct Chunk {
  int slot, source, here;  // The slot counts on from card to card, and is negative for a gap.
};

// Neighbouring rows of one head. The first sees "count" keys from "first" on.
struct Rows {
  int token, head, here, first, count;
};

struct Job {
  int slots, positions, heads, sources, piece;
  const u16 *q;
  Peers<const u16> allKeys, allValues;
  u16 *out;
  AnyCodes mixed;
  bool padsAll;
  RowWords words;
  u32 *tops;
  volatile u32 *fault;
  Refusal refuse;
  const Mantissas *table;
  Layout layout;

  const Chunk *chunks;
  Source *here;
  u16 *keys, *values, *scaled, *keyLines, *rowLines;
  i8 *digits;
  u64 *odd, *worse;

  const Rows *rows;
  u8 *unsafe;
  u32 *deep, *slow, *counts;
  int *cells, cellRoom;
  int g, labels, offset;  // of the first push's table, if rows must keep to it

  DEVICE void test(u32 row, int reference, const Span &s) const {
    const int zero = ZERO - (reference << CELL + 3);
    if (labels && (int(s.most) - zero >= labels || (s.laterMost && (int(s.laterLeast) - zero + offset < 0 || int(s.laterMost) - zero + offset >= labels)))) refuse(row / heads);
  }

  // In the total program, r is top + reference.
  DEVICE RowWords::Factor settleAny(u32 row, int reference, const Words<7> &total, bool writes, const Words<10> &top, u64 more) const {
    const Words<7> all = wordsOf<7>(1) << FULL + MEAN;
    u64 factor = 0;
    for (int bit = 32; bit >= 0; bit--) factor += ((all - (total * wordsOf<2>(factor + (1ull << bit))).resized<7>()).fill() ? 0ull : 1ull) << bit;
    const Words<7> under = all - (total * wordsOf<2>(factor)).resized<7>(), over = total - under - wordsOf<7>(1);
    const Words<7> margin = (total << 8) + wordsOf<7>(more) - (wordsOf<7>(1) << FULL) - wordsOf<7>(1);
    const Words<10> R = top + wordsOf<10>(reference) + (wordsOf<10>(1) << 257);
    u32 *to = words.of(row);
    if (writes) {
      to[0] = factor, to[1] = factor >> 32, to[2] = factor - (1 << MEAN), to[3] = factor - (1 << MEAN) >> 32, to[22] = to[23] = 0;
      UNROLL for (int l = 0; l < 6; l++) to[4 + l] = under.w[l], to[10 + l] = over.w[l], to[16 + l] = margin.w[l];
      UNROLL for (int l = 0; l < Total::WORDS; l++) tops[(u64)row * Total::WORDS + l] = R.w[l];
    }
    return factor >> 32 ? RowWords::Factor{1, 32} : RowWords::Factor{u32(factor), 0};
  }

  // Returns the factor.
  DEVICE RowWords::Factor settle(u32 row, int reference, const Words<7> &total, bool writes, const Words<10> &top = wordsOf<10>(0), u64 more = 0) const {
    if (words.all) return settleAny(row, reference, total, writes, top, more);
    const int length = total.length();
    const double size = ((u64)total.window(length - 32) << 32 | total.window(length - 64)) * 0x1p-64;
    const u64 guess = length > FULL - 8 ? __double2ull_rd(ldexp(1 / size, FULL + MEAN - length)) : 1ull << 32;
    u32 factor = guess >> 32 ? ~0u : guess;
    Words<7> under = (wordsOf<7>(1) << FULL + MEAN) - (total * wordsOf<2>(factor)).resized<7>();
    if (under.fill()) under = under + total, factor--;
    if (!(under - total).fill()) {
      if (factor == ~0u || guess >> 32) refuse(row / heads);
      under = under - total, factor++;
    }
    if (!writes) return {factor, 0};
    const Words<7> over = total - under - wordsOf<7>(1);
    auto *to = (Run<u32, 8> *)words.of(row);
    to[0] = {factor, factor - (1 << MEAN), under.w[0], under.w[1], under.w[2], under.w[3], under.w[4], under.w[5]};
    to[1] = {over.w[0], over.w[1], over.w[2], over.w[3], over.w[4], over.w[5], 0, 0};
    tops[row] = reference + 65536;
    return {factor, 0};
  }
  DEVICE void revive(unsigned long long *sum, u32 gap) const {
    if (gap - (DEAD << CELL) < 8 << CELL) atomicAdd(sum, u64(table->at[gap % (1 << CELL)][0] >> 20) << DEAD + 7 - (gap >> CELL));
  }
};

DEVICE int lane() { return threadIdx.x % 32; }
DEVICE u32 entryOf(uint2 four, int i) { return (i < 2 ? four.x : four.y) >> i % 2 * 16 & 65535; }
DEVICE double squareOf(uint2 four) {
  double sum = 0;
  UNROLL for (int i = 0; i < 4; i++) sum = __fma_ru(fromBits(entryOf(four, i)), fromBits(entryOf(four, i)), sum);
  UNROLL for (int mask = 16; mask; mask >>= 1) sum = __dadd_ru(sum, __shfl_xor_sync(~0u, sum, mask));
  return sum;
}

// ---- Keys

// A block has 32 keys.
__global__ void __launch_bounds__(128) fetchKeys(const Job job) {
  __shared__ u32 columns[HEAD];
  const int first = 32 * blockIdx.x;
  const Chunk chunk = job.chunks[first / job.positions];
  if (chunk.slot < 0) return;
  columns[threadIdx.x] = 0, __syncthreads();
  u32 largest = 0, most[4] = {};
  double longest = 0;
  UNROLL for (int i = threadIdx.x / 32; i < 32; i += 4) {
    const i64 from = ((i64(chunk.slot % job.slots) * job.positions + (first + i) % job.positions) * job.sources + chunk.source) * 32 + lane();
    const uint2 k = ((const uint2 *)job.allKeys.p[chunk.slot / job.slots])[from], v = ((const uint2 *)job.allValues.p[chunk.slot / job.slots])[from];
    ((uint2 *)job.keys)[(first + i) * 32ll + lane()] = k, ((uint2 *)job.values)[(first + i) * 32ll + lane()] = v;
    UNROLL for (int e = 0; e < 4; e++) largest = max(largest, entryOf(k, e) & 0x7fff), most[e] = max(most[e], entryOf(v, e) & 0x7fff);
    longest = fmax(longest, squareOf(k));
  }
  UNROLL for (int e = 0; e < 4; e++) atomicMax(columns + 4 * lane() + e, most[e]);
  Source &source = job.here[chunk.here];
  largest = __reduce_max_sync(~0u, largest), __syncthreads();
  atomicMax(source.columns + threadIdx.x, columns[threadIdx.x]);
  if (!lane()) atomicMax(&source.largest, largest), atomicMax((unsigned long long *)&source.longest, __double_as_longlong(longest));
}

__global__ void chooseScales(const Job job) {
  const u32 most = job.here[blockIdx.x].columns[threadIdx.x];
  job.here[blockIdx.x].scales[threadIdx.x] = __int_as_float(127 + min(157 - (most % 128 == 127) - max(int(most >> 7), 1), 126) << 23);
}

DEVICE void layLine(const u16 *x, bool key, int by, u16 *line) {
  for (int i = 2 * lane(); i < CutProduct::DEPTH; i += 64) *(u32 *)(line + i) = slotOf(x, i, key, by) | slotOf(x, i + 1, key, by) << 16;
}

__global__ void __launch_bounds__(256) layKeys(const Job job) {
  const u32 key = 8 * blockIdx.x + threadIdx.x / 32;
  const Chunk chunk = job.chunks[key / job.positions];
  if (chunk.slot < 0) return;
  const Source &source = job.here[chunk.here];
  layLine(job.keys + (u64)key * HEAD, true, -source.lift(), job.keyLines + (u64)key * CutProduct::DEPTH);
  const uint2 v = ((const uint2 *)job.values)[key * 32ull + lane()];
  bool odd = false, worse = false;
  Run<u16, 4> scaled;
  UNROLL for (int i = 0; i < 4; i++) {
    const float y = fromBits(entryOf(v, i)) * source.scales[4 * lane() + i], rest = (y - truncf(y)) * (1u << SECOND);
    scaled.at[i] = __float_as_uint(y) >> 16, odd |= rest != 0, worse |= rest != truncf(rest) || (y == 0 && entryOf(v, i) % 0x8000);
  }
  ((Run<u16, 4> *)job.scaled)[key * 32ull + lane()] = scaled;
  odd = __any_sync(~0u, odd | worse), worse = __any_sync(~0u, worse);
  const u32 mask = key / SIDE * 4 + key / 16 % 4;
  const unsigned long long bit = 1ull << (key / 64 % 4 * 16 + key % 16);
  if (odd && !lane()) atomicOr((unsigned long long *)job.odd + mask, bit);
  if (worse && !lane()) atomicOr((unsigned long long *)job.worse + mask, bit);
}

__global__ void __launch_bounds__(256) layDigits(const Job job) {
  const Chunk chunk = job.chunks[128 * blockIdx.x / job.positions];
  if (chunk.slot >= 0) layValues(job.values, job.here[chunk.here].scales, job.piece, job.digits);
}

// ---- Rows

__global__ void __launch_bounds__(256) layRows(const Job job, const AnyGroup group) {
  const u32 row = 8 * blockIdx.x + threadIdx.x / 32;
  const Rows x = job.rows[row / SIDE];
  const u16 *q = job.q + (i64(x.token + row % SIDE) * job.heads + x.head) * HEAD;
  const Source &source = job.here[x.here];
  layLine(q, false, source.lift() + FINE - 3 - 24, job.rowLines + (u64)row * CutProduct::DEPTH);
  if (lane() < 4 * group.parts) group.tallies[row * 4 * group.parts + lane()] = {};
  if (!lane()) group.spans[row] = {0, ~0u, 0}, group.carried[row] = 0;
  if (!row) job.counts[0] = 0, *group.taken = gridDim.x * 32 * group.parts;
  job.unsafe[row] = !(squareOf(((const uint2 *)q)[lane()]) * __longlong_as_double(source.longest) < 64. * SAFE * SAFE);
}

template <int N> DEVICE Words<N + 1> times(const Words<N> &x, u32 factor) {
  Words<N + 1> r;
  u64 carry = 0;
  UNROLL for (int i = 0; i < N; i++) r.w[i] = carry += (u64)x.w[i] * factor, carry >>= 32;
  return r.w[N] = carry - (x.fill() & factor), r;
}

template <int L, int N> DEVICE void round(const Job &job, u32 row, const Source &source, int reference, const Words<6> &total, const Words<N> (&sums)[4], int unit, u64 revived, const Span &span) {
  if (!lane()) job.test(row, reference, span);
  const auto factor = job.settle(row, reference, total.resized<7>(), !lane(), wordsOf<10>(0), revived);
  const u32 at = row * HEAD + 4 * lane();
  auto sum = [&](int i) { return Number<N + 1>{times(sums[i], factor.m), factor.e + unit - FULL - MEAN + source.unit(4 * lane() + i)}; };
  const Codes<L> mixed(job.mixed);
  Code<L> codes[4];
  UNROLL for (int i = 0; i < 4; i++) codes[i] = mixed.template encode<STORE>(at + i, sum(i));
  mixed.put(at, codes), putRun<4>(job.out + at, [&](int i) { return bf16Of(codes[i]); });
}

// A warp has a row. The *deep* ones wait in a list for a block each, and those that need the slow way in another.
template <int BYTES, int L> __global__ void __launch_bounds__(128, FINISHERS) finishRows(const Job job, const Finish<BYTES> finish) {
  __shared__ typename Finish<BYTES>::Room rooms[4];
  const u32 row = 4 * blockIdx.x + threadIdx.x / 32;
  const Rows x = job.rows[row / SIDE];
  const Source &source = job.here[x.here];
  int reference, unit;
  Words<6> total, sums[4];
  if (finish.usual(row, !job.unsafe[row], rooms[threadIdx.x / 32], reference, total, sums, unit))
    round<L>(job, (x.token + row % SIDE) * job.heads + x.head, source, reference, total, sums, unit, 0, finish.spans[row]);
  else if (!lane()) job.deep[atomicAdd(job.counts, 1)] = row;
}

template <int BYTES, int L> __global__ void __launch_bounds__(128, FINISHERS) finishDeepRows(const Job job, const Finish<BYTES> finish, u32 first) {
  __shared__ typename Finish<BYTES>::Room rooms[4];
  for (u32 i = blockIdx.x; i < job.counts[0]; i += gridDim.x) {
    const u32 row = job.deep[i];
    const Rows x = job.rows[row / SIDE];
    const Source &source = job.here[x.here];
    const Weighed w = finish(row, !job.unsafe[row], rooms);
    if (threadIdx.x >= 32) continue;
    if (w.whole) round<L>(job, (x.token + row % SIDE) * job.heads + x.head, source, w.reference, w.total, w.sums, 0, w.revived, finish.spans[row]);
    else if (!lane()) job.slow[atomicAdd(job.counts + 1, 1)] = first + row;
  }
}

__device__ __noinline__ Words<10> longScore(const Job &job, u32 row, int key) {
  i64 limbs[11] = {};
  Key(job.keys + i64(key) * HEAD).products(job.q + (u64)row * HEAD, [&](int sign, int size, int e) {
    e += FINE - CELL, limbs[max(e, 0) / 32] += e < 0 ? sign * near(size, e) : sign * (i64(size) << e % 32);
  });
  Words<10> s;
  i64 carry = 0;
  UNROLL for (int l = 0; l < 10; l++) s.w[l] = carry += limbs[l], carry >>= 32;
  return s;
}

// A block finds the cells of a row's keys without the library, and the least of them. Returns whether a product or a score was too large.
template <int THREADS> DEVICE bool scoreRow(const Job &job, const Rows &x, u32 number, int count, int *cells, int &least, Span &span) {
  __shared__ float q[HEAD];
  const int later = job.labels ? job.g - 1 - (x.first + count - 1) % job.g : 0;
  __syncthreads(), least = INT_MAX, span = {0, ~0u, 0}, q[threadIdx.x % HEAD] = fromBits(job.q[(u64)number * HEAD + threadIdx.x % HEAD]), __syncthreads();
  bool huge = false;
  int own = INT_MAX, most = INT_MIN;
  for (int key = threadIdx.x; key < count + later; key += THREADS) {
    int high = 0, low = 0;  // A product's part from 2^8 on needs no rounding.
    for (int eight = 0; eight < HEAD; eight += 8) {
      const auto k = *(const Run<u16, 8> *)(job.keys + i64(x.first + key) * HEAD + eight);
      UNROLL for (int e = 0; e < 8; e++) {
        const float product = q[eight + e] * fromBits(k.at[e]), size = fminf(fabsf(product), 0x1p28f), above = __fmaf_rz(size, 0x1p-8f, 0x1p23f);
        const float rest = __fadd_rz(__fmaf_rz(fmaf(above - 0x1p23f, -0x1p8f, size), 1 << FINE - 3, .5f), 0x1p23f);
        const int sign = __float_as_int(product) >> 31;
        high += (__float_as_int(above) & 0x7fffff ^ sign) - sign, low += (__float_as_int(rest) & 0x7fffff ^ sign) - sign, huge |= size == 0x1p28f;
      }
    }
    const i64 exact = -(high * (1ll << 8 + FINE - 3) + low) >> (FINE - CELL);
    const int cell = max(min(exact, 1l << 29), -1l << 29);
    huge |= cell != exact;
    if (key < count) own = min(own, cells[key] = cell), most = max(most, cell);
    else atomicMin(&span.laterLeast, ZERO + cell), atomicMax(&span.laterMost, ZERO + cell);
  }
  if (threadIdx.x < count) atomicMin(&least, own), atomicMax(&span.most, ZERO + most);
  return __syncthreads_or(huge);
}

// Rows that wait for the slow way often need only their cells in full.
constexpr u32 DONE = ~0u;
template <int L> __global__ void __launch_bounds__(128, FINISHERS) finishWholeRows(const Job job, const Finish<4> finish) {
  __shared__ Finish<4>::Room rooms[4];
  __shared__ int least;
  __shared__ Span span;
  int *cells = job.cells + (i64)blockIdx.x * job.cellRoom;
  for (u32 i = blockIdx.x; i < job.counts[1]; i += gridDim.x) {
    const u32 row = job.slow[i];
    const Rows x = job.rows[row / SIDE];
    const u32 number = (x.token + row % SIDE) * job.heads + x.head, count = x.count + row % SIDE;
    if (scoreRow<128>(job, x, number, count, cells, least, span)) continue;
    const Weighed w = finish(0, true, rooms, {cells, u32(x.first), count, ZERO + (least & -(1 << CELL))});
    if (w.whole && threadIdx.x < 32) round<L>(job, number, job.here[x.here], w.reference, w.total, w.sums, 0, w.revived, span), job.slow[i] = DONE;
  }
}

// A block works a row in the plainest way. With a height, all rows are slow.
constexpr int SLOW_THREADS = 512;
template <int L> __global__ void __launch_bounds__(SLOW_THREADS) slowRows(const Job job, u32 height, u32 all) {
  constexpr int LIMBS = 27;  // Limb l counts 2^(16 l).
  __shared__ union {
    Words<7> totals[SLOW_THREADS];
    unsigned long long sums[LIMBS][HEAD];
  } room;
  __shared__ int least;
  __shared__ Span span;
  __shared__ Words<10> longest;
  __shared__ unsigned long long revived;
  const int thread = threadIdx.x, d = thread % HEAD;
  int *cells = job.cells + (i64)blockIdx.x * job.cellRoom;
  for (u32 i = blockIdx.x; i < (height ? all : job.counts[1]); i += gridDim.x) {
    const u32 row = height ? i : job.slow[i], within = row % (height ? height : SIDE);
    if (row == DONE) continue;
    if (hasStopped(job.fault)) return;
    const Rows x = job.rows[row / (height ? height : SIDE)];
    const u32 number = (x.token + within) * job.heads + x.head;
    const int count = x.count + within;
    const bool huge = scoreRow<SLOW_THREADS>(job, x, number, count, cells, least, span);
    if (huge && job.labels && !thread) job.refuse(x.token + within);
    Words<10> top = wordsOf<10>(0);
    if (huge && job.words.all) {
      Words<10> most = wordsOf<10>(-1) << 300;
      for (int key = thread; key < count; key += SLOW_THREADS)
        if (const Words<10> s = longScore(job, number, x.first + key); (most - s).fill()) most = s;
      for (int i = 0; i < SLOW_THREADS; i++) {  // Each thread in turn.
        if (i == thread && (!i || (longest - most).fill())) longest = most;
        __syncthreads();
      }
      top = -(-longest >> FINE + 3), least = INT_MAX, __syncthreads();
      for (int key = thread; key < count; key += SLOW_THREADS) {
        const Words<10> gap = (top << FINE + 3) - longScore(job, number, x.first + key) >> FINE - CELL;
        atomicMin(&least, cells[key] = gap.length() > 29 ? 1 << 29 : gap.w[0]);
      }
      __syncthreads();
    }

    int reference = -(least >> (CELL + 3));
    auto weight = [&](int key) {
      const u32 gap = cells[key] + (reference << (CELL + 3));
      return gap < DEAD << CELL ? int2{int(job.table->at[gap % (1 << CELL)][0] >> 20), DEAD - 1 - int(gap >> CELL)} : int2{0, 0};
    };
    Words<7> total;
    for (bool heavy = true; heavy; reference += heavy) {
      total = wordsOf<7>(0);
      for (int key = thread; key < count; key += SLOW_THREADS) total = total + (wordsOf<7>(weight(key).x) << weight(key).y);
      __syncthreads(), room.totals[thread] = total;
      for (int half = SLOW_THREADS / 2; __syncthreads(), half; half /= 2) {
        if (thread < half) room.totals[thread] = room.totals[thread] + room.totals[thread + half];
      }
      total = room.totals[0], heavy = (total - wordsOf<7>(1)).length() > FULL;
    }

    revived = 0, __syncthreads();
    for (int key = thread; key < count && job.words.all; key += SLOW_THREADS) job.revive(&revived, cells[key] + (reference << (CELL + 3)));

    i64 limbs[LIMBS] = {};
#pragma unroll 4
    for (int key = thread / HEAD; key < count; key += SLOW_THREADS / HEAD) {
      const Number<1> v = fromBf16(job.values[i64(x.first + key) * HEAD + d]);
      const int2 w = weight(key);
      limbs[(w.y + v.e - GRID) / 16] += (i64)w.x * (i32)v.m.w[0] * (1 << (w.y + v.e - GRID) % 16);
    }
    __syncthreads();
    for (int l = thread / HEAD; l < LIMBS; l += SLOW_THREADS / HEAD) room.sums[l][d] = 0;
    __syncthreads();
    for (int l = 0; l < LIMBS; l++) atomicAdd(&room.sums[l][d], limbs[l]);
    __syncthreads();
    if (thread >= HEAD) continue;
    if (!thread) job.test(number, reference, span);
    const auto factor = job.settle(number, reference, total, !thread, top, revived);
    Long S;
#pragma unroll 1
    for (int l = 0; l < LIMBS; l++) S.add(numberOf<2>((i64)room.sums[l][d], 16 * l + factor.e + GRID - FULL - MEAN), factor.m);
    const Codes<L> mixed(job.mixed);
    const Code<L> code = mixed.template encode<STORE>(number * HEAD + d, S);
    mixed.put(number * HEAD + d, code), job.out[(u64)number * HEAD + d] = bf16Of(code);
  }
}

// Dead rows aren't tested.
__global__ void forgetDeadRows(const Job job, Span *spans) {
  if (!job.layout.alive(job.rows[blockIdx.x].token + threadIdx.x)) spans[blockIdx.x * SIDE + threadIdx.x] = {0, ~0u, 0};
}

// A dead row has the total 1, and o = 0. A warp has a token.
template <int L> __global__ void __launch_bounds__(256) deadRows(const Job job, const u32 *picks) {
  const u32 token = 8 * blockIdx.x + threadIdx.x / 32;
  auto clear = [&](u32 at) {
    const Codes<L> mixed(job.mixed);
    const Code<L> zero = mixed.template encode<STORE>(0, numberOf<1>(0, 0)), four[4] = {zero, zero, zero, zero};
    mixed.put(at, four);
  };
  for (u32 head = 0; head < job.heads; head++) {
    const u32 number = token * job.heads + head;
    if (picks[head] != NO_SOURCE && job.layout.alive(token)) continue;
    job.settle(number, 0, wordsOf<7>(1) << FULL, !lane());
    if (job.mixed.holds(HEAD * head, job.padsAll)) clear(number * HEAD + 4 * lane());
    ((u64 *)job.out)[number * 32ull + lane()] = 0;
  }
}

// A block counts the keys that a trial listed for a square of rows. A full list counts as half of its keys.
__global__ void countListed(const Tally *tallies, const Item *items, u32 *out) {
  u32 sum = 0;
  for (int i = threadIdx.x; i < 4 * SIDE; i += 32) {
    const u32 length = tallies[blockIdx.x * 4 * SIDE + i].length;
    sum += length >= OVER ? items[blockIdx.x].count * SIDE / 8 : length;
  }
  out[blockIdx.x] = __reduce_add_sync(~0u, sum);
}

// ---- A test of the card's cuts, on made-up vectors of many kinds. Even lines are queries, and odd ones keys.

__global__ void layTrial(u16 *vectors, u16 *lines) {
  const u32 line = blockIdx.x, kind = line / 2 % 8;
  for (u32 d = lane(); d < HEAD; d += 32) {
    u32 noise = (line * HEAD + d + 1) * 0x9e3779b1;
    noise = (noise ^ noise >> 15) * 0x85ebca6b;
    const u32 down = kind < 2 ? 0 : kind < 4 ? (noise >> 8) % 4 : kind < 6 ? (noise >> 8) % 30 : (d == line / 16 % HEAD ? 0 : 6 + (noise >> 8) % 12);
    const u32 top = kind < 6 ? 128 : 131, sign = kind % 2 ? noise >> 31 : line / 64 % 2;
    vectors[line * HEAD + d] = sign << 15 | top - down << 7 | (kind ? noise >> 20 & 127 : 127);
  }
  __syncwarp(), layLine(vectors + line * HEAD, line % 2, line % 2 ? -5 : FINE - 22, lines + (line % 2 * SIDE + line / 2) * CutProduct::DEPTH);
}

struct CompareCuts {
  using Product = CutProduct;
  using Column = Nothing;
  using Table = Nothing;
  using State = Nothing;
  const u16 *vectors;
  int keptAreKeys;
  volatile u32 *fault;

  DEVICE Strip strip(int) const { return {keptAreKeys, !keptAreKeys, 1, CutProduct::DEPTH}; }
  DEVICE Nothing column(int) const { return {}; }
  DEVICE void operator()(Square<CompareCuts> &s, Nothing &) const {
    UNROLL for (int i = 0; i < 128; i++) {
      const u16 *a = vectors + (s.kept(i % 2) % SIDE * 2 + keptAreKeys) * HEAD, *b = vectors + (s.passing(i / 2) % SIDE * 2 + !keptAreKeys) * HEAD;
      int score = 0;
#pragma unroll 1
      for (int d = 0; d < HEAD; d++) score += roundf(fromBits(a[d]) * fromBits(b[d]) * (1 << FINE - 3));
      if (__int_as_float(s.sums[i % 2][i / 2]) * -0x1p24f != score) *fault = CUTS_DIFFER;
    }
  }
};

void testCuts(const Card &c, u16 *vectors, u16 *lines) {
  layTrial<<<2 * SIDE, 32, 0, c.stream>>>(vectors, lines);
  for (int keys : {0, 1}) Squares<CompareCuts>::run(c, {vectors, keys, c.fault}, 1, (Line)lines, 2 * SIDE, (Line)lines, 2 * SIDE, CutProduct::DEPTH);
}

// ---- The order of work follows the words far and sources.

struct Launch {
  enum { KEYS, TRIAL, ROWS, WEIGHTS, MIX, FINISH, DEEP, SLOW } kind;
  int first, count;  // of chunks, rows or items
  int more;          // sources, or the first item
  int bytes = 5;
};

struct Work {
  std::vector<Rows> rows;
  std::vector<Item> items;
  std::vector<Launch> launches;
};

// The rows of some sources. A trial finds each head's bytes of a weight.
struct Batch {
  Launch keys;
  std::vector<Rows> rows;
  std::vector<int> bytes;
  Work trial, work;
};

struct Plan {
  bool far;
  int piece, parts;
  std::vector<u32> picks, layout;
  std::vector<Chunk> chunks;
  std::vector<Batch> batches;
};

struct Sizes {
  int cards, card, slots, positions, length, heads, sources, together, height;  // the rows of a group come in so many squares of this height
  int own;                                                                 // this card's first slot, among all
  std::vector<i64> chunks, requests, parts;                                        // by slot

  int ofSource;  // the most chunks that one source's rows see

  int mostChunks() const { return std::clamp(MOST_KEYS / positions, ofSource, sources * ofSource); }
  int mostPiece() const { return positions * (length >= 4 * positions ? 2 : 1); }
};

Plan planOf(Sizes z, bool far, const std::vector<u32> &picks, const std::vector<u32> &layout) {
  const int step = layout.size() / z.chunks.size();
  for (i64 chunk : z.chunks) {
    const i64 first = step ? layout[chunk * step] / step : chunk - chunk % (z.length / z.positions);
    z.requests.push_back(first), z.parts.push_back(chunk - first);
  }
  Plan p{far, far ? z.mostPiece() : z.positions, far && z.length >= 4 * z.positions ? 2 : 1, picks, layout};
  const int own = z.own, perPiece = p.piece / z.positions, side = p.piece / SIDE, together = z.together / p.parts;

  // The chunks that a source's rows see, and where each own slot's begin.
  std::vector<int> needed, starts, seen;
  for (int s = own; s < own + z.slots; s++) {
    int shared = -1, last = z.parts[s];
    for (int t = own; t < own + z.slots && far; t++) {
      if (z.requests[t] == z.requests[s]) last = std::max<int>(last, z.parts[t]), shared = shared < 0 && t < s ? t : shared;
    }
    starts.push_back(shared < 0 ? needed.size() : starts[shared - own]), seen.push_back(far * z.parts[s] * z.positions);
    for (int part = far ? 0 : last; part <= last && shared < 0; part++) {
      for (int t = 0; t < (int)z.parts.size(); t++) {
        if (z.requests[t] == z.requests[s] && z.parts[t] == part) needed.push_back(t);
      }
    }
    needed.resize(roundUp(needed.size(), perPiece), -1);
  }

  std::vector<u32> sources = picks;
  std::erase(sources, NO_SOURCE), std::ranges::sort(sources), sources.erase(std::unique(sources.begin(), sources.end()), sources.end());
  const int atOnce = z.mostChunks() / needed.size();
  for (size_t from = 0; from < sources.size(); from += atOnce) {
    const int count = std::min<int>(atOnce, sources.size() - from);
    auto &[keys, all, bytes, trial, work] = p.batches.emplace_back(Launch{Launch::KEYS, (int)p.chunks.size(), count * (int)needed.size(), count});
    for (int here = 0; here < count; here++) {
      for (int slot : needed) p.chunks.push_back({slot, (int)sources[from + here], here});
      for (int head = 0; head < z.heads; head++) {
        for (int token = 0; head < (int)picks.size() && picks[head] == sources[from + here] && token < z.slots * z.positions; token += z.height) {
          const int slot = token / z.positions;
          if (step && layout[z.chunks[own + slot] * step + token % z.positions * step / z.positions] % step) continue;
          all.push_back({token, head, here, (here * (int)needed.size() + starts[slot]) * z.positions, seen[slot] + token % z.positions + 1});
        }
      }
    }
    if (all.empty() || z.height < SIDE) continue;
    trial.launches.push_back({Launch::TRIAL, 0, together, 0});
    for (int i = 0; i < together; i++) {
      const Rows &x = trial.rows.emplace_back(all[(i * all.size() + i * 997 % all.size()) / together]);
      trial.items.push_back({i, i, x.first / SIDE, x.count / SIDE + 1, x.first / SIDE + x.count / SIDE});
    }
    for (int i = 0; i < together; i++) {  // and some keys of each
      Item x = trial.items[i];
      const int some = std::min(side, TRIED), skipped = i % ceilDiv(x.count, some) * some;
      x.first += skipped, x.count = std::min(some, x.count - skipped), trial.items.push_back(x);
    }
  }
  return p;
}

Work workOf(const Sizes &z, const Plan &plan, std::vector<Rows> all, const std::vector<int> &bytes) {
  Work p;
  const int side = plan.piece / SIDE, together = z.together / plan.parts;
  // A group takes the most bytes among its rows. Where two numbers meet, rows see about as many keys.
  std::vector<int> kinds;
  for (const Rows &x : all) kinds.push_back(bytes[x.head]);
  std::ranges::sort(kinds), kinds.erase(std::unique(kinds.begin(), kinds.end()), kinds.end());
  std::ranges::stable_sort(all, std::greater(), [&](const Rows &x) {
    return std::pair(bytes[x.head], (kinds.end() - std::ranges::find(kinds, bytes[x.head])) % 2 ? x.count : -x.count);
  });
  p.rows = all;
  for (int at = 0; at < (int)all.size(); at += together) {
    const int slots = std::min<int>(together, all.size() - at);
    if (z.height < SIDE) {
      p.launches.push_back({Launch::SLOW, at, slots});
      continue;
    }
    const Rows *rows = &all[at];
    auto add = [&](auto kind, const std::vector<Item> &items) {
      p.launches.push_back({kind, at, (int)items.size(), (int)p.items.size(), bytes[rows->head]}), p.items.insert(p.items.end(), items.begin(), items.end());
    };
    std::vector<Item> entire, whole, cut;
    for (int i = 0; i < slots; i++) entire.push_back({i, i, rows[i].first / SIDE, rows[i].count / SIDE + 1, (rows[i].first + rows[i].count) / SIDE});
    add(Launch::ROWS, entire);
    for (int done = 0, most = std::ranges::max(entire, {}, &Item::count).count; done < most; done += side) {
      whole.clear(), cut.clear();
      for (const Item &x : entire) {
        const int n = std::min(side, x.count - done), each = ceilDiv(n, plan.parts);
        if (n <= 0) continue;
        whole.push_back({x.rows, x.slot, x.first + done, n, x.diagonal, 0, !done});
        for (int part = 0; part * each < n; part++) cut.push_back({x.rows, x.slot, x.first + done + part * each, std::min(each, n - part * each), x.diagonal, part});
      }
      add(Launch::WEIGHTS, cut), add(Launch::MIX, whole);
    }
    add(Launch::FINISH, {}), add(Launch::DEEP, {});
  }
  if (z.height == SIDE) p.launches.push_back({Launch::SLOW, 0, (int)all.size()});  // those that wait
  return p;
}

template <int L> Step attend(Card &c, const Json &b) {
  const int mostBytes = c.config()["length"].num() > 4 * c.config()["positions"].num() ? 8 : 6;
  const Json &config = c.config();
  Job job{};
  job.slots = config["slots"].num(), job.positions = config["positions"].num(), job.heads = config["heads"].num(), job.sources = config["sources"].num();
  job.q = c.at<u16>(b["q"]), job.allKeys = c.peers<const u16>(c.at<u16>(b["k"])), job.allValues = c.peers<const u16>(c.at<u16>(b["v"]));
  job.out = c.at<u16>(b["out"]), job.mixed = {c, b, "", RowWords::site(c)}, job.words = {c, b}, job.tops = c.at<u32>(b["tops"]);
  job.fault = c.fault, job.refuse = {c};
  job.layout = {c, b};
  if (config.has("pushes") && !config["total"].flag())
    job.g = config["g"].num(), job.labels = config["pushes"][0]["labels"].num(), job.offset = config["offset"].num();
  const int unit = job.layout.list || job.labels ? config["g"].num() : job.positions;
  const bool halves = 2 * unit == SIDE && job.positions % SIDE == 0;  // A square's second band may be dead.
  const bool squares = (unit % SIDE == 0 || halves) && (!job.labels || job.labels >= DEAD + Group<4>::LIVE << CELL) && c.option("pairs") != "plain";
  Sizes z{c.cards, c.id, (int)config["slots"].num(), job.positions, (int)config["length"].num(), job.heads, job.sources, std::max(c.sms / 2, 2), squares ? SIDE : std::gcd(unit, 32)};
  z.own = c.id * job.slots;
  z.chunks = config["chunks"].nums(), z.ofSource = z.slots * (z.length / z.positions + 1);
  if (!job.layout.list) z.ofSource = std::max<int>(planOf(z, true, {0}, {}).chunks.size(), z.slots);
  REQUIRE(z.positions % 32 == 0 && job.mixed.n == i64(z.slots) * z.positions * z.heads * HEAD);

  const std::vector<i64> curve = config["curve"].nums();
  auto table = std::make_unique<Mantissas>();
  for (int i = 0; i < 32 << CELL; i++) table->at[i / 32][i % 32] = curve.at(i / 32) << 20;
  job.table = c.constant(table.get(), 1);

  const i64 keys = (i64)z.mostChunks() * z.positions, rows = z.together * SIDE, tokens = z.slots * z.positions;
  const i64 pages = squares * rows * (4 + std::clamp(z.length / 8 / int(PAGE), FEW / 256, z.length > 1 << 18 ? 64 : 32)), longest = z.length / 4 / (PAGE - 16) + 2, bytes = std::max<i64>(squares * rows * mostBytes * z.positions, 4ll * z.length);
  const i64 mostRows = tokens / z.height * z.heads + z.together, mostItems = mostRows * (3 * z.length / z.positions + 2), mostChunks = z.mostChunks() * job.sources;
  job.here = c.scratch<Source>(job.sources), job.keys = c.scratch<u16>(keys * HEAD), job.values = c.scratch<u16>(keys * HEAD), job.scaled = c.scratch<u16>(squares * keys * HEAD);
  job.keyLines = c.scratch<u16>(squares * keys * CutProduct::DEPTH), job.digits = c.scratch<i8>(squares * keys * 4 * HEAD);
  job.odd = c.scratch<u64>(keys / 32 + 8), job.worse = job.odd + keys / 64 + 4;
  job.rowLines = c.scratch<u16>(rows * CutProduct::DEPTH), job.unsafe = c.scratch<u8>(rows), job.deep = c.scratch<u32>(rows), job.slow = c.scratch<u32>(tokens * z.heads), job.counts = c.scratch<u32>(2);
  const AnyGroup room{nullptr, 0, 0, c.scratch<u32>(rows), c.scratch<u8>(bytes), c.scratch<uint2>(pages * PAGE), c.scratch<u32>(1), u32(pages), c.scratch<u32>(4 * rows * longest), u32(longest),
                          c.scratch<Tally>(4 * rows), c.scratch<i64>(rows * mostBytes / 2 * HEAD), c.scratch<i32>(rows * mostBytes / 2 * HEAD), c.scratch<u8>(rows), c.scratch<Span>(rows), job.unsafe, job.odd};
  job.cells = (int *)room.bytes, job.cellRoom = z.length;
  const int slowBlocks = std::min<i64>(SLOW_BLOCKS, bytes / 4 / z.length);
  Chunk *chunks = c.scratch<Chunk>(mostChunks);
  Rows *allRows = c.scratch<Rows>(mostRows);
  Item *items = c.scratch<Item>(squares * mostItems);

  u32 *tried = c.scratch<u32>(5 * z.together);
  const int given = std::min(std::stoi(c.option("weight-bytes", "0")), mostBytes);
  const bool surveys = c.option("boxes") == "1" && squares;
  const Step survey = job.mixed.survey(c, "o");
  auto down = [&c]<class T>(const T *from, size_t n) {
    std::vector<T> to(n);
    CUDA(cudaMemcpyAsync(to.data(), from, n * sizeof(T), cudaMemcpyDefault, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
    return to;
  };
  return [=, &c, plan = std::make_shared<Plan>(), far = c.at<u16>(b["far"]), hot = c.at<u16>(b["sources"]), picks = c.at<u32>(b["picks"])]() mutable {
    const auto layout = job.layout.onHost(c);
    if (plan->picks.empty() || layout != plan->layout) {
      std::vector<u16> words(1 + job.heads * job.sources);
      CUDA(cudaMemcpyAsync(&words[0], far, 2, cudaMemcpyDefault, c.stream));
      CUDA(cudaMemcpyAsync(&words[1], hot, 2 * words.size() - 2, cudaMemcpyDefault, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
      std::vector<u32> chosen(job.heads, NO_SOURCE);
      for (int i = 0; i < job.heads * job.sources; i++) chosen[i / job.sources] = words[1 + i] & 0x7fff ? i % job.sources : chosen[i / job.sources];
      *plan = planOf(z, words[0] & 0x7fff, chosen, layout);
      struct Tested {
        bool done = false;
      };
      if (squares && !std::exchange(c.state<Tested>().done, true)) testCuts(c, (u16 *)room.bytes, job.rowLines);
    }
    Plan &p = *plan;
    AnyGroup any = room;
    any.piece = job.piece = p.piece, any.parts = p.parts, any.carries = p.far ? room.carries : nullptr;
    if (p.far) c.barrier();
    i64 finishing = 0, found[5] = {};  // With --boxes 1: listed keys, deep rows, slow rows, odd keys and full lists
    auto launch = [&]<int BYTES>(const Launch &x) {
      const i64 lines = x.count * SIDE;
      Group<BYTES> group{any};
      group.items = items + x.more;
      if (x.kind != Launch::KEYS) job.rows = allRows + x.first;
      switch (x.kind) {
        case Launch::KEYS:
          job.chunks = chunks + x.first;
          CUDA(cudaMemsetAsync(job.here, 0, sizeof(Source) * x.more, c.stream)), CUDA(cudaMemsetAsync(job.odd, 0, keys / 4 + 64, c.stream));
          CUDA(cudaMemsetAsync(job.counts, 0, 8, c.stream));
          fetchKeys<<<x.count * z.positions / 32, 128, 0, c.stream>>>(job);
          if (!squares) break;
          chooseScales<<<x.more, HEAD, 0, c.stream>>>(job), layKeys<<<x.count * z.positions / 8, 256, 0, c.stream>>>(job);
          layDigits<<<dim3(x.count * z.positions / 128, 2), 256, 0, c.stream>>>(job);
          if (!surveys) break;
          for (u64 mask : down(job.odd, x.count * z.positions / 64)) found[3] += std::popcount(mask);
          break;
        case Launch::TRIAL:
          group.parts = 1;
          layRows<<<lines / 8, 256, 0, c.stream>>>(job, group);
          Squares<Windows>::run(c, {group, group.WINDOW}, x.count, (Line)job.rowLines, lines, (Line)job.keyLines, keys, CutProduct::DEPTH);
          group.items += x.count;
          Squares<Weights<BYTES>>::run(c, {group, job.table}, x.count, (Line)job.rowLines, rows, (Line)job.keyLines, keys, CutProduct::DEPTH);
          countListed<<<x.count, 32, 0, c.stream>>>(group.tallies, group.items, tried + (BYTES - 4) * z.together);
          break;
        case Launch::ROWS:
          layRows<<<lines / 8, 256, 0, c.stream>>>(job, group);
          Squares<Windows>::run(c, {group, group.WINDOW}, x.count, (Line)job.rowLines, lines, (Line)job.keyLines, keys, CutProduct::DEPTH);
          if (job.labels && halves) Squares<LaterKeys<true>>::run(c, {group, 1}, x.count, (Line)job.rowLines, lines, (Line)job.keyLines, keys, CutProduct::DEPTH);
          else if (job.labels) Squares<LaterKeys<false>>::run(c, {group, job.g / SIDE}, x.count, (Line)job.rowLines, lines, (Line)job.keyLines, keys, CutProduct::DEPTH);
          finishing = lines;
          break;
        case Launch::WEIGHTS:
          Squares<Weights<BYTES>>::run(c, {group, job.table}, x.count, (Line)job.rowLines, rows, (Line)job.keyLines, keys, CutProduct::DEPTH);
          break;
        case Launch::MIX:
          Squares<Mix<BYTES>>::run(c, {group}, x.count * 2 * BYTES, group.bytes, rows / p.parts * BYTES, job.digits, keys / p.piece * 4 * HEAD, p.piece);
          break;
        case Launch::FINISH:
          if (halves && job.layout.list) forgetDeadRows<<<finishing / SIDE, SIDE, 0, c.stream>>>(job, group.spans);
          finishRows<BYTES, L><<<finishing / 4, 128, 0, c.stream>>>(job, Finish<BYTES>{group, job.table, job.scaled, job.worse});
          break;
        case Launch::DEEP:
          finishDeepRows<BYTES, L><<<FINISHERS * c.sms, 128, 0, c.stream>>>(job, Finish<BYTES>{group, job.table, job.scaled, job.worse}, x.first * SIDE);
          if (surveys) {
            for (Tally t : down(group.tallies, 4 * finishing * p.parts)) found[0] += t.length % OVER, found[4] += t.length / OVER;
            found[1] += down(job.counts, 2)[0];
          }
          break;
        case Launch::SLOW:
          if (squares) finishWholeRows<L><<<std::min(slowBlocks, FINISHERS * c.sms), 128, 0, c.stream>>>(job, Finish<4>{{any}, job.table, job.scaled, job.worse});
          slowRows<L><<<slowBlocks, SLOW_THREADS, 0, c.stream>>>(job, squares ? 0 : z.height, x.count * z.height);
          if (surveys) found[2] += down(job.counts, 2)[1];
      }
    };
    float took[8] = {};
    auto run = [&](const Work &work) {
      c.upload(allRows, work.rows), c.upload(items, work.items);
      for (const Launch &x : work.launches) {
        const auto start = std::chrono::steady_clock::now();
        [&]<int... BYTES>(std::integer_sequence<int, BYTES...>) {
          (((x.kind == Launch::TRIAL ? BYTES <= mostBytes : BYTES == x.bytes) ? launch.template operator()<BYTES>(x) : void()), ...);
        }(std::integer_sequence<int, 4, 5, 6, 7, 8>());
        if (surveys) CUDA(cudaStreamSynchronize(c.stream)), took[x.kind] += std::chrono::duration<float, std::milli>(std::chrono::steady_clock::now() - start).count();
      }
    };
    // A listed key counts as 150 bytes.
    auto bestOf = [&](const Work &trial) {
      std::vector<std::array<double, 9>> costs(z.heads);
      const auto counts = down(tried, 5 * z.together);
      for (int n = 4; n <= mostBytes; n++) {
        for (size_t i = 0; i < trial.rows.size(); i++) costs[trial.rows[i].head][n] += n + 150. * counts[(n - 4) * z.together + i] / (trial.items[trial.rows.size() + i].count * SIDE * SIDE);
      }
      std::vector<int> bytes;
      for (const auto &cost : costs) bytes.push_back(cost[4] ? std::min_element(&cost[4], &cost[mostBytes] + 1) - &cost[0] : 5);
      return bytes;
    };
    job.padsAll = AnyCodes::padsAll(c), job.mixed.clear(c), c.upload(picks, p.picks), c.upload(chunks, p.chunks);
    if (!halves) deadRows<L><<<tokens / 8, 256, 0, c.stream>>>(job, picks);
    double pairs = 0;
    for (Batch &batch : p.batches) {
      run({{}, {}, {batch.keys}});
      std::vector<int> bytes(z.heads, given ? given : 5);
      if (!given && batch.trial.rows.size()) run(batch.trial), bytes = bestOf(batch.trial);
      if (bytes != batch.bytes) batch.work = workOf(z, p, batch.rows, batch.bytes = bytes);
      run(batch.work);
      if (surveys) printf("far_attend: bytes by head "), std::ranges::for_each(bytes, [](int n) { putchar('0' + n); }), puts("");
      for (const Rows &x : batch.rows) pairs += z.height * (x.count + z.height / 2.);
    }
    if (halves) deadRows<L><<<tokens / 8, 256, 0, c.stream>>>(job, picks);
    if (p.far) c.barrier();
    if (surveys) printf("far_attend: ms for rows %.1f, weights %.1f, mix %.1f, usual %.1f, deep %.1f, slow %.1f\n", took[2], took[3], took[4], took[5], took[6], took[7]);
    if (surveys) printf("far_attend: %.3g of pairs listed, %ld deep and %ld slow rows, %.3g of keys odd, %ld lists full\n", found[0] / pairs, found[1], found[2], found[3] / double(p.chunks.size() * z.positions), found[4]), survey();
  };
}

}  // namespace

CALL(far_attend) {
  const Site site = Site::named(c, RowWords::site(c));
  REQUIRE((site.words == 3 || site.words == 4));
  return (site.words == 3 ? attend<3> : attend<4>)(c, j["bufs"]);
}

}  // namespace far
