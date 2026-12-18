// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Attention (CALLS.md). The library takes both products in doubles, for a band of 128 positions at a time.
//
// A sum of doubles is exact in any order if its terms are multiples of 2^e whose sizes add up to at most 2^(e + 53).
// A score for which the lengths of q and k don't show this is *in doubt*, and worked out again. A query's *window* is
// 53 bits around its usual P v. A key that leaves it is *listed*, and added apart: in two doubles, or for a *deep*
// query in long numbers. A query for which all this isn't enough is *slow*, and done in long numbers from the start.
#include <cuda_pipeline.h>

#include "../tiles.h"
#include "attend.cuh"
#include "gemm.h"

namespace exact {
namespace {

constexpr int BAND = 128, LISTED_BITS = 92, OVER_MEAN = 8, SHORT = 32, SLOW_BLOCKS = 1024;
constexpr int LONGEST_RUN = 1024, MOST_WARPS = LONGEST / LONGEST_RUN;

using Least = decltype(QueryWords::reference);
DEVICE auto noLeast() { return Least{{1}} << QueryWords::TOP; }
DEVICE auto referenceOf(const Least &least) { return Number<sizeof least / 4>{-least, QueryWords::UNIT}; }
DEVICE auto leastOf(const auto &negatedScore) {
  Least least;
  UNROLL for (int i = 0; i < sizeof least / 4; i++) least.w[i] = negatedScore.window(QueryWords::UNIT + 32 * i);
  return least;
}

struct Query {
  int slot, position, head;
};

struct alignas(16) Doubt {
  Query x;
  int key;
};

// A query's sums of P v lie under 2^top.
constexpr u32 USUAL = 0, DEEP = 1, SLOW = 2;
struct alignas(16) Listing {
  int count, top;
  u32 first, way;
};

struct Counts {
  unsigned long long listed;
  u32 doubts, unusual;
};

struct Job {
  int slots, positions, heads, sources;
  int padded;        // positions, in whole bands
  int live, copies;  // later heads are the frame's padding; so many form a *stack* with one k and v, and neighbours lie in different ones
  Tiles tiles;
  Seen seen;
  const u16 *q, *k, *v;
  u16 *out;
  Codes<2> scores;
  AnyCodes mixed;
  bool padsAll, idle;  // whether the padding's heads see no key
  void *allWords;

  double *keys, *values, *vectors;  // a query's vector is q, and then P v
  u32 *sourceOf, *stackOf, *placeOf, *ranges, *listed, listedRoom, doubtRoom;
  Counts *counts;
  Doubt *doubts;
  Query *unusual;
  Listing *listings;

  // One band. A query's line of the matrix holds its negated scores, and then P.
  int start, height, firstKey, width, run;
  double *matrix;

  DEVICE u32 number(Query x) const { return (x.slot * positions + x.position) * heads + x.head; }
  DEVICE QueryWords &words(Query x) const { return ((QueryWords *)allWords)[number(x)]; }
  DEVICE i64 at(Query x) const { return (i64)number(x) * HEAD; }
  DEVICE i64 at(Query x, int key) const { return i64((x.slot * positions + key) * sources + __ldg(sourceOf + x.head)) * HEAD; }
  DEVICE i64 stack(Query x) const { return (__ldg(stackOf + x.head) * slots + x.slot) * padded; }
  DEVICE i64 line(Query x, int from, int count) const { return (__ldg(stackOf + x.head) * slots * count + x.slot * count + x.position - from) * copies + __ldg(placeOf + x.head); }
  DEVICE double *vector(Query x) const { return vectors + line(x, 0, positions) * HEAD; }
  DEVICE u32 score(Query x, int key) const {
    const int span = x.position >> 5;
    return (((tiles.before(x.slot, span) + (key >> 5) - tiles.firstKey(span)) * 32 + (x.position & 31)) * heads + x.head) * 32u + (key & 31);
  }
  // Negative if the key is masked.
  DEVICE int back(Query x, int key) const { return key <= x.position && seen(x.slot * tiles.spans, x.position >> 5, key >> 5) ? x.position - key : -1; }
};

// A warp's query. The longest come first.
DEVICE Query queryBefore(int end) { return {int(blockIdx.y), end - 1 - int(blockIdx.z), int((blockIdx.x * blockDim.x + threadIdx.x) / 32)}; }

DEVICE int lane() { return threadIdx.x % 32; }
DEVICE int lengthOf(double x) { return (__double2hiint(x) >> 20 & 2047) - 1022; }

struct Four {
  uint2 bits;

  static DEVICE Four at(const u16 *head, int i = lane()) { return {__ldg((const uint2 *)head + i)}; }
  DEVICE u32 single(int i) const { return __byte_perm(i < 2 ? bits.x : bits.y, 0, i % 2 ? 0x3244 : 0x1044); }
  DEVICE double operator[](int i) const { return __uint_as_float(single(i)); }
};

// A thread has four neighbours out of 128, keys or coordinates. As doubles they lie in two pairs, 64 apart.
DEVICE int paired(int i) { return (i & -127) + (i >> 1 & 62) + 32 * (i & 2); }
DEVICE void load(const double *from, double (&x)[4]) {
  const double2 a = ((const double2 *)from)[lane()], b = ((const double2 *)from)[32 + lane()];
  x[0] = a.x, x[1] = a.y, x[2] = b.x, x[3] = b.y;
}
DEVICE void store(double *to, const auto &x) { ((double2 *)to)[lane()] = {x[0], x[1]}, ((double2 *)to)[32 + lane()] = {x[2], x[3]}; }

DEVICE double upperSum(double x) {
  UNROLL for (int mask = 16; mask; mask >>= 1) x = __dadd_ru(x, __shfl_xor_sync(~0u, x, mask));
  return x;
}

// A head's entries are multiples of 2 to this power.
DEVICE int gridOf(Four x) {
  int grid = 128;
  UNROLL for (int i = 0; i < 4; i++) {
    const Number<1> entry = fromBf16(x.single(i) >> 16 & 0x7fff);
    grid = min(grid, entry.m.w[0] ? entry.e + __ffs(entry.m.w[0]) - 1 : 128);
  }
  return __reduce_min_sync(~0u, grid);
}

// The bits of its squared length, on that grid.
DEVICE int spreadOf(Four x) {
  double squares = 0;
  UNROLL for (int i = 0; i < 4; i++) squares = __fma_ru(x[i], x[i], squares);
  return min(max(lengthOf(upperSum(squares)) - 2 * gridOf(x), 0), 127);
}

__global__ void begin(const Job job, const u16 *hot) {
  int source = 0;
  for (int i = 0; i < job.sources; i++) source = hot[threadIdx.x * job.sources + i] & 0x7fff ? i : source;
  const int stacks = max(job.live / job.copies, 1);
  job.sourceOf[threadIdx.x] = source, job.stackOf[threadIdx.x] = threadIdx.x % stacks, job.placeOf[threadIdx.x] = threadIdx.x / stacks;
  *job.counts = {SHORT * job.number({job.slots, 0, 0})};
}

// A key's *range* has k's spread, and from bit 7 v's grid plus 256. As the top of a double it bounds v's entries.
__global__ void __launch_bounds__(256) widenKeys(const Job job) {
  const Query x = {int(blockIdx.z), int(8 * blockIdx.x + threadIdx.x / 32), int(blockIdx.y)};
  Four k = {{0, 0}}, v = k;
  if (x.position < job.positions) k = Four::at(job.k + job.at(x, x.position)), v = Four::at(job.v + job.at(x, x.position));
  const i64 to = (job.stack(x) + paired(x.position)) * HEAD;
  double scaled[4];
  int largest = 0;
  UNROLL for (int i = 0; i < 4; i++) scaled[i] = k[i] * -two(SCORE_UNIT), largest = max(largest, __double2hiint(fabs(v[i])));
  store(job.keys + to, scaled), store(job.values + to, v);
  job.ranges[job.stack(x) + x.position] = (__reduce_max_sync(~0u, largest) | 0xffff) + 1 + 128 * (gridOf(v) + 256) + spreadOf(k);
}

__global__ void __launch_bounds__(256) widenQueries(const Job job) {
  for (Query x = queryBefore(job.positions); x.head < job.live; x.head += 8) store(job.vector(x), Four::at(job.q + job.at(x)));
}

// A distance that is a double always fits two words.
DEVICE Code<2> codeOf(const Site &site, double distance, int halves) {
  const int level = site.levelOf(lengthOf(__dadd_ru(distance, distance < 0 ? 0x1p-1000 : 0)));
  return {wordsOf<2>(__double2ll_rz(distance * two(54 + site.first + 4 * level))), level, {halves >> 9, halves & 511}};
}

// A list's entry has its key's number in the low bits. A P fits the top word of a double.
DEVICE Cell cellOf(u32 entry) { return {int(entry / LONGEST >> 9), int(entry / LONGEST & 511)}; }
DEVICE u32 weightOf(Cell cell) {
  const Number<2> P = valueOf(EXP, cell);
  return __double2hiint(P.m.w[0] * two(P.e));
}

DEVICE Cell putScore(const Codes<2> &scores, u32 at, Long &S, bool masked) {
  const Code<2> code = scores.encode<EXP>(at, S, masked);
  return scores.put(at, code), code.cell;
}

// The warps of one query: a single one, or a whole block. Each has a run of the band's keys.
template <bool BLOCK> struct Team {
  static DEVICE int member() { return BLOCK ? threadIdx.y : 0; }
  static DEVICE bool leads() { return !member() && !lane(); }
  static DEVICE int start(const Job &job) { return member() * job.run; }
  static DEVICE int width(const Job &job) { return min(job.run, job.width - start(job)); }

  // Joins what each warp has. A kernel may pass each call only once.
  template <class T> static DEVICE T joined(T x, auto join, int count = blockDim.y) {
    __shared__ T all[MOST_WARPS];
    if (!BLOCK) return x;
    all[member()] = x, __syncthreads(), x = all[0];
#pragma unroll 1
    for (int i = 1; i < count; i++) x = join(x, all[i]);
    return x;
  }
};

// In the padding every score is 0.
template <class Team> DEVICE void evenSoftmax(const Job &job, Query x) {
  Total total = {};
  for (int key = job.firstKey + BAND * Team::member() + 4 * lane(); key <= (x.position | 31); key += BAND * blockDim.y) {
    const int seen = IF_HYBRID(job.idle ? 0 :) min(job.back(x, key) + 1, 4);
    Code<2> codes[4];
    UNROLL for (int i = 0; i < 4; i++) codes[i] = {wordsOf<2>(0), job.scores.site.last, {i < seen ? 0 : EXP_MASKED, 0}};
    if (job.scores.holds(32 * x.head, job.padsAll)) job.scores.put(job.score(x, key), codes);
    total.highest += seen;
  }
  total.addLanes<0, 0>(), total.highest = Team::joined(total.highest, [](u32 a, u32 b) { return a + b; });
  total.limbs[0] = u64(total.highest * Numbers(EXP, {0, 0}).size) << 31;
  if (Team::leads()) job.words(x) = IF_HYBRID(job.idle ? QueryWords{} :) total.words(leastOf(wordsOf<1>(0)));
}

// A warp's part of its query's line waits in shared memory.
template <class Team> __global__ void __launch_bounds__(32 * MOST_WARPS, 3) softmax(const Job job) {
  extern __shared__ double2 lines[];
  __shared__ u32 counts[MOST_WARPS];
  const Query x = queryBefore(job.start + job.height);
  if (x.head >= job.live) return evenSoftmax<Team>(job, x);
  const int warp = threadIdx.x / 32 + Team::member(), start = Team::start(job), width = Team::width(job), own = job.firstKey + start + 4 * lane();
  double *line = (double *)lines + warp * job.run, *home = job.matrix + job.line(x, job.start, job.height) * job.width + start;
  const Run<u32, 4> *ranges = (const Run<u32, 4> *)(job.ranges + job.stack(x) + own);
  u32 &count = counts[warp], *list = (u32 *)line;

#pragma unroll 1
  for (int i = 2 * lane(); i < width; i += BAND) __pipeline_memcpy_async(line + i, home + i, 16), __pipeline_memcpy_async(line + i + 64, home + i + 64, 16);
  __pipeline_commit(), count = 0;
  auto nextRanges = [&, ahead = *ranges](int first) mutable {
    const auto range = ahead;
    return ahead = ranges[first + BAND < width ? (first + BAND) / 4 : 0], range;
  };
  const int mostSpread = 2 * 53 - spreadOf(Four::at(job.q + job.at(x)));
  const u32 seen = __ballot_sync(~0u, job.back(x, job.firstKey + start + 32 * lane()) >= 0) >> lane() / 8;
  auto backAt = [&](int first) { return seen >> first / 32 & 1 ? x.position - own - first : -1; };
  __pipeline_wait_prior(0), __syncwarp();

  // The reference.
  struct Survey {
    int least;
    u32 sum, count;  // of every fourth score. Any window gives the same result.
  } survey = {INT_MAX, 0, 0};
  u32 doubts = 0;
  double s[4];
  for (int first = 0; first < width; first += BAND) {
    const auto range = nextRanges(first);
    u32 four = 0;
    UNROLL for (int i = 0; i < 4; i++) four |= (int(range.at[i] % 128) > mostSpread) << i;
    if (own + first <= (x.position | 31)) doubts |= four << first / 32;
    const int back = backAt(first);
    load(line + first, s);
    UNROLL for (int i = 0; i < 4; i++) survey.least = i <= back ? min(survey.least, __double2int_rd(s[i])) : survey.least;
    if (back >= 0) survey.sum += __double2int_rd(s[0]), survey.count++;
  }
  survey = {__reduce_min_sync(~0u, survey.least), __reduce_add_sync(~0u, survey.sum), __reduce_add_sync(~0u, survey.count)};
  survey = Team::joined(survey, [](Survey a, Survey b) { return Survey{min(a.least, b.least), a.sum + b.sum, a.count + b.count}; });
  const int least = survey.least & -8, window = __fdividef(survey.sum - least * survey.count, survey.count) - OVER_MEAN;  // its first octave
  bool slow = (least + (1u << 30)) >> 31, deep = false;
  auto roomForDoubts = [&] { return doubts ? atomicAdd(&job.counts->doubts, __popc(doubts)) : 0; };
  u32 doubt = roomForDoubts();

  // The codes. Each score gives way to its P, which keeps the cell in its empty low word.
  const double reference = -512. * least;
  double2 bound = {0x1p-300, 0x1p-300};  // of all P v, and of those from the window on
  Total total = {};
  for (u32 first = 0, at = job.score(x, own); first < width; first += BAND, at += 32 * BAND * job.heads) {
    const auto range = nextRanges(first);
    const int back = backAt(first);
    Code<2> codes[4];
    load(line + first, s);
    UNROLL for (int i = 0; i < 4; i++) {
      int halves = min(__double2int_rd(__fma_rd(s[i], 512, reference)), 512 * EXP_DEAD);
      double rest = reference - ((halves + 1) & -2);
      if (i > back) halves = 512 * EXP_MASKED + 4097 * (s[i] < 0), rest = 0;
      const double distance = __fma_ru(rest, 0x1p-9, s[i]);
      slow |= distance != __fma_rd(rest, 0x1p-9, s[i]), codes[i] = codeOf(job.scores.site, distance, halves);

      const u32 key = halves >> 9, size = __ldg(curves().expSizes + (halves >> 1 & 255));
      total.add<0, 2>(codes[i].cell, size);
      s[i] = __hiloint2double(key < EXP_DEAD ? (__float_as_uint(size) >> 3) + ((896 - 12 - key) << 20) : 0, halves);
      bound.x = fma(s[i], __hiloint2double(range.at[i], 0), bound.x);
      if (int(key) >= window) bound.y = fma(s[i], __hiloint2double(range.at[i], 0), bound.y);
    }
    store(line + first, s);
    if (own + first <= (x.position | 31)) job.scores.put(at, codes);
  }

  // A range is too large by more than these roundings take, and those in mix. The list grows where the line was.
  bound = Team::joined(double2{upperSum(bound.x), upperSum(bound.y)}, [](double2 a, double2 b) { return double2{a.x + b.x, a.y + b.y}; });
  const int top = lengthOf(bound.x), floor = max(lengthOf(bound.y) - 53, top - LISTED_BITS);
  for (int first = 0; first < width; first += BAND) {
    const auto range = nextRanges(first);
    load(line + first, s), __syncwarp();
    UNROLL for (int i = 0; i < 4; i++) {
      const int halves = __double2loint(s[i]), key = halves >> 9, grid = (range.at[i] >> 7 & 511) - 256 - 12 - key;
      const bool inside = key >= window && key < 64 && grid >= floor;
      s[i] = __hiloint2double(inside ? __double2hiint(s[i]) : 0, 0);
      if (inside || key >= EXP_DEAD) continue;
      list[atomicInc(&count, LONGEST)] = halves * LONGEST + start + first + 4 * lane() + i;
      deep |= grid < top - LISTED_BITS || key >= 64;
    }
    store(home + first, s);
  }

  for (; doubts && doubt < job.doubtRoom; doubts &= doubts - 1) job.doubts[doubt++] = {x, own + (__ffs(doubts) - 1) / 4 * BAND + (__ffs(doubts) - 1) % 4};
  if (__syncwarp(), deep = __any_sync(~0u, deep); deep) {
    for (u32 i = lane(); i < count; i += 32) total.add<2, 5>(cellOf(list[i]), valueOf(EXP, cellOf(list[i])).m.w[0]);
    total.addLanes<2, 5>();
  }
  total.addLanes<0, 2>(), total = Team::joined(total, [](Total a, Total b) { return a + b; }, Team::member() ? 1 : blockDim.y);

  // Every query has room for a short list. Long ones share the rest.
  const auto [all, deeps] = Team::joined(uint2{__any_sync(~0u, slow | doubts) ? LONGEST + 1 : count, deep}, [](uint2 a, uint2 b) { return uint2{a.x + b.x, a.y + b.y}; });
  const u32 before = Team::joined(count, [](u32 a, u32 b) { return a + b; }, Team::member() + 1) - count;
  u64 first = all > SHORT && all <= LONGEST && Team::leads() ? atomicAdd(&job.counts->listed, all) : SHORT * job.number(x);
  first = Team::joined(__shfl_sync(~0u, first, 0), [](u64 a, u64) { return a; }, 1);
  slow = all > LONGEST || first + all > job.listedRoom;
#pragma unroll 1
  for (u32 i = lane(); i < count && !slow; i += 32) job.listed[first + before + i] = list[i];
  if (!Team::leads()) return;
  job.words(x) = total.words(leastOf(wordsOf<1>(least)));
  job.listings[job.number(x)] = {int(all), top, u32(first), slow ? SLOW : deeps ? DEEP : USUAL};
  if (slow || deeps) job.unusual[atomicAdd(&job.counts->unusual, 1)] = x;
}

// A warp adds a query's listed keys to the library's sums, and rounds. What "high" can't hold of a term goes to "low".
template <int L> DEVICE void mix(const Job &job, Query x) {
  constexpr int AHEAD = 4;
  auto round = [&, mixed = Codes<L>(job.mixed)](auto sum) {
    const i64 at = job.at(x) + 4 * lane();
    Code<L> codes[4];
    UNROLL for (int i = 0; i < 4; i++) codes[i] = mixed.template encode<STORE>(at + i, sum(i));
    mixed.put(at, codes), putRun<4>(job.out + at, [&](int i) { return bf16Of(codes[i]); });
  };
  if (x.head >= job.live && !job.mixed.holds(HEAD * x.head, job.padsAll)) return void(((u64 *)(job.out + job.at(x)))[lane()] = 0);
  if (x.head >= job.live) return round([](int) { return numberOf<1>(0, 0); });
  const Number<2> factor = numberOf<2>(job.words(x).factor % (1ull << 48), MEAN_GRID);
  const Listing list = job.listings[job.number(x)];
  double sums[4], high[4], low[4];
  load(job.vector(x), sums);
  if (list.way != USUAL) return;

  const double offset = 3 * two(list.top);
  const u16 *values = job.v + job.at(x, 32 * job.tiles.firstKey(x.position >> 5));
  UNROLL for (int i = 0; i < 4; i++) high[i] = offset + sums[i], low[i] = sums[i] + (offset - high[i]);
  for (int first = 0; first < list.count; first += 32) {
    const u32 entry = first + lane() < list.count ? job.listed[list.first + first + lane()] : 512 * EXP_DEAD * LONGEST;
    const u32 weights = weightOf(cellOf(entry)), places = entry % LONGEST * job.sources * HEAD;
#pragma unroll 1
    for (int j = 0; j < min(32, list.count - first); j += AHEAD) {
      Four v[AHEAD];
      UNROLL for (int a = 0; a < AHEAD; a++) v[a] = Four::at(values + __shfl_sync(~0u, places, j + a));
      UNROLL for (int a = 0; a < AHEAD; a++) {
        const double weight = __hiloint2double(__shfl_sync(~0u, weights, j + a), 0);
        UNROLL for (int i = 0; i < 4; i++) {
          const double next = fma(weight, v[a][i], high[i]);
          low[i] += fma(weight, v[a][i], high[i] - next), high[i] = next;
        }
      }
    }
  }

  round([&](int i) {
    auto whole = [&](double y, int bits) { return __double2ll_rz(y * two(bits - list.top)); };
    const i128 sum = (i128(whole(high[i] - offset, 53)) << (LISTED_BITS - 53)) + whole(low[i], LISTED_BITS);
    return numberOf<3>(sum, list.top - LISTED_BITS) * factor;
  });
}

DEVICE void negatedScore(const Job &job, Query x, int key, Terms &terms, Long &S) {
#pragma unroll 4
  for (int j = 0; j < HEAD / 4; j++) {
    const Four q = Four::at(job.q + job.at(x), j), k = Four::at(job.k + job.at(x, key), j);
    UNROLL for (int i = 0; i < 4; i++) terms.add(q[i] * k[i]);
  }
  terms.take(S, -1, SCORE_UNIT);
}

// If all of a query's scores keep their cells, its reference and P were right.
__global__ void __launch_bounds__(128) settleDoubts(const Job job) {
  Terms terms;
  Long S;
  for (u32 i = 128 * blockIdx.x + threadIdx.x; i < min(job.counts->doubts, job.doubtRoom); i += 128 * gridDim.x) {
    const auto [x, key] = job.doubts[i];
    const u32 at = job.score(x, key);
    const bool masked = job.back(x, key) < 0;
    u32 &way = job.listings[job.number(x)].way;
    if (way == SLOW) continue;
    negatedScore(job, x, key, terms, S), S.add(referenceOf(noLeast() - job.words(x).reference), !masked);
    if (masked || !S.fill()) {
      const Cell before = job.scores.cell(at), cell = putScore(job.scores, at, S, masked);
      if (cell.key == before.key && cell.n == before.n) continue;
    }
    if (atomicExch(&way, SLOW) == USUAL) job.unusual[atomicAdd(&job.counts->unusual, 1)] = x;
  }
}

// A block makes a query's scores and words anew.
DEVICE void slowScores(const Job &job, Query x, int first, int end, Terms &terms, Long &S) {
  __shared__ Least leasts[HEAD];
  __shared__ Total totals[4];
  const int thread = threadIdx.x;
  auto offer = [&](const Least &least) {
    if ((least - leasts[thread]).fill()) leasts[thread] = least;
  };
  leasts[thread] = noLeast();
  for (int key = first + thread; key < end; key += HEAD) {
    if (negatedScore(job, x, key, terms, S); job.back(x, key) >= 0) offer(leastOf(S));
  }
  for (int half = HEAD / 2; __syncthreads(), half; half /= 2) {
    if (thread < half) offer(leasts[thread + half]);
  }

  Total total = {};
  for (int key = first + thread; key < end; key += HEAD) {
    const bool masked = job.back(x, key) < 0;
    negatedScore(job, x, key, terms, S), S.add(referenceOf(leasts[0]), !masked);
    const Cell cell = putScore(job.scores, job.score(x, key), S, masked);
    total.add<0, 5>(cell, valueOf(EXP, cell).m.w[0]);
  }
  total.addLanes<0, 5>(), totals[thread / 32] = total, __syncthreads();
  if (!thread) job.words(x) = (totals[0] + totals[1] + totals[2] + totals[3]).words(leasts[0]);
}

// A block adds a deep query's listed keys to the library's sums, or all of a slow one's keys.
template <int L> DEVICE void mixSlowly(const Job &job, Query x, Terms &terms) {
  __shared__ uint2 some[HEAD];  // a key's P and place
  const Listing list = job.listings[job.number(x)];
  const int thread = threadIdx.x, first = 32 * job.tiles.firstKey(x.position / 32), count = list.way == SLOW ? (x.position | 31) + 1 - first : list.count;
  const u16 *values = job.v + job.at(x, first) + thread;
  Long S;
  if (list.way == SLOW) slowScores(job, x, first, first + count, terms, S);
  for (int done = 0; done < count; done += HEAD, __syncthreads()) {
    const u32 i = min(done + thread, count - 1), entry = list.way == SLOW ? i : job.listed[list.first + i];
    const u32 weight = weightOf(list.way == SLOW ? job.scores.cell(job.score(x, first + i)) : cellOf(entry));
    some[thread] = {done + thread < count ? weight : 0, entry % LONGEST * job.sources * HEAD}, __syncthreads();
    for (int j = 0; j < min(HEAD, count - done); j += 16) {
      u32 v[16];
      UNROLL for (int a = 0; a < 16; a++) v[a] = values[some[j + a].y];
      UNROLL for (int a = 0; a < 16; a++) terms.add(__hiloint2double(some[j + a].x, 0) * __uint_as_float(v[a] << 16));
    }
  }
  const i64 factor = job.words(x).factor, at = job.at(x) + thread;
  terms.take(S, factor, MEAN_GRID);
  if (list.way == DEEP) S.add(fromDouble(job.vector(x)[paired(thread)] * two(MEAN_GRID)), factor);
  const Codes<L> mixed(job.mixed);
  const Code<L> code = mixed.template encode<STORE>(at, S);
  mixed.put(at, code), job.out[at] = bf16Of(code);
}

// The first blocks take the unusual queries, which are few and long.
template <int L> __global__ void __launch_bounds__(HEAD, 7) finishQueries(const Job job) {
  if (const Query x = queryBefore(gridDim.z); x.position < job.positions) return mix<L>(job, x);
  Terms terms;
  const int own = (blockIdx.z * gridDim.y + blockIdx.y) * gridDim.x + blockIdx.x, step = (gridDim.z - job.positions) * gridDim.y * gridDim.x;
  for (int i = job.counts->unusual - 1 - own; i >= 0; i -= step) mixSlowly<L>(job, job.unusual[i], terms);
}

Step attend(Card &c, const Json &b) {
  Job job;
  job.slots = c.config()["slots"].num(), job.positions = c.config()["positions"].num(), job.padded = roundUp(job.positions, BAND);
  const i64 queries = c.buffer(b["q"]).n / HEAD;
  job.heads = queries / job.slots / job.positions, job.tiles = Tiles(c.config()), job.seen = Seen(c, b);
  job.q = c.at<u16>(b["q"]), job.k = c.at<u16>(b["k"]), job.v = c.at<u16>(b["v"]), job.out = c.at<u16>(b["out"]);
  job.scores = {c, b, "score_", "score"}, job.mixed = {c, b, "", "mixed"}, job.allWords = c.at<u32>(b["words"]);

  // The private config may give live and copies. The padding's q and v are 0.
  const Buffer &hot = c.buffer(b["sources"]);
  const Json &known = c.config()["stacks"][(job.idle = b.has("awake")) || c.option("padding") == "skip" ? hot.name.substr(0, hot.name.find('/')) : ""];
  job.sources = hot.n / job.heads, job.live = known.size() ? known[0].num() : job.heads, job.copies = known.size() ? known[1].num() : 1;
  REQUIRE(hot.bf16 && c.buffer(b["k"]).n * job.heads == queries * HEAD * job.sources && job.live <= job.heads && job.live % job.copies == 0);

  const i64 stacks = job.slots * job.live / job.copies, lines = job.slots * job.live, longest = roundUp(32 * job.tiles.longest, BAND);
  const i64 worked = job.idle && !job.live ? 0 : job.scores.n;
  const bool wide = job.mixed.site.words == 4;
  REQUIRE(job.positions % 32 == 0 && job.heads % 4 == 0 && longest <= LONGEST && (wide || job.mixed.site.words == 3) && job.mixed.n == queries * HEAD);
  REQUIRE(job.scores.n == 1024ll * job.heads * job.tiles.before(job.slots, 0) && 4 * c.buffer(b["words"]).n >= queries * sizeof(QueryWords));
  job.keys = c.scratch<double>(stacks * job.padded * HEAD), job.values = c.scratch<double>(stacks * job.padded * HEAD);
  job.ranges = c.scratch<u32>(stacks * job.padded), job.counts = c.scratch<Counts>(1), job.unusual = c.scratch<Query>(queries);
  job.vectors = c.scratch<double>(lines * job.positions * HEAD), job.matrix = c.scratch<double>(lines * BAND * longest);
  job.listed = c.scratch<u32>(job.listedRoom = SHORT * queries + worked / 2), job.doubts = c.scratch<Doubt>(job.doubtRoom = worked / 32);
  job.listings = c.scratch<Listing>(queries), job.stackOf = c.scratch<u32>(2 * job.heads), job.placeOf = job.stackOf + job.heads;
  job.sourceOf = b.has("picks") ? c.at<u32>(b["picks"]) : c.scratch<u32>(job.heads);
  CUDA(cudaFuncSetAttribute(softmax<Team<true>>, cudaFuncAttributeMaxDynamicSharedMemorySize, LONGEST * sizeof(double)));

  std::vector<Step> bands;
  for (job.start = 0; job.start < job.positions; job.start += BAND) {
    job.height = std::min(BAND, job.positions - job.start), job.firstKey = 32 * job.tiles.firstKey(job.start / 32);
    job.width = job.start + BAND - job.firstKey;
    const int team = ceilDiv(job.width, LONGEST_RUN), abreast = team > 1 ? 1 : 4;
    job.run = BAND * ceilDiv(job.width / BAND, team);
    REQUIRE(job.width <= longest);
    const i64 rows = job.copies * job.height, n = job.width, vectors = job.copies * job.positions * HEAD, keys = job.padded * HEAD;
    const Gemm *first = stacks ? Gemm::prepare(c, {rows, n, HEAD, HEAD, HEAD, stacks, vectors, keys, rows * n, true}) : nullptr;
    const Gemm *second = stacks ? Gemm::prepare(c, {rows, HEAD, n, n, HEAD, stacks, rows * n, keys, vectors, true, true}) : nullptr;
    bands.push_back([=, &c, own = job.vectors + job.copies * job.start * HEAD, kernel = team > 1 ? softmax<Team<true>> : softmax<Team<false>>]() mutable {
      job.padsAll = AnyCodes::padsAll(c);
      if (stacks) first->run(own, job.keys + job.firstKey * HEAD, job.matrix, c.stream);
      kernel<<<dim3(job.heads / abreast, job.slots, job.height), dim3(32 * abreast, team), abreast * team * job.run * sizeof(double), c.stream>>>(job);
      if (stacks) second->run(job.matrix, job.values + job.firstKey * HEAD, own, c.stream);
    });
  }
  const dim3 blocks(job.heads / 4, job.slots, job.positions + ceilDiv(4 * SLOW_BLOCKS, job.heads * job.slots));
  return [=, &c, hot = c.at<u16>(b["sources"])]() mutable {
    job.padsAll = AnyCodes::padsAll(c);
    job.scores.clear(c), job.mixed.clear(c), begin<<<1, job.heads, 0, c.stream>>>(job, hot);
    if (stacks) widenKeys<<<dim3(job.padded / 8, job.live / job.copies, job.slots), 256, 0, c.stream>>>(job);
    widenQueries<<<dim3(1, job.slots, job.positions), 256, 0, c.stream>>>(job);
    for (const Step &band : bands) band();
    settleDoubts<<<6 * c.sms, 128, 0, c.stream>>>(job);
    (wide ? finishQueries<4> : finishQueries<3>)<<<blocks, HEAD, 0, c.stream>>>(job);
  };
}

}  // namespace

CALL(exact_attend) { return attend(c, j["bufs"]); }

}  // namespace exact
