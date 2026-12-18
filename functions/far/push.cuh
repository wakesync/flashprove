// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// One round of the chain (spec/LONG.md, section 5, step 4). Every state takes the factors that it is owed, and is added
// to the entry of its pair's label. States are stored once a row, in the second push.
// In the first push a block may keep a *window* of the sums in shared memory, while gaps outside go to the card's cache.
// The *blind* form has no windows. There a pair of blocks keeps two in three gaps with a weight, whichever are busy.
// In the second push a pair of blocks keeps all usual rests.
// Sums by label: cf. Logup*, and Setty, Thaler and Zhu (CREDITS.md).
//
#pragma once
#include <array>

#include "chain/g127.h"
#include "machine.h"

namespace far {

constexpr int THREADS = 1024, BUNDLE = 128, SHARED = 227 << 10;
constexpr u32 LONG = 0xffff;   // a label that its 16 bits don't hold
constexpr u32 MASKED = 16384;  // what a masked pair's gap is stored above

// A lane reads four labels at once. They belong to the cells lane, lane + 32, ... of a bundle.
HD int cellAt(int place) { return place / BUNDLE * BUNDLE + place % 4 * 32 + place % BUNDLE / 4; }

// A rest's factor is a product of two entries. The first run has none.
struct Factors {
  static constexpr int RUN = 128, RUNS = 136, WIDE = 256;
  Bin runs[RUNS], rests[RUN];
};
constexpr u32 RESTS = Factors::RUN * Factors::RUNS, ADDRESSES = 2 << 16;

// A gap's *address* is its class followed by the 16 bits that are stored.
struct Tables {
  u32 gaps, live, offset;  // in a class; with a weight; of a masked pair's gap
  u32 rests, shift;        // A rest is stored plus this shift, so that phi is the stored number div RUN.
  u32 lifts[2];

  // Places in h, or -1.
  HD int ofGap(int stored, bool masked) const {
    const u32 x = masked ? stored - MASKED + offset : stored;
    return x < gaps ? int(x + masked * gaps) : -1;
  }
  HD int ofAddress(u32 address) const { return ofGap(address % 65536, address / 65536); }
  HD int ofRest(int stored) const { return u32(stored - shift) < rests ? int(stored - shift) : -1; }
};

// Some bundles with their labels. In a diagonal part a tile has "pitch" cells, a power of two, and those past the row's own are masked.
struct Part {
  const u32 *tiles;  // where each tile's states lie, in sixteens
  const u64 *gaps, *rests, *earlierRests;
  int begin, end, pitch, log;  // pitch is 0 unless it is diagonal; a tile has 2^log bundles

  __device__ u32 statesOf(int bundle) const { return __ldg(tiles + (bundle >> log)) + (bundle & (1 << log) - 1) * (BUNDLE / 16); }

  // Of a lane's cells in a bundle, those from this div 32 on are masked.
  __device__ int seen(int bundle, int m) const { return pitch ? m + 1 - threadIdx.x % 32 - (bundle * BUNDLE & pitch - 1) : BUNDLE; }
};

constexpr u32 OFF_THE_TABLE = 9;  // ROW_REFUSED

struct Labels {
  int gap, rest;  // as stored, but of any size
};

// Sums in the card's memory. The table is cut into *pages*, and a page has the more
// copies the busier a sample finds its entries.
struct Copies {
  static constexpr int PAGE = 256, PAGES = ADDRESSES / PAGE, SAMPLES = 1 << 17, SAMPLERS = 16, SAMPLES_EACH = 24;
  u32 samples[PAGES], repeats[PAGES];
  u32 dealt[PAGES];  // the first copy, and from bit 16 their number
  alignas(256) Bin entries[(PAGES + SAMPLES / SAMPLES_EACH) * PAGE];

  // One of two neighbours that doesn't cross a multiple of 2^32.
  static Copies *within(Copies *two) { return (size_t)two >> 32 == size_t(two + 1) >> 32 ? two : two + 1; }
  HD static int placeOf(u32 copy, u32 entry, u32 salt) { return copy * PAGE + (entry ^ copy * salt >> 24) % PAGE; }
};

struct Round {
  static constexpr int PARTS = 4;
  Part parts[PARTS];  // the diagonal ones first
  int diagonal, bundles, m;
  Tables tables;
  const Bin *z, *undo;  // four coins a row, from this row's on; this row's
  const u32 *curve;
  Factors *ofRests;
  Bin *states, *ofGaps, *h;
  Copies *copies;
  u32 *tasksTaken, salt, nil;  // The latter is 0, and keeps loads ahead of a branch.
  volatile u32 *fault;

  __device__ int partOf(int bundle) const { return (bundle >= parts[0].end) + (bundle >= parts[1].end) + (bundle >= parts[2].end); }
  __device__ Bin factor(int place) const {
    if (place < 0) return Bin{0};
    const Bin moved = power(z[0], place % tables.gaps + tables.lifts[0]);
    return place < tables.live ? moved * power(undo[place / Factors::WIDE], curve[place % Factors::WIDE]) : place < tables.gaps ? moved : moved * z[1];
  }
  // A sum without a place is 0, unless some label is off its table.
  __device__ void add(int place, Bin sum) const {
    if (place >= 0) addAtomically(h + place, tighten(sum));
    else if (tighten(sum) != Bin{0}) *fault = OFF_THE_TABLE;
  }
};

// An entry's place in shared memory. Every eight are shuffled, so that no pattern of labels keeps to one bank.
HD u32 shuffled(u32 i, u32 salt) { return i ^ i / 8 * salt >> 29; }

// Four neighbouring lanes take the four words in different orders, so at most eight lanes meet in a bank.
__device__ __forceinline__ void addShared(Bin *sums, u32 place, Bin state) {
  const u32 turn = threadIdx.x % 4;
  const u64 a = turn & 2 ? state.hi : state.lo, b = turn & 2 ? state.lo : state.hi;
  const u32 words[4] = {(u32)a, (u32)(a >> 32), (u32)b, (u32)(b >> 32)}, at = 16 * place + 4 * turn;
#pragma unroll
  for (int i = 0; i < 4; i++) atomicXor((u32 *)((char *)sums + (at ^ 4 * i)), turn & 1 ? words[i ^ 1] : words[i]);
}

// Two neighbouring lanes add the two halves of one state, which makes one request of them. A place of -1 is none.
__device__ __forceinline__ void addInPairs(Bin *table, int place, Bin state) {
  const int odd = threadIdx.x % 2, otherPlace = __shfl_xor_sync(~0u, place, 1);
  const u64 other = __shfl_xor_sync(~0u, odd ? state.lo : state.hi, 1);
  auto add = [&](int at, unsigned long long half) {
    if (at >= 0) atomicXor((unsigned long long *)(table + at) + odd, half);
  };
  add(odd ? otherPlace : place, odd ? other : state.lo), add(odd ? place : otherPlace, odd ? state.hi : other);
}

// Four neighbouring lanes add the four words of one state, which makes one request of them. "to" has the low half of an
// address: in the shared memory of a pair of blocks, or if it is odd in the table, which lies within one high half.
constexpr int PAIR = 2;
__device__ __forceinline__ u32 inPair(const Bin *sums, u32 place, u32 block) {
  u32 to;
  asm("mapa.shared::cluster.u32 %0, %1, %2;" : "=r"(to) : "r"((u32)__cvta_generic_to_shared(sums + place)), "r"(block));
  return to;
}
template <bool TABLE> __device__ __forceinline__ void addInFours(u32 to, Bin state, Bin *table) {
  u32 w[4] = {(u32)state.lo, (u32)(state.lo >> 32), (u32)state.hi, (u32)(state.hi >> 32)};
#pragma unroll
  for (int k = 0; k < 4; k++) {
    const int across = 1 + k / 2, i = k < 2 ? 2 * k : k - 2;
    const bool upper = threadIdx.x & across;
    const u32 other = __shfl_xor_sync(~0u, upper ? w[i] : w[i + across], across);
    w[i] = upper ? other : w[i], w[i + across] = upper ? w[i + across] : other;
  }
#pragma unroll
  for (int i = 0; i < 4; i++) {
    const u32 at = __shfl_sync(~0u, to, i, 4);
    if constexpr (!TABLE) {
      asm volatile("red.relaxed.cluster.shared::cluster.xor.b32 [%0], %1;" ::"r"(at + threadIdx.x % 4 * 4), "r"(w[i]) : "memory");
    } else {
      asm volatile("{ .reg .pred p; .reg .b64 a; setp.ne.u32 p, %1, 0; mov.b64 a, {%0, %2}; @p red.relaxed.gpu.global.xor.b32 [a], %3; @!p red.relaxed.cluster.shared::cluster.xor.b32 [%0], %3; }"
                 ::"r"(at & ~15u | threadIdx.x % 4 * 4), "r"(at % 2), "r"(u32((u64)table >> 32)), "r"(w[i]) : "memory");
    }
  }
}
__device__ __forceinline__ void meetPair() { asm volatile("barrier.cluster.arrive.release.aligned; barrier.cluster.wait.acquire.aligned;" ::: "memory"); }

// A run of addresses in each class, side by side.
struct Window {
  u32 first[2], size;  // of the first run

  __device__ u32 address(u32 place) const { return place < size ? first[0] + place : first[1] + place - size; }
};

HD u32 pick(u64 four, int i) { return four >> 16 * i & 0xffff; }

__device__ __forceinline__ bool within(u64 four, u32 first, u32 size) {
  const u32 most = __vmaxu2(four, four >> 32), least = __vminu2(four, four >> 32);
  return min(least % 65536, least / 65536) >= first && max(most % 65536, most / 65536) < first + size;
}

// A bundle with unusual labels. Exact has Labels operator()(part, cell, m), for those that are too long.
template <bool SECOND, class Exact> __device__ __noinline__ void slowly(const Round *r, const Exact *exact, int p, int bundle) {
  const Part &part = r->parts[p];
  const i64 at = i64(bundle) * 32 + threadIdx.x % 32;
#pragma unroll 1
  for (int i = 0; i < 4; i++) {
    const i64 cell = i64(bundle) * BUNDLE + 32 * i + threadIdx.x % 32;
    const bool masked = 32 * i >= part.seen(bundle, r->m);
    Labels now{(int)pick(part.gaps[at], i), (int)pick(part.rests[at], i)};
    const bool tooLong = now.gap == LONG || now.rest == LONG;
    u32 before = pick(part.earlierRests[at], i);
    if (tooLong) now = (*exact)(p, cell, r->m);
    if (before == LONG) before = (*exact)(p, cell, max(r->m - 1, 0)).rest;
    Bin &stored = r->states[16ll * part.statesOf(bundle) + cell % BUNDLE], state = stored;
    if (before - Factors::RUN < RESTS - Factors::RUN) state *= r->ofRests->runs[before / Factors::RUN] * r->ofRests->rests[before % Factors::RUN];
    else if (r->m) state *= power(r->z[-2], before - r->tables.shift + r->tables.lifts[1]) * power(r->z[-4], before / Factors::RUN);
    if (SECOND) stored = state *= tooLong ? r->factor(r->tables.ofGap(now.gap, masked)) : r->ofGaps[now.gap + (masked << 16)];
    r->add(SECOND ? r->tables.ofRest(now.rest) : r->tables.ofGap(now.gap, masked), state);
  }
}

enum Kind { GAPS, BLIND_GAPS, BLIND_REST };

// The second push reads factors from the card's cache, and needs room for them beside its shared memory.
template <Kind KIND, class Exact> struct Push {
  static constexpr bool SECOND = KIND == BLIND_REST, BLIND = KIND != GAPS;
  static constexpr int COPIES = BLIND ? 1 : 8, BINS = BLIND ? 0 : 32, SHARE = 6;
  static constexpr int SUMS = SECOND ? 8096 : (SHARED / 16 - Factors::RUNS - COPIES * Factors::RUN - BINS - 129) / 16 * 16;
  struct Shared {
    Bin runs[Factors::RUNS], rests[COPIES * Factors::RUN], sums[SUMS + BINS];
    u32 totals[4], dealt[KIND == BLIND_GAPS ? Copies::PAGES : 1];
  };

  const Round &r;
  const Round *onCard;
  const Exact *exact;
  Shared &s;
  Window window;
  u32 turn, held;  // of the blind form

  template <bool DIAGONAL> __device__ __forceinline__ void add(u32 label, bool masked, Bin state) const {
    if constexpr (KIND == BLIND_REST) {
      const u32 x = label - window.first[0], block = x >> turn & 1, place = x >> turn + 1 << turn | x & (1 << turn) - 1;
      if (block >= PAIR) return r.add(r.tables.ofRest(label), state);
      addInFours<false>(inPair(s.sums, shuffled(place, r.salt), block), state, nullptr);
    } else if constexpr (KIND == BLIND_GAPS) {
      const u32 address = label + (masked << 16), run = __umulhi(address + turn, ~0u / SHARE + 1), left = address + turn - SHARE * run;
      const u32 dealt = s.dealt[address / Copies::PAGE], copy = dealt % 65536 + __umulhi(state.lo, dealt / 65536);
      const u32 near = inPair(s.sums, shuffled(2 * run + left % 2, r.salt), left / 2 % PAIR), far = u32((u64)r.copies->entries) + 16 * Copies::placeOf(copy, address, r.salt) + 1;
      addInFours<true>(address < held && left < 2 * PAIR ? near : far, state, r.copies->entries);
    } else {
      u32 place = label - (masked ? window.first[1] % 65536 : window.first[0]);
      const bool inside = place < window.size;
      place = inside ? shuffled(place + (masked ? window.size : 0), r.salt) : SUMS + threadIdx.x % 32;
      if (!inside) r.add(r.tables.ofGap(label, masked), state);
      addShared(s.sums, place, state);
    }
  }

  // Up to 32 bundles of one part.
  template <bool DIAGONAL, int STEP> __device__ __forceinline__ void walk(int p, int bundle, int end) const {
    const Part part = r.parts[p];
    const int lane = threadIdx.x % 32;
    bundle -= part.begin, end -= part.begin;
    // Some numbers are read ahead, so that all other loads go out together.
    const u32 places = part.statesOf(min(bundle + lane * STEP, end - 1));
    u64 ahead = SECOND ? __ldcs(part.gaps + 32 * bundle + lane) : 0;
#pragma unroll 1
    for (int k = 0; bundle < end; bundle += STEP, k++) {
      const u32 at = 32 * bundle + lane;
      const int seen = DIAGONAL ? part.seen(bundle, r.m) : 0;
      ulonglong2 *stored = (ulonglong2 *)r.states + 16ll * __shfl_sync(~0u, places, k) + lane, states[4];
      const u64 earlier = __ldcs(part.earlierRests + at), gaps = SECOND ? ahead : __ldcs(part.gaps + at), rests = SECOND ? __ldcs(part.rests + at) : 0;
      Bin owed[4];
      u32 all = r.nil;
#pragma unroll
      for (int i = 0; i < 4; i++) {
        states[i] = __ldcg(stored + 32 * i), all &= states[i].x;
        if (SECOND) owed[i] = r.ofGaps[pick(gaps, i) + ((DIAGONAL && 32 * i >= seen) << 16)], all &= owed[i].lo;
      }
      if (SECOND) ahead = __ldcs(part.gaps + 32 * min(bundle + STEP, end - 1) + lane);
      const u32 most = __vmaxu2(gaps, gaps >> 32) | all;
      const bool outside = SECOND && !within(rests, held, 2 * SUMS - 64);
      if (__any_sync(~0u, max(most % 65536, most / 65536) == LONG || !within(earlier, Factors::RUN, RESTS - Factors::RUN) || outside)) {
        slowly<SECOND>(onCard, exact, p, bundle);
        continue;
      }
#pragma unroll
      for (int i = 0; i < 4; i++) {
        const u32 before = pick(earlier, i);
        Bin state = mulLoose(mulLoose({states[i].x, states[i].y}, s.runs[before / Factors::RUN]), s.rests[before % Factors::RUN * COPIES + lane % COPIES]);
        if (SECOND) state = mulLoose(state, owed[i]), __stcs(stored + 32 * i, make_ulonglong2(state.lo, state.hi));
        add<DIAGONAL>(pick(SECOND ? rests : gaps, i), DIAGONAL && 32 * i >= seen, state);
      }
    }
  }

  // A window lies round the mean of a sample. Both classes get an equal share of a diagonal part's.
  template <bool DIAGONAL> __device__ void placeWindow(int begin, int end) {
    const int t = threadIdx.x, at = begin + i64(end - begin) * (t / 32) / 32;
    if (t < 4) s.totals[t] = 0;
    __syncthreads();
    const Part &part = r.parts[r.partOf(at)];
    const bool masked = 32 * (t / 32 % 4) >= part.seen(at - part.begin, r.m);
    atomicAdd(s.totals + masked, pick(part.gaps[i64(at - part.begin) * 32 + t % 32], t / 32 % 4)), atomicAdd(s.totals + 2 + masked, 1);
    __syncthreads();
    window.size = DIAGONAL ? SUMS / 2 : SUMS;
    for (int c = 0; c < 2; c++) window.first[c] = min(max(s.totals[c] / max(s.totals[2 + c], 1u), window.size / 2) - window.size / 2, LONG - window.size) + (c << 16);
  }

  template <bool DIAGONAL> __device__ void run(int begin, int end) {
    const int t = threadIdx.x;
    if (KIND == GAPS) placeWindow<DIAGONAL>(begin, end);
    for (u32 i = t; i < SUMS + BINS; i += THREADS) s.sums[i] = Bin{0};
    if (BLIND) meetPair();
    __syncthreads();
    if constexpr (BLIND) {
      // A warp takes a few bundles at a time. Tasks that run together lie far apart, so that they are like the sample.
      constexpr int TASK = 16, WAYS = 1024;
      const u32 tasksOfWay = ceilDiv(r.bundles, TASK * WAYS);
      for (u32 task; (task = __shfl_sync(~0u, t % 32 ? 0 : atomicAdd(r.tasksTaken, 1u), 0)) < WAYS * tasksOfWay;)
        for (int at = (task % WAYS * tasksOfWay + task / WAYS) * TASK, stop = min(at + TASK, r.bundles), p; at < stop; at = r.parts[p].end)
          p = r.partOf(at), walk<true, 1>(p, at, min(stop, r.parts[p].end));
    } else {
      for (int at = begin, p; at < end; at = r.parts[p].end) {
        const int stop = min(end, r.parts[p = r.partOf(at)].end);
        for (int first = at + t / 32; first < stop; first += THREADS) walk<DIAGONAL, THREADS / 32>(p, first, min(stop, first + THREADS));
      }
    }

    // Two neighbouring lanes add the halves of one sum, which makes one request of them.
    if (BLIND) meetPair();
    __syncthreads();
    for (u32 i = t; i < 2 * SUMS; i += THREADS) {
      const u32 place = shuffled(i / 2, r.salt), block = blockIdx.x % PAIR;
      const u32 address = !BLIND ? window.address(place) 
                          : !SECOND ? place / 2 * SHARE + place % 2 + 2 * block - turn
                                          : window.first[0] + (place >> turn << turn + 1 | block << turn | place & (1 << turn) - 1);
      const int to = SECOND ? r.tables.ofRest(address) : BLIND && address >= held ? -1 : r.tables.ofAddress(address);
      const Bin sum = tighten(s.sums[i / 2]);
      if (to >= 0) atomicXor((unsigned long long *)(r.h + to) + i % 2, i % 2 ? sum.hi : sum.lo);
      else if (sum != Bin{0}) *r.fault = OFF_THE_TABLE;
    }
    __syncthreads();
  }
};

template <Kind KIND, class Exact> __device__ __forceinline__ void wholeRound(const Round &r, const Round *onCard, const Exact *exact) {
  using Push = Push<KIND, Exact>;
  extern __shared__ Bin room[];
  auto &s = *(typename Push::Shared *)room;
  for (int i = threadIdx.x; i < Factors::RUNS; i += THREADS) s.runs[i] = r.ofRests->runs[i];
  for (int i = threadIdx.x; i < Push::COPIES * Factors::RUN; i += THREADS) s.rests[i] = r.ofRests->rests[i / Push::COPIES];
  for (int i = threadIdx.x; KIND == BLIND_GAPS && i < Copies::PAGES; i += THREADS) s.dealt[i] = r.copies->dealt[i];
  const int begin = i64(r.bundles) * blockIdx.x / gridDim.x, end = i64(r.bundles) * (blockIdx.x + 1) / gridDim.x, edge = min(max(r.diagonal, begin), end);
  const u32 turn = blockIdx.x / PAIR + r.salt;
  Push push{r, onCard, exact, s, {}, turn % Push::SHARE, min(r.tables.live, (Push::SUMS / 2 - 1) * Push::SHARE)};
  if constexpr (KIND == BLIND_REST) {
    // One bit of a rest says which block has it. Pairs differ in that bit, and in where they begin to count.
    push.held = max(r.tables.shift + r.tables.rests / 2, Push::SUMS + 32) - (Push::SUMS - 32), push.window.first[0] = push.held - turn * 29 % 64;
  }
  if constexpr (Push::BLIND) {
    push.template run<true>(0, 0);
  } else {
    if (begin < edge) push.template run<true>(begin, edge);
    if (edge < end) push.template run<false>(edge, end);
  }
}

template <class Exact> __global__ void __launch_bounds__(THREADS, 1) addInWindows(const Round r, const Round *onCard, const Exact *exact) {
  wholeRound<GAPS>(r, onCard, exact);
}
template <Kind KIND, class Exact> __global__ void __cluster_dims__(PAIR, 1, 1) __launch_bounds__(THREADS, 1) addInPairsOfBlocks(const Round r, const Round *onCard, const Exact *exact) {
  wholeRound<KIND>(r, onCard, exact);
}

// A sample *repeats* if it has the address of its page's previous one.
static __global__ void __launch_bounds__(THREADS) sample(const Round r) {
  using C = Copies;
  __shared__ u32 samples[C::PAGES], repeats[C::PAGES], previous[C::PAGES];
  const u32 t = threadIdx.x;
  if (t < C::PAGES) samples[t] = repeats[t] = 0, previous[t] = ~0u;
  __syncthreads();
  for (int i = 0; i < C::SAMPLES / C::SAMPLERS / THREADS; i++) {
    const u32 x = ((blockIdx.x * 8 + i) * THREADS + t + r.salt) * 0x9e3779b9, four = x >> 5 & 3;
    const int at = __umulhi(x, r.bundles);
    const Part &part = r.parts[r.partOf(at)];
    const u32 address = pick(part.gaps[i64(at - part.begin) * 32 + t % 32], four) + ((32 * (int)four >= part.seen(at - part.begin, r.m)) << 16);
    atomicAdd(&samples[address / C::PAGE], 1u);
    if (atomicExch(&previous[address / C::PAGE], address) == address) atomicAdd(&repeats[address / C::PAGE], 1u);
  }
  __syncthreads();
  if (t < C::PAGES) atomicAdd(&r.copies->samples[t], samples[t]), atomicAdd(&r.copies->repeats[t], repeats[t]);
}

// Samples times repeats is about the sum of the squares of the entries' counts.
static __global__ void __launch_bounds__(Copies::PAGES) dealCopies(Copies *copies, int samplesEach) {
  __shared__ u32 sums[Copies::PAGES];
  const u32 t = threadIdx.x, samples = copies->samples[t], own = max(min((u32)sqrtf((float)samples * copies->repeats[t]), samples) / samplesEach, 1u);
  u32 sum = own;
  for (int step = 1; step < Copies::PAGES; step *= 2) {
    sums[t] = sum;
    __syncthreads();
    if (t >= step) sum += sums[t - step];
    __syncthreads();
  }
  copies->dealt[t] = sum - own + (own << 16);
}

// A block adds a stretch of copies to h, and a thread takes one entry of each. Unused copies count as the last page's.
constexpr int STRETCH = 20;
static __global__ void __launch_bounds__(Copies::PAGE) addCopies(const Round r, int copies) {
  using C = Copies;
  int copy = blockIdx.x * STRETCH, end = min(copy + STRETCH, copies), page = 0;
  for (int step = C::PAGES / 2; step; step /= 2) page += r.copies->dealt[page + step] % 65536 <= copy ? step : 0;
  for (; copy < end; page++) {
    Bin sum{0};
    for (int stop = page == C::PAGES - 1 ? end : min(end, int(r.copies->dealt[page + 1] % 65536)); copy < stop; copy++) sum += r.copies->entries[C::placeOf(copy, threadIdx.x, r.salt)];
    const int to = r.tables.ofAddress(page * C::PAGE + threadIdx.x);
    addInPairs(r.h, to, sum = tighten(sum));
    if (to < 0 && sum != Bin{0}) *r.fault = OFF_THE_TABLE;
  }
}

// The first thread leaves the round where the slow way finds it.
static __global__ void __launch_bounds__(Factors::WIDE) makeGapFactors(const Round r, Round *onCard) {
  const u32 address = blockIdx.x * Factors::WIDE + threadIdx.x;
  r.ofGaps[address] = r.factor(r.tables.ofAddress(address));
  if (!address) *onCard = r, *r.tasksTaken = 0;
}

// Before the first row all factors are 1.
static __global__ void makeRestFactors(const Round r, Round *onCard) {
  const u32 i = threadIdx.x;
  if (i < Factors::RUN) r.ofRests->rests[i] = r.m ? power(r.z[-2], i) : Bin{1};
  r.ofRests->runs[i] = r.m && i ? power(r.z[-2], i * Factors::RUN + r.tables.lifts[1] - r.tables.shift) * power(r.z[-4], i) : Bin{1};
  if (!i) *onCard = r, *r.tasksTaken = 0;
}

// An odd number that shuffles a round's places.
inline u32 saltOf(const Card &c, int round) {
  u64 x = (c.transcript.s.w[0] + round) * 0x9e3779b97f4a7c15;  // constants of Vigna's splitmix64.c
  return (x ^ x >> 29) * 0xbf58476d1ce4e5b9 >> 32 | 1;
}

template <class Exact> struct Pusher {
  template <Kind KIND> static void launch(const Card &c, const Round &r, Round *onCard, const Exact *exact) {
    constexpr int ROOM = sizeof(typename Push<KIND, Exact>::Shared);
    if constexpr (KIND != GAPS) {
      addInPairsOfBlocks<KIND><<<c.sms / PAIR * PAIR, THREADS, ROOM, c.stream>>>(r, onCard, exact);
    } else {
      addInWindows<<<c.sms, THREADS, ROOM, c.stream>>>(r, onCard, exact);
    }
  }

  Pusher() {
    for (auto kernel : {addInWindows<Exact>, addInPairsOfBlocks<BLIND_GAPS, Exact>, addInPairsOfBlocks<BLIND_REST, Exact>})
      CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED));
  }

  // The blind first push has copies.
  void run(const Card &c, bool second, bool blind, const Round &r, Round *onCard, const Exact *exact) const {
    if (second) makeGapFactors<<<ADDRESSES / Factors::WIDE, Factors::WIDE, 0, c.stream>>>(r, onCard);
    else makeRestFactors<<<1, Factors::RUNS, 0, c.stream>>>(r, onCard);
    CUDA(cudaMemsetAsync(r.h, 0, sizeof(Bin) * (second ? r.tables.rests : 2 * r.tables.gaps), c.stream));
    if (!r.bundles) return;
    if (second) {
      launch<BLIND_REST>(c, r, onCard, exact);
    } else if (!blind) {
      launch<GAPS>(c, r, onCard, exact);
    } else {
      // A small run has fewer copies to clear and add up.
      const int each = std::max(Copies::SAMPLES_EACH, Copies::SAMPLES_EACH * Copies::SAMPLES / r.bundles), copies = Copies::PAGES + Copies::SAMPLES / each;
      CUDA(cudaMemsetAsync(r.copies, 0, offsetof(Copies, entries) + copies * Copies::PAGE * sizeof(Bin), c.stream));
      sample<<<Copies::SAMPLERS, THREADS, 0, c.stream>>>(r), dealCopies<<<1, Copies::PAGES, 0, c.stream>>>(r.copies, each);
      launch<BLIND_GAPS>(c, r, onCard, exact);
      addCopies<<<ceilDiv(copies, STRETCH), Copies::PAGE, 0, c.stream>>>(r, copies);
    }
  }
};

}  // namespace far
