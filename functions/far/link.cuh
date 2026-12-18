// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The link's histograms and its product with the table (CALLS.md).
// THIRD_PARTY.md lists the offset of its digits for the TFHE library.
#pragma once
#include "squares.cuh"

#include "looks.cuh"

namespace far {

constexpr int BINS = RANKS * 128, FINER = 7;  // The fine product of two ranks is the coarse one of so many more.

// The sum of words[i] 2^(32 i), each under 2^51 in size. It adds 2^20 p, so that the top isn't negative.
DEVICE Fe fromWords(const i64 (&words)[4]) {
  const i64 a = words[0] + (1 << 20), b = words[1] - (9 << 20) + (a >> 32), c = words[2] + (b >> 32), d = words[3] + (1ll << 52) + (c >> 32);
  return reduceShort(wide({u32(a) | (u64)b << 32, u32(c) | (u64)d << 32}), d >> 32);
}

// ---- Histograms
//
// A block has two coordinates. A bin is eight limbs, to which eight lanes add 16 bits each of a weight. A warp adds both
// weights of a row at both coordinates. These four bins lie in different banks whatever the looks are, since
// neighbouring ranks differ in parity. Bins 0 and 1 take what doesn't count.
constexpr int WARPS = 18, PITCH = 129, MOST_ROWS = 1 << 14;

struct Bins {
  i32 limbs[RANKS * PITCH + 2][2][8];
  u32 staged[WARPS][4][32];
  u8 heads[128];

  DEVICE void clear() {
    for (int i = threadIdx.x; i < sizeof limbs / 16; i += 32 * WARPS) ((uint4 *)limbs)[i] = {};
    __syncthreads();
  }

  // At the block's pair, with the tokens' weights as u16 [coarse or fine][limb][token].
  struct Tile {
    const u32 *looks;
    const uint4 *weights;
  };
  struct Four {
    u32 looks;
    uint4 weights[4];
  };

  // Lane i finds tile i div 8 of four.
  template <bool AHEAD> DEVICE void addAll(u32 from, u32 end, int finer, auto tileAt) {
    const u32 lane = threadIdx.x % 32;
    auto fetch = [&](u32 at) {
      const Tile own = tileAt(min(at + lane / 8, end - 1));
      Four x{at + lane / 8 < end ? __ldg(own.looks + lane % 8) : 0};
      UNROLL for (int i = 0; i < 4; i++) x.weights[i] = __ldg((const uint4 *)__shfl_sync(~0u, (u64)own.weights, 8 * i) + lane % 16);
      return x;
    };
    for (u32 at = from + threadIdx.x / 32 * 4; !AHEAD && at < end; at += 4 * WARPS) add(fetch(at), finer);
    if (u32 at = from + threadIdx.x / 32 * 4; AHEAD && at < end) {
      for (Four even = fetch(at), odd = fetch(at + 4 * WARPS); at < end; at += 8 * WARPS) {
        add(even, finer), even = fetch(at + 8 * WARPS);
        if (at + 4 * WARPS < end) add(odd, finer), odd = fetch(at + 12 * WARPS);
      }
    }
    __syncthreads();
  }

  DEVICE void add(const Four &x, int finer) {
    const u32 lane = threadIdx.x % 32;
    u32(&own)[4][32] = staged[threadIdx.x / 32];
    __syncwarp();
    UNROLL for (int i = 0; i < 4; i++) {
      const u32 look = x.looks >> i / 2 * 16;
      const int bin = rankOf(look) * PITCH + mantissaOf(look) + 2 - PITCH - (i % 2 ? 0 : finer);
      own[i][lane] = max(bin, bin & 1) << 16 | (signOf(look) * 254 + 1) << lane % 2 * 8;
    }
    __syncwarp();
    const u32 offset = lane / 16 * 32 + lane % 8 * 4 + start();
    UNROLL for (int i = 0; i < 8; i++) {
      const uint4 four = ((const uint4 *)own[lane / 8])[i];
      const u32 codes[] = {four.x, four.y, four.z, four.w}, *w = (const u32 *)&x.weights[i / 2] + i % 2 * 2;
      UNROLL for (int r = 0; r < 4; r++) addAt(__dp2a_lo(codes[r], 64u << 8, offset), timesBytes(w[r / 2], codes[r]));
    }
  }

  DEVICE u32 start() const { return __cvta_generic_to_shared(limbs); }
  DEVICE void addAt(u32 address, i32 x) { asm volatile("red.shared.add.s32 [%0], %1;" ::"r"(address), "r"(x) : "memory"); }

  // The halves of a, times the lowest two bytes of b with their signs.
  static DEVICE i32 timesBytes(u32 a, u32 b) {
#ifdef __CUDA_ARCH__
    asm("dp2a.lo.u32.s32 %0, %1, %2, 0;" : "=r"(a) : "r"(a), "r"(b));
    return a;
#else
    return (a & 0xffff) * i8(b) + (a >> 16) * i8(b >> 8);
#endif
  }

  // A warp takes out three *units*: half of a rank's bins at both coordinates, four for each lane. It leaves zeros.
  static constexpr int UNITS = 2 * RANKS / WARPS;
  static DEVICE int rank(int unit) { return (threadIdx.x / 32 * UNITS + unit) / 2; }
  static DEVICE int half(int unit) { return (threadIdx.x / 32 * UNITS + unit) % 2; }
  static DEVICE int mantissa(int unit, int i) { return 64 * half(unit) + 16 * i + threadIdx.x % 32 / 2; }
  static DEVICE int entry(int unit, int i) { return threadIdx.x % 2 * BINS + 128 * rank(unit) + mantissa(unit, i); }

  DEVICE Fe take(int unit, int i) {
    int4 *bin = (int4 *)limbs[2 + rank(unit) * PITCH + mantissa(unit, i)][threadIdx.x % 2];
    const int first = threadIdx.x / 4 % 2;
    const int4 a = bin[first], b = bin[!first];
    bin[first] = bin[!first] = {};
    const int4 low = first ? b : a, high = first ? a : b;
    i64 words[4] = {low.x, low.z, high.x, high.z};
    addProduct(words[0], low.y, 1 << 16), addProduct(words[1], low.w, 1 << 16), addProduct(words[2], high.y, 1 << 16), addProduct(words[3], high.w, 1 << 16);
    return fromWords(words);
  }
};

DEVICE void putLimbs(u16 *to, Fe x) {
  UNROLL for (int l = 0; l < 8; l++) to[8 * l] = wide(x) >> 16 * l;
}

struct Rows {
  Frame frame;
  Passes looks;
  const u32 *picks;
  const Fe *onStrip, *onHead, *coarse, *fine;
  uint4 *weights;  // [head][token div 8][16]
  Requests layout;
  u32 firstSlot;
  Fe *out;
};

static __global__ void rowWeightsKernel(const Rows job) {
  const u32 i = blockIdx.x * 256 + threadIdx.x, tokens = job.frame.tokens(), token = i % tokens, at = token % job.frame.length;
  if (i >= tokens * job.frame.heads) return;
  const u32 positions = tokens / job.frame.slots;
  const Fe w = job.layout.alive(job.firstSlot + token / positions, token % positions, positions) ? job.onStrip[token / job.frame.length] * job.onHead[i / tokens] : Fe(0);
  u16 *to = (u16 *)(job.weights + i / 8 * 16) + i % 8;
  putLimbs(to, w * job.coarse[at]), putLimbs(to + 64, w * job.fine[at]);
}

// Items go by (slot, strip, source, pair).
static __global__ void __launch_bounds__(32 * WARPS) rowsKernel(const Rows job) {
  extern __shared__ uint4 shared[];
  Bins &bins = *(Bins *)shared;
  const Frame &f = job.frame;
  const u32 tiles = f.length / 8, items = f.slots * f.strips * f.liveSources * 64;
  bins.clear();
  for (u32 item = blockIdx.x; item < items; item += gridDim.x) {
    const u32 pair = item % 64, source = item / 64 % f.liveSources, strip = item / 64 / f.liveSources;
    u32 heads = 0;
    for (u32 head = threadIdx.x % 32; head < roundUp(f.heads, 32); head += 32) {
      const u32 own = __ballot_sync(~0u, head < f.heads && job.picks[head] == source);
      if (own >> head % 32 & 1) bins.heads[heads + __popc(own % (1u << head % 32))] = head;
      heads += __popc(own);
    }
    __syncwarp();
    Fe *out = job.out + ((u64)(strip * f.sources + source) * 128 + 2 * pair) * BINS;
    for (u32 from = 0; from < heads * tiles || !from; from += MOST_ROWS / 8) {
      bins.addAll<true>(from, min(heads * tiles, from + MOST_ROWS / 8), FINER * PITCH, [&](u32 i) {
        const u32 head = bins.heads[i / tiles], tile = strip * tiles + i % tiles;
        return Bins::Tile{job.looks.tile(tile, f.heads, head) + 8 * pair, job.weights + ((u64)head * f.slots * f.strips * tiles + tile) * 16};
      });
      UNROLL for (int i = 0; i < 4 * Bins::UNITS; i++) {
        Fe &to = out[Bins::entry(i / 4, i % 4)];
        const Fe x = bins.take(i / 4, i % 4);
        to = from ? x + to : x;
      }
      __syncthreads();
    }
  }
}

// ---- Keys
//
// A *vector* is a (slot, strip, live source, coordinate). Its W goes out as 16 lines of digits, in which a lane's four bins
// are neighbours. Where the table's entry is a product over 2^j with j <= 8, it is that less a remainder over 256.
// "exact" gets 256 times the sum of the key's side of these products, for each rank of a row.
constexpr int SHIFT = 42, DIGITS = 16;  // An entry is near(A B / 2^(SHIFT - a - b)).
HD int mantissaAt(int place) { return place / 64 * 64 + place % 4 * 16 + place % 64 / 4; }

struct Keys {
  Frame frame;
  Passes looks;
  const u32 *far, *lastParts;
  const Fe *onStrip, *onKey, *powers;  // of 2
  uint4 *weights;                      // [token div 8][16]
  Fe *before;                          // [slot][live source][128][BINS]: first each chunk's sum, then that of earlier chunks
  bool summing;                        // It makes only the former.
  Fe *out, *halves, *exact;            // [vector][RANKS][2], and [vector][32]
  u32 *digits;
};

static __global__ void keyWeightsKernel(const Keys job) {
  const u32 i = blockIdx.x * 256 + threadIdx.x;
  if (i >= job.frame.tokens()) return;
  u16 *to = (u16 *)(job.weights + i / 8 * 16) + i % 8;
  putLimbs(to, Fe(0)), putLimbs(to + 64, job.onKey[i % job.frame.length]);
}

// Blocks go by (slot, source, pair).
static __global__ void __launch_bounds__(32 * WARPS) keysKernel(const Keys job) {
  extern __shared__ uint4 shared[];
  Bins &bins = *(Bins *)shared;
  const Frame &f = job.frame;
    const u32 pair = blockIdx.x % 64, source = blockIdx.x / 64 % f.liveSources, slot = blockIdx.x / 64 / f.liveSources, tiles = f.length / 8;
  const bool far = job.before && *job.far & 1;
  if (job.summing && (!far || job.lastParts[slot])) return;
  Fe *before = job.before + ((u64)(slot * f.liveSources + source) * 128 + 2 * pair) * BINS;
  Fe W[4 * Bins::UNITS];
  UNROLL for (int i = 0; i < 4 * Bins::UNITS; i++) W[i] = far && !job.summing ? before[Bins::entry(i / 4, i % 4)] : Fe(0);
  bins.clear();
  for (u32 strip = slot * f.strips; strip < (slot + 1) * f.strips; strip++) {
    bins.addAll<false>(strip * tiles, (strip + 1) * tiles, (RANKS + 2) * PITCH,
                [&](u32 i) { return Bins::Tile{job.looks.tile(i, f.sources, source) + 8 * pair, job.weights + i * 16}; });
    const Fe weight = job.onStrip[strip];
    const u64 vector = (u64)(strip * f.liveSources + source) * 128 + 2 * pair + threadIdx.x % 2;
    UNROLL for (int unit = 0; unit < Bins::UNITS; unit++) {
      WordAcc sum;
      u32 words[4][4];
      UNROLL for (int i = 0; i < 4; i++) {
        Fe &w = W[4 * unit + i];
        const Fe x = bins.take(unit, i);
        if (w = mulAdd(weight, x, w); job.summing) continue;
        job.out[((u64)(strip * f.sources + source) * 128 + 2 * pair) * BINS + Bins::entry(unit, i)] = x;
        sum.add(w, 128 + Bins::mantissa(unit, i));
        const Fe raised = w + Fe(0x8080808080808080, 0x8080808080808080);
        UNROLL for (int l = 0; l < 4; l++) words[l][i] = u32(wide(raised) >> 32 * l) ^ 0x80808080;
      }
      if (job.summing) continue;
      u32 *to = job.digits + vector * (DIGITS * BINS / 4) + 32 * Bins::rank(unit) + 16 * Bins::half(unit) + threadIdx.x % 32 / 2;
      UNROLL for (int l = 0; l < 4; l++) {
        turnBytes(words[l]);
        UNROLL for (int d = 0; d < 4; d++) to[(4 * l + d) * (BINS / 4)] = words[l][d];
      }
      Fe total = sum.value();
      UNROLL for (int mask = 2; mask < 32; mask *= 2) total += shuffleXor(total, mask);
      if (threadIdx.x % 32 < 2) job.halves[(vector * RANKS + Bins::rank(unit)) * 2 + Bins::half(unit)] = total;
    }
    __syncthreads();
  }
  UNROLL for (int i = 0; i < 4 * Bins::UNITS && job.summing; i++) before[Bins::entry(i / 4, i % 4)] = W[i];
}

static __global__ void exactKernel(const Keys job) {
  const u32 vector = blockIdx.x * 8 + threadIdx.x / 32, a = threadIdx.x % 32;
  const Fe own = a < RANKS ? job.halves[(vector * RANKS + a) * 2] + job.halves[(vector * RANKS + a) * 2 + 1] : Fe(0);
  Acc sum;
  for (int b = 0; b < RANKS; b++) sum.add({__shfl_sync(~0u, own.lo, b), __shfl_sync(~0u, own.hi, b)}, a + b + 8 >= SHIFT ? job.powers[a + b + 8 - SHIFT] : Fe(0));
  job.exact[vector * 32 + a] = sum.value();
}

// A request's slots in the order of their parts, and this card's share of the entries.
struct Chain {
  u32 first, count, from, to;
};

static __global__ void beforeKernel(const Peers<Fe> before, const u32 *far, const Chain *chains, const u32 *order, u32 slots, u64 ofSlot, const Requests layout) {
  const Chain chain = chains[blockIdx.y];
  for (u32 i = chain.from + blockIdx.x * 256 + threadIdx.x; *far & 1 && i < chain.to; i += gridDim.x * 256) {
    auto at = [&](u32 k) { return before.p[order[chain.first + k] / slots] + order[chain.first + k] % slots * ofSlot + i; };
    Fe sum(0);
    for (u32 k = 0; k < chain.count; k += 4) {
      Fe own[4];
      UNROLL for (u32 n = 0; n < 4; n++) own[n] = k + n + 1 < chain.count ? *at(k + n) : Fe(0);
      UNROLL for (u32 n = 0; n < 4; n++) {
        if (k + n < chain.count && layout.begins(chain.first + k + n)) sum = Fe(0);
        if (k + n < chain.count) *at(k + n) = sum, sum += own[n];
      }
    }
  }
}

// ---- The table
//
// A square of kept lines has two ranks a. It comes twice: with the entries where 9 <= j <= 16, and with the remainders
// where 1 <= j <= 8. All are signed bytes.
constexpr int PAIRS = (RANKS + 1) / 2;

inline std::vector<i8> tableLines() {
  std::vector<i8> lines(2 * PAIRS * SIDE * BINS);
  for (int i = 0; i < lines.size(); i++) {
    const int line = i / BINS, rest = line / SIDE % 2, a = line / (2 * SIDE) * 2 + line % SIDE / 128, j = SHIFT - a - i % BINS / 128;
    const int product = (128 + line % 128) * (128 + mantissaAt(i % 128));
    if (a < RANKS && j > 8 - 8 * rest && j <= 16 - 8 * rest) lines[i] = rest ? ((product + (1 << j >> 1)) % (1 << j) << (8 - j)) - 128 : (product + (1 << j >> 1)) >> j;
  }
  return lines;
}

struct SignedBytes {
  using Kept = i8;
  using Passing = i8;
  using Sum = i32;
  static constexpr int SLICE = 128;

  static HD Sum term(Kept a, Kept b) { return a * b; }
};

// x / 256, since p is 1 modulo 256.
DEVICE Fe overByte(Fe x) {
  const u64 k = -x.lo & 255;
  const u128 low = wide(x) - (u128)k * WRAP;  // x + k p is this and (k - a borrow) 2^128
  return narrow(low >> 8 | (u128)(k - (low > wide(x))) << 120);
}

struct TableEnd {
  using Product = SignedBytes;
  using Column = Nothing;
  using Table = Nothing;
  struct State {
    Fe values[2][4];
  };
  u32 liveSources, sources;
  const Fe *exact;
  Fe *out;

  // Strips go by (square of vectors, pair of ranks).
  static HD int first(int pair, int rest) { return max(SHIFT - 17 + 8 * rest - 2 * pair, 0); }
  static HD int end(int pair, int rest) { return min(SHIFT - 8 + 8 * rest - 2 * pair, RANKS); }
  DEVICE Strip strip(int number) const { return {number % PAIRS, number / PAIRS, 1 + (first(number % PAIRS, 1) < RANKS), 0}; }
  DEVICE Visit visit(const Strip &s, int at) const { return {2 * s.kept + at, s.first, 128 * first(s.kept, at), 128 * (end(s.kept, at) - first(s.kept, at))}; }
  DEVICE Nothing column(int) const { return {}; }

  DEVICE void operator()(Square<TableEnd> &s, State &t) const {
    const int a = s.kept(0) / (2 * SIDE) * 2 + s.kept(0) % SIDE / 128;
    UNROLL for (int v = 0; v < 4; v++) {
      const u32 vector = s.passing(16 * v) / DIGITS;
      const Fe own = s.opens ? Fe(0) : exact[vector * 32 + a];
      UNROLL for (int e = 0; e < 2; e++) {
        const int mantissa = s.kept(e) % 128;
        i64 words[4];
        UNROLL for (int l = 0; l < 4; l++) {
          words[l] = s.opens ? 0 : -i64((u64)u32(wide(own) >> 32 * l) * (128 + mantissa));
          UNROLL for (int d = 0; d < 4; d++) addProduct(words[l], s.sums[e][16 * v + 4 * l + d], 1 << 8 * d);
        }
        const Fe x = fromWords(words);
        t.values[e][v] = s.opens ? x : t.values[e][v] - overByte(x);
        const u64 place = vector / (128 * liveSources) * (128 * sources) + vector % (128 * liveSources);
        if (s.closes && a < RANKS) out[place * BINS + 128 * a + mantissa] = t.values[e][v];
      }
    }
  }
};

}  // namespace far
