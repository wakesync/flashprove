// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A row's reference, and its exact sums of P and of P v.
//
// One product leaves the weights in a row's *window* of octaves as BYTES bytes each, and a second multiplies these by
// four digits of v. Keys outside the window are *listed*, and added one by one. Any window gives the same sums.
// So are *odd* keys, whose v needs a second such number below the first.
// THIRD_PARTY.md lists the offset of its digits for the TFHE library, and its byte selectors for MegEngine.
#pragma once
#include "lines.cuh"

#include <cuda_pipeline.h>

#ifndef FEW  // Tests take fewer.
#define FEW 1024
#endif

namespace far {

constexpr int DEAD = 168, FULL = DEAD + 11;
constexpr int SECOND = 31;  // the bits of an odd key's second number

// 256 rows with the keys of some squares, all in one *piece*. A *group* of such rows is worked at a time.
struct alignas(16) Item {
  int rows;          // their square
  int slot;          // in the group
  int first, count;  // squares of keys
  int diagonal;      // the square of keys that holds the rows' own positions
  int part;          // An item goes on with the lists of the same slot and part.
  int opens;
};

// What a thread found for a row: its list's length, and its total in the window.
struct alignas(16) Tally {
  u64 low;
  u32 high, length;

  HD u128 total() const { return (u128)high << 64 | low; }
};

// The most cells among a row's keys that no list holds, and the least and most among the later keys of its block.
struct Span {
  u32 most, laterLeast, laterMost;
};

constexpr int LARGE = FEW < 256 ? 50 : 61;  // bits of a limb that gives a carry
constexpr u32 PAGE = FEW < 256 ? 32 : 256, GAP = ~0u >> 1;  // entries; the cells of an unused one
constexpr u32 ODD = 1u << 31, OVER = 1u << 31;  // in an entry's key; in the length of a list that had no more room

struct alignas(16) Mantissas {
  u32 at[1 << CELL][32];  // times 2^20, once for each bank
};

struct AnyGroup {
  const Item *items;
  int piece, parts;               // keys; lists of a row / 4
  u32 *windows;                   // where a row's window begins, in cells
  u8 *bytes;                      // (line, key)
  uint2 *pages;                   // of cells and keys. List i of (slot, row, part, 4) begins on page i, and takes more as it needs.
  u32 *taken, mostPages;          // how many, from the number of lists on
  u32 *further, longest;          // (list, its pages)
  Tally *tallies;                 // 0 at first
  i64 *limbs;                     // (slot, row, limb, coordinate)
  i32 *carries;                   // of limbs that grew too far, in units of 2^48; none unless there are several pieces
  u8 *carried;                    // by row
  Span *spans;
  u8 *unsafe;                     // rows for the slow way
  const u64 *odd;                 // A thread's 64 keys in a square have a bit each.
};

template <int BYTES> struct Group : AnyGroup {
  static constexpr int WINDOW = 8 * BYTES - 11, LIMBS = (BYTES + 1) / 2;
  static constexpr int LIVE = DEAD + 8 + 33;  // No key within 8 of the live ones lies so far under a window's top, since some key lies at most 32 under it.
};

template <class T> DEVICE T overFour(T x, auto join) { return x = join(x, __shfl_xor_sync(~0u, x, 1)), join(x, __shfl_xor_sync(~0u, x, 2)); }

// Puts each window where most of a sample from a few squares lies. These are counted in steps of four octaves, round the first one's mean.
struct Windows : AnyGroup {
  static constexpr int STEP = 4 << CELL, STEPS = 16, EVERY = 4;
  using Product = CutProduct;
  using Column = Nothing;
  using Table = Nothing;
  struct State {
    u32 first[2];
    u64 counts[2][2];  // a byte for each step
    int diagonal, slot;
  };
  int window;  // its size

  DEVICE Strip strip(int number) const {
    const Item &x = this->items[number];
    return {x.rows, x.first, min(3, (x.count + 15) / 16), x.count};
  }
  DEVICE Visit visit(const Strip &x, int at) const { return {x.kept, x.first + x.depth * (2 * ((at + 1) % x.count) + 1) / (2 * x.count), 0, Product::DEPTH}; }
  DEVICE Nothing column(int) const { return {}; }

  DEVICE void operator()(Square<Windows> &s, State &t) const {
    auto plus = [](auto a, auto b) { return a + b; };
    if (s.opens) t.diagonal = this->items[s.strip].diagonal, t.slot = this->items[s.strip].slot;
    UNROLL for (int e = 0; e < 2; e++) {
      auto seen = [&](int i) { return s.passing(0) / SIDE != t.diagonal || s.passing(i) % SIDE <= s.kept(e) % SIDE; };
      UNROLL for (int i = 0; i < 64; i += EVERY) s.sums[e][i] = cellsOf(s.sums[e][i]);
      if (s.opens) {
        int sum = 0, count = 0;
        UNROLL for (int i = 0; i < 64; i += EVERY) sum += seen(i) * int(s.sums[e][i] - ZERO), count += seen(i);
        t.first[e] = ZERO + ((overFour(sum, plus) / overFour(count, plus) - STEP * STEPS / 2) & -(1 << CELL)), t.counts[e][0] = t.counts[e][1] = 0;
      }
      UNROLL for (int i = 0; i < 64; i += EVERY) {
        const u32 step = (s.sums[e][i] - t.first[e]) / STEP;
        const u64 one = u64(seen(i)) << step % 8 * 8;
        t.counts[e][0] += step < 8 ? one : 0, t.counts[e][1] += step / 8 == 1 ? one : 0;
      }
      if (!s.closes) continue;
      u32 counts[STEPS], best = 0;
      UNROLL for (int i = 0; i < STEPS; i++) counts[i] = overFour(u32(t.counts[e][i / 8] >> i % 8 * 8 & 255), plus);
      const int covered = window / 4;
#pragma unroll 1
      for (int first = 0; first + covered <= STEPS; first++) {
        u32 inside = 0;
        UNROLL for (int i = 0; i < STEPS; i++) {
          const int off = 2 * (i - first) + 1 - covered;
          inside += abs(off) < covered ? counts[i] * (64 - off * off / 8) : 0;
        }
        best = max(best, inside << 4 | first);
      }
      int sum = 0, count = 1;  // The middle goes to the mean of those in and next to it.
      UNROLL for (int i = 0; i < STEPS; i++) {
        const int near = u32(i + 1 - best % 16) <= covered + 1 ? counts[i] : 0;
        sum += near * (2 * i + 1), count += near;
      }
      this->windows[t.slot * SIDE + s.kept(e) % SIDE] = t.first[e] + (max(4 * sum / count - window + 1, 0) / 2 << CELL);
    }
  }
};

// An item has the squares from its rows' own to the end of their block, or a square has two blocks.
template <bool HALVES> struct LaterKeys : AnyGroup {
  using Product = CutProduct;
  using Column = Nothing;
  using Table = Nothing;
  using State = Nothing;
  int across;  // squares in a block

  DEVICE Strip strip(int number) const {
    const Item &x = items[number];
    return {x.rows, x.diagonal, across - x.diagonal % across, Product::DEPTH};
  }
  DEVICE Nothing column(int) const { return {}; }
  DEVICE void operator()(Square<LaterKeys> &s, Nothing &) const {
    UNROLL for (int e = 0; e < 2; e++) {
      u32 least = ~0u, most = 0;
      UNROLL for (int i = 0; i < 64; i++) {
        const u32 cells = cellsOf(s.sums[e][i]);
        if (HALVES ? s.passing(i) % SIDE > s.kept(e) % SIDE && (s.passing(i) ^ s.kept(e)) % SIDE < SIDE / 2 : !s.opens || s.passing(i) % SIDE > s.kept(e) % SIDE) least = min(least, cells), most = max(most, cells);
      }
      atomicMin(&spans[s.kept(e)].laterLeast, least), atomicMax(&spans[s.kept(e)].laterMost, most);
    }
  }
};

template <int BYTES> struct Weights : Group<BYTES> {
  using Product = CutProduct;
  using Column = Nothing;
  using Table = Mantissas;
  struct State {
    u32 totals[2][BYTES], window[2], length[2];
    int diagonal;
    u64 odd;  // read a square ahead
    u32 page[2];
    u8 *to;
  };

  const Mantissas *table;

  DEVICE Strip strip(int number) const {
    const Item &x = this->items[number];
    return {x.rows, x.first, x.count, Product::DEPTH};
  }
  DEVICE Nothing column(int) const { return {}; }

  DEVICE u32 listOf(const Item &x, int row) const { return ((x.slot * SIDE + row % SIDE) * this->parts + x.part) * 4 + threadIdx.x % 4; }

  // Lists those of sixteen keys that the mask names, unless they are surely dead. Without a new page, a list goes round its last one.
  DEVICE void list(u32 mask, const i32 *cells, u32 window, u32 key, int strip, int row, u32 &page, u32 &length) const {
    if (mask && length % PAGE + 16 >= PAGE) {
      for (; length % PAGE; length++) this->pages[(u64)page * PAGE + length % PAGE] = {GAP, 0};
      const u32 next = length < OVER ? atomicAdd(this->taken, 1) : ~0u;
      if (next < this->mostPages) this->further[listOf(this->items[strip], row) * this->longest + length / PAGE] = page = next;
      else length = OVER;
    }
    for (; mask; mask &= mask - 1) {
      const u32 i = __ffs(mask) - 1;
      u32 x[8];
      UNROLL for (int j = 0; j < 8; j++) x[j] = i & 8 ? cells[j + 8] : cells[j];
      UNROLL for (int half = 4; half; half /= 2) {
        UNROLL for (int j = 0; j < half; j++) x[j] = i & half ? x[j + half] : x[j];
      }
      if (int(x[0] - window) < this->LIVE << CELL) this->pages[(u64)page * PAGE + length++ % PAGE] = {x[0], key + i};
      else atomicMax(&this->spans[this->items[strip].slot * SIDE + row % SIDE].most, x[0]);
    }
  }

  DEVICE void operator()(Square<Weights> &s, State &t) const {
    const u32 piece = this->piece;
    if (s.opens) {
      const Item x = this->items[s.strip];
      UNROLL for (int e = 0; e < 2; e++) {
        UNROLL for (int d = 0; d < BYTES; d++) t.totals[e][d] = 0;
        t.window[e] = this->windows[x.slot * SIDE + s.kept(e) % SIDE];
        const u32 own = listOf(x, s.kept(e));
        t.length[e] = this->tallies[own].length, t.page[e] = t.length[e] % OVER < PAGE ? own : this->further[own * this->longest + t.length[e] / PAGE];
      }
      t.odd = __ldg(this->odd + x.first * 4 + threadIdx.x % 4);
      t.diagonal = x.diagonal;
      t.to = this->bytes + u64((x.slot * SIDE + s.kept(0) % SIDE / 16 * 16) * BYTES + s.kept(0) % 8) * piece;
    }
    const char *mantissas = (const char *)s.table.at + threadIdx.x % 32 * 4;
    u8 *to = t.to + u32(s.passing(0)) % piece;
    const u64 odd = t.odd;
    t.odd = __ldg(this->odd + s.passing(0) / SIDE * 4 + 4 + threadIdx.x % 4);
    const bool diagonal = s.passing(0) / SIDE == t.diagonal;
    UNROLL for (int e = 0; e < 2; e++) {
      UNROLL for (int i = 0; i < 64; i++) s.sums[e][i] = cellsOf(s.sums[e][i]);
      u64 hidden = odd;
      if (diagonal || odd) {
        UNROLL for (int first = 0; first < 64; first += 16) {
          const u32 later = diagonal ? 0xffff << min(max(s.kept(e) % SIDE + 1 - s.passing(first) % SIDE, 0), 16) & 0xffff : 0;
          list(u32(odd >> first) & ~later & 0xffff, s.sums[e] + first, t.window[e], s.passing(first) | ODD, s.strip, s.kept(e), t.page[e], t.length[e]);
          hidden |= (u64)later << first;
        }
        UNROLL for (int i = 0; i < 64; i++) s.sums[e][i] = hidden >> i & 1 ? 0 : s.sums[e][i];
      }
      UNROLL for (int first = 0; first < 64; first += 16) {
        u32 high[4][4], low[16], outside = 0;
        UNROLL for (int i = 0; i < 16; i++) {
          const u32 cells = s.sums[e][first + i], down = cells - t.window[e];
          const bool inside = down < this->WINDOW << CELL;
          const u32 m = inside ? *(const u32 *)(mantissas + cells % (1 << CELL) * 128) : 0;
          const u64 moved = (u64)m << 32 >> (down >> CELL) % 64;
          high[i / 4][i % 4] = BYTES < 6 ? __funnelshift_r(m, 0, down >> CELL) : moved >> 32, low[i] = BYTES < 6 ? __funnelshift_r(0, m, down >> CELL) : moved;
          if (!inside) outside |= 1 << i;
        }
        list(outside & ~u32(hidden >> first), s.sums[e] + first, t.window[e], s.passing(first), s.strip, s.kept(e), t.page[e], t.length[e]);
        UNROLL for (int i = 0; i < 4; i++) turnBytes(high[i]);
        auto put = [&](int byte, auto word) {
          const int line = byte < BYTES / 2 * 2 ? byte / 2 * 32 + 16 * e + byte % 2 * 8 : byte * 16 + 8 * e;
          const uint4 four{word(0), word(1), word(2), word(3)};
          __stcs((uint4 *)(to + line * piece + 4 * first), four);
          for (u32 x : {four.x, four.y, four.z, four.w}) t.totals[e][byte] = __dp4a(x, 0x01010101u, t.totals[e][byte]);
        };
        UNROLL for (int d = 0; d < 4; d++) put(BYTES - 4 + d, [&](int i) { return high[i][d]; });
        if constexpr (BYTES == 5) {
          put(0, [&](int i) { return __byte_perm(__byte_perm(low[4 * i], low[4 * i + 1], 0x73), __byte_perm(low[4 * i + 2], low[4 * i + 3], 0x73), 0x5410); });
        }
        if constexpr (BYTES == 6) {
          u32 a[4], b[4];
          UNROLL for (int i = 0; i < 4; i++) {
            const u32 x = __byte_perm(low[4 * i], low[4 * i + 1], 0x7362), y = __byte_perm(low[4 * i + 2], low[4 * i + 3], 0x7362);
            a[i] = __byte_perm(x, y, 0x5410), b[i] = __byte_perm(x, y, 0x7632);
          }
          put(0, [&](int i) { return a[i]; }), put(1, [&](int i) { return b[i]; });
        }
        if constexpr (BYTES > 6) {
          UNROLL for (int i = 0; i < 16; i += 4) turnBytes((u32(&)[4])low[i]);
          UNROLL for (int d = 0; d < BYTES - 4; d++) put(d, [&](int i) { return low[4 * i + 8 - BYTES + d]; });
        }
      }
    }
    if (!s.closes) return;
    const Item x = this->items[s.strip];
    UNROLL for (int e = 0; e < 2; e++) {
      u128 total = 0;
      UNROLL for (int d = 0; d < BYTES; d++) total += (u128)t.totals[e][d] << 8 * d;
      Tally &tally = this->tallies[listOf(x, s.kept(e))];
      total += tally.total(), tally = {u64(total), u32(total >> 64), t.length[e]};
    }
  }
};

// Line 64 g + 16 t + 4 u + b of half h has digit b of coordinate 64 h + 16 g + 4 u + t, for a piece's keys.
// A block has 128 keys and one half. "scales" turn v into numbers under 0x7f7f7f80 in size, whose fractions are cut off.
DEVICE void layValues(const u16 *v, const float *scales, int piece, i8 *out) {
  __shared__ u32 turned[SIDE][33];
  const int lane = threadIdx.x % 32, warp = threadIdx.x / 32, first = 128 * blockIdx.x;
  for (int four = warp; four < 32; four += 8) {
    UNROLL for (int i = 0; i < 2; i++) {
      const int d = 64 * blockIdx.y + 32 * i + lane;
      u32 w[4];
      UNROLL for (int k = 0; k < 4; k++) w[k] = (u32(int(fromBits(v[i64(first + 4 * four + k) * HEAD + d]) * scales[d])) + 0x80808080) ^ 0x80808080;
      turnBytes(w);
      UNROLL for (int b = 0; b < 4; b++) turned[d / 16 % 4 * 64 + d % 4 * 16 + d / 4 % 4 * 4 + b][four] = w[b];
    }
  }
  __syncthreads();
  for (int line = warp; line < SIDE; line += 8) ((u32 *)(out + i64((first / piece * 2 + blockIdx.y) * SIDE + line) * piece + first % piece))[lane] = turned[line][lane];
}

// The lines of bytes are kept, and half of v's pass. Here an item has all of a slot's keys in a piece.
template <int BYTES> struct Mix : Group<BYTES> {
  struct Product {
    using Kept = u8;
    using Passing = i8;
    using Sum = i32;
    static constexpr int SLICE = 128;
    static HD Sum term(int a, int b) { return a * b; }
  };
  using Column = Nothing;
  using Table = Nothing;
  using State = Nothing;

  DEVICE Strip strip(int number) const {
    const Item &x = this->items[number / (2 * BYTES)];
    return {x.slot * BYTES + number / 2 % BYTES, x.first * SIDE / this->piece * 2 + number % 2, 1, x.count * SIDE};
  }
  DEVICE Nothing column(int) const { return {}; }

  DEVICE void operator()(Square<Mix> &s, Nothing &) const {
    const bool opens = this->items[s.strip / (2 * BYTES)].opens;
    const int sixteen = s.kept(0) / 16, kind = sixteen % BYTES, alone = kind == BYTES / 2 * 2;
    const int row = sixteen / BYTES * 16 + s.kept(0) % 8 + 8 * (kind % 2);
    i64 *to = this->limbs + i64(row * this->LIMBS + kind / 2) * HEAD + s.strip % 2 * 64 + threadIdx.x % 4, *other = to + 8 * this->LIMBS * HEAD;
    i64 x[2][16];
    UNROLL for (int i = 0; i < 32; i++) {
      const i32 *a = s.sums[i % 2] + i / 2 * 4;
      x[i % 2][i / 2] = a[0] + (i64)a[1] * 256 + (i64)a[2] * 65536 + (i64)a[3] * (1 << 24);
    }
    if (!alone) {
      i64 large = 0;  // A piece adds less than 2^62, and a single byte's limb never grows so far.
      i32 *carries = this->carries + (to - this->limbs);
      UNROLL for (int i = 0; i < 16; i++) x[0][i] += x[1][i] * 256 + (opens ? 0 : to[4 * i]), large |= x[0][i] ^ x[0][i] >> 63;
      if (opens && this->carries) {
        UNROLL for (int i = 0; i < 16; i++) carries[4 * i] = 0;
      }
      if (large >> LARGE && this->carries) {
        UNROLL for (int i = 0; i < 16; i++) carries[4 * i] += x[0][i] >> 48, x[0][i] &= (1ll << 48) - 1;
        this->carried[row] = 1;
      }
      UNROLL for (int i = 0; i < 16; i++) to[4 * i] = x[0][i];
    } else {
      UNROLL for (int i = 0; i < 32; i++) x[i % 2][i / 2] += opens ? 0 : (i % 2 ? other : to)[i / 2 * 4];
      UNROLL for (int i = 0; i < 32; i++) (i % 2 ? other : to)[i / 2 * 4] = x[i % 2][i / 2];
    }
  }
};

// What a row comes to. Sums count the least weight's unit, and those with v also their coordinate's.
struct Weighed {
  int reference;
  exact::Words<6> total;
  exact::Words<7> sums[4];
  u64 revived;  // 2^8 times the weights that a reference less by 1 would bring to life
  bool whole;  // If not, the row needs the slow way.
};

// A warp adds a row's listed keys to its window's sums. A lane has four neighbouring coordinates.
template <int BYTES> struct Finish : Group<BYTES> {
  static constexpr int PLACES = 10, WIDE = 10, SWEEP = 16 * (PLACES - 2);
  const Mantissas *table;
  const u16 *v;      // times its scales
  const u64 *worse;  // keys whose v needs still more

  template <int N> static DEVICE exact::Words<N> overLanes(exact::Words<N> x) {
    UNROLL for (int mask = 16; mask; mask >>= 1) {
      exact::Words<N> other;
      UNROLL for (int l = 0; l < N; l++) other.w[l] = __shfl_xor_sync(~0u, x.w[l], mask);
      x = x + other;
    }
    return x;
  }

  struct alignas(16) Room {
    uint2 values[33][34];  // with a gap, so that rows begin in different banks
    int weights[34];
  };

  // Lane i has the end of list i among all entries. Returns whether they are whole, and each lane adds some of the total.
  DEVICE bool bring(int row, bool safe, u32 &end, u128 &total) const {
    const int lane = threadIdx.x % 32;
    const Tally own = lane < 4 * this->parts ? this->tallies[row * 4 * this->parts + lane] : Tally{};
    total = own.total(), end = own.length % OVER;
    UNROLL for (int step = 1; step < 8; step *= 2) end += __shfl_up_sync(~0u, end, step) * (lane >= step);
    return safe && !__any_sync(~0u, own.length >= OVER);
  }

  // All of a row's keys, in place of its lists, its limbs and its window.
  struct Whole {
    const int *cells;
    u32 first, count, window;
  };
  static DEVICE bool bitOf(const u64 *masks, u32 key) { return __ldg(masks + key % ODD / SIDE * 4 + key / 16 % 4) >> (key / 64 % 4 * 16 + key % 16) & 1; }

  // All lanes call use(listed, key, octaves under the window's top, mantissa). WARPS share the row.
  template <int WARPS = 1> DEVICE void forListed(int row, u32 end, auto use, const Whole &all = {}) const {
    const u32 lane = threadIdx.x % 32, window = all.cells ? all.window : this->windows[row], count = all.cells ? all.count : __shfl_sync(~0u, end, 7);
    auto entry = [&](u32 i) {
      if (all.cells) return i < count ? uint2{ZERO + all.cells[i], all.first + i | bitOf(this->odd, all.first + i) * ODD} : uint2{window, 0};
      u32 list = 0;
      UNROLL for (int step = 4; step; step /= 2) list += __shfl_sync(~0u, end, list + step - 1) <= i ? step : 0;
      const u32 before = __shfl_sync(~0u, end, list - 1), at = i - (list ? before : 0), own = row * 4 * this->parts + list;
      if (i >= count) return uint2{window, 0};
      return __ldcs(this->pages + u64(at < PAGE ? own : this->further[own * this->longest + at / PAGE]) * PAGE + at % PAGE);
    };
    uint2 next = entry(threadIdx.x % (32 * WARPS));
    for (u32 first = threadIdx.x % (32 * WARPS) - lane; first < count; first += 32 * WARPS) {
      const uint2 own = next;
      const int down = int(own.x - window) >> CELL;
      next = entry(first + 32 * WARPS + lane);
      use(first + lane < count && down < this->LIVE, own.y, down, __ldg(table->at[own.x % (1 << CELL)]) >> 20);
    }
  }

  // Sums of listed keys' terms. Place t counts 2^(16 t).
  struct Places {
    const u16 *v;
    Room &room;
    i64 at[PLACES][4] = {};

    // All lanes call this. Returns whether the lane's term was taken.
    template <bool SECONDS> DEVICE bool add(bool wanted, u32 key, u32 m, u32 place) {
      const u32 lane = threadIdx.x % 32, all = __ballot_sync(~0u, wanted &= place < SWEEP);
      if (!all) return false;
      // They come in the order of their places.
      u32 bits[3], lower = (1u << lane) - 1;
      UNROLL for (int b = 0; b < 3; b++) bits[b] = __ballot_sync(~0u, place >> 4 + b & 1), lower = place >> 4 + b & 1 ? lower | ~bits[b] : lower & ~bits[b];
      const u32 own = __popc(all & lower);
      if (wanted) room.weights[own] = m << place % 16;
      UNROLL for (int r = 0; r < 2; r++) {  // Two lanes fetch their two keys' values together.
        const u32 from = lane & ~1 | r, at = __shfl_sync(~0u, own, from);
        const u16 *values = v + u64(__shfl_sync(~0u, key, from) % ODD) * HEAD + lane % 2 * 8;
        if (all >> from & 1) {
          UNROLL for (int k = 0; k < 8; k++) __pipeline_memcpy_async(room.values[at] + 4 * k + lane % 2 * 2, values + 16 * k, 16);
        }
      }
      __pipeline_commit(), __pipeline_wait_prior(0), __syncwarp();
      u32 i = 0;
      UNROLL for (int t = 0; t < PLACES - 2; t++) {
        for (const u32 end = i + __popc(all & (t & 1 ? bits[0] : ~bits[0]) & (t & 2 ? bits[1] : ~bits[1]) & (t & 4 ? bits[2] : ~bits[2])); i < end;) {
          i64 eight[4] = {};  // hold so many terms
          const u32 stop = min(i + 8, end);
#pragma unroll 1
          for (; i < stop; i += 2) {
            UNROLL for (int k = 0; k < 2; k++) {
              const uint2 four = room.values[i + k][lane];
              const int w = k && i + k >= stop ? 0 : room.weights[i + k];
              const float y[4] = {__uint_as_float(four.x << 16), __uint_as_float(four.x & ~65535u), __uint_as_float(four.y << 16), __uint_as_float(four.y & ~65535u)};
              UNROLL for (int j = 0; j < 4; j++) eight[j] += (i64)w * __float2int_rz(SECONDS ? (y[j] - truncf(y[j])) * (1u << SECOND) : y[j]);
            }
          }
          i = stop;
          UNROLL for (int j = 0; j < 4; j++) at[t][j] += u32(eight[j]), at[t + 2][j] += eight[j] >> 32;
        }
      }
      return __syncwarp(), wanted;
    }

    template <int N> DEVICE exact::Words<N> sum(int i) const {
      exact::Words<N> out;
      i64 carry = 0;
      UNROLL for (int l = 0; l < N; l++) {
        const i64 even = 2 * l < PLACES ? at[2 * l % PLACES][i] : 0, odd = 2 * l + 1 < PLACES ? at[(2 * l + 1) % PLACES][i] : 0;
        carry += even + (odd & 65535) * 65536, out.w[l] = carry, carry = (carry >> 32) + (odd >> 16);
      }
      return out;
    }
  };

  // Over the four warps of a block, lane by lane.
  template <class T> static DEVICE T overWarps(T x, Room *rooms, auto join) {
    static_assert(32 * sizeof(T) <= sizeof(Room));
    __syncthreads(), ((T *)&rooms[threadIdx.x / 32])[threadIdx.x % 32] = x, __syncthreads();
    auto of = [&](int warp) { return ((T *)&rooms[warp])[threadIdx.x % 32]; };
    return x = join(join(of(0), of(1)), join(of(2), of(3))), __syncthreads(), x;
  }

  // The usual row has at most MANY terms, all within SWEEP places from BELOW under its window's unit. Returns false for others.
  // The sums count 2^unit of the least weight's unit.
  static constexpr int MANY = FEW, BELOW = BYTES < 7 ? 48 : 32;
  DEVICE bool usual(int row, bool safe, Room &room, int &reference, exact::Words<6> &total, exact::Words<6> (&sums)[4], int &unit) const {
    using exact::Words, exact::wordsOf;
    constexpr int UNIT = 8 * BYTES - 12;
    const int lane = threadIdx.x % 32, window = int(this->windows[row] - ZERO) >> CELL;
    Places places{v, room};
    UNROLL for (int l = 0; l < this->LIMBS; l++) {
      const longlong2 *limbs = (const longlong2 *)(this->limbs + (i64(row) * this->LIMBS + l) * HEAD + 4 * lane);
      const longlong2 x = __ldcs(limbs), y = __ldcs(limbs + 1);
      places.at[BELOW / 16 + l][0] = x.x, places.at[BELOW / 16 + l][1] = x.y, places.at[BELOW / 16 + l][2] = y.x, places.at[BELOW / 16 + l][3] = y.y;
    }
    if (this->carried[row]) {
      UNROLL for (int i = 0; i < 4 * (BYTES / 2); i++) places.at[BELOW / 16 + i / 4 + 3][i % 4] += this->carries[(i64(row) * this->LIMBS + i / 4) * HEAD + 4 * lane + i % 4];
    }
    u128 inWindow;
    u32 end, lowest = BELOW + UNIT + 1 - this->WINDOW;
    if (!bring(row, safe, end, inWindow) || __shfl_sync(~0u, end, 7) > MANY) return false;
    Words<5> all = wordsOf<5>(inWindow) << BELOW;
    bool whole = true, odd = false;
    forListed(row, end, [&](bool listed, u32 key, int down, u32 m) {
      const u32 place = BELOW + UNIT - down;
      whole &= !listed || place < SWEEP, odd |= key >= ODD;
      if (places.template add<false>(listed, key, m, place)) all = all + (wordsOf<5>(m) << place), lowest = min(lowest, place);
    });
    if (__any_sync(~0u, odd)) {
      forListed(row, end, [&](bool, u32 key, int down, u32 m) {
        if (!__any_sync(~0u, key >= ODD)) return;
        whole &= places.template add<true>(key >= ODD, key, m, BELOW + UNIT - down - SECOND) == key >= ODD && !(key >= ODD && bitOf(worse, key));
      });
    }
    const Words<5> sum = overLanes(all);
    reference = ((sum - wordsOf<5>(1)).length() + DEAD - 1 - FULL - BELOW - UNIT - window + 7) >> 3;
    unit = DEAD - 1 - 8 * reference - window - BELOW - UNIT;
    if (!__all_sync(~0u, whole && unit + int(lowest) >= 8)) return false;  // Dead keys, or nearly dead ones
    total = unit < 0 ? sum.template resized<6>() >> -unit : sum.template resized<6>() << unit;
    UNROLL for (int i = 0; i < 4; i++) sums[i] = places.template sum<6>(i);
    return true;
  }

  // Any row, by a block.
  DEVICE Weighed operator()(int row, bool safe, Room *rooms, const Whole &keys = {}) const {
    auto plus = [](auto a, auto b) { return a + b; };
    using exact::Words, exact::wordsOf;
    constexpr int UNIT = 8 * BYTES - 12, LIVE = Group<BYTES>::LIVE;
    const int lane = threadIdx.x % 32, window = int((keys.cells ? keys.window : this->windows[row]) - ZERO) >> CELL;
    Weighed out{0, wordsOf<6>(0), {}, 0, false};
    u128 inWindow = 0;
    u32 end = 0;
    bool whole = true;
    if (!keys.cells && !bring(row, safe, end, inWindow)) return out;
    const bool first = threadIdx.x < 32 && !keys.cells;
    inWindow *= first;

    // The reference is the least under which the total is at most 2^FULL. Keys that are dead there rarely matter for that.
    Words<WIDE> all = wordsOf<WIDE>(inWindow) << LIVE - UNIT;
    int deepest = 0;
    forListed<4>(row, end, [&](bool listed, u32, int down, u32 m) {
      whole &= !listed || LIVE - down < 32 * WIDE - 40;
      if (listed) all = all + (wordsOf<WIDE>(m) << LIVE - down), deepest = max(deepest, down);
    }, keys);
    all = overLanes(overWarps(all, rooms, plus)) - wordsOf<WIDE>(1);
    deepest = __reduce_max_sync(~0u, overWarps(deepest, rooms, [](int a, int b) { return max(a, b); }));
    const int length = all.length(), over = length - FULL + DEAD - 1 - LIVE - window;
    out.reference = (over + 7) >> 3;
    const int top = DEAD - 1 - 8 * out.reference - window;  // the exponent of a weight in the window's first octave
    const bool close = (over & 7) == 1 && (all - (wordsOf<WIDE>(1) << length - 1)).length() <= LIVE - top + 40 && deepest + 8 > top;
    if (!__syncthreads_and(whole) || close || top - this->WINDOW + 1 < 0) return out;

    const i64 *limbs = this->limbs + (i64)row * this->LIMBS * HEAD + 4 * lane;
    const int up = max(top - UNIT, 0), down = max(UNIT - top, 0);
    out.total = wordsOf<6>(inWindow >> down) << up;
    UNROLL for (int i = 0; i < 4; i++) {
      i128 sum = 0;
      UNROLL for (int l = 0; l < this->LIMBS && first; l++) sum += (i128)limbs[l * HEAD + i] * (1ll << 16 * l);
      UNROLL for (int l = 0; l < BYTES / 2 && first && this->carried[row]; l++) sum += (i128)this->carries[limbs - this->limbs + l * HEAD + i] << 16 * l + 48;
      out.sums[i] = wordsOf<7>(sum >> down) << up;
    }

#pragma unroll 1
    for (int base = DEAD - SWEEP; base == DEAD - SWEEP || base + SWEEP > max(top - deepest - SECOND, 0); base -= SWEEP) {
      Places places{v, rooms[threadIdx.x / 32]};
      forListed<4>(row, end, [&](bool listed, u32 key, int down, u32 m) {
        const u32 exponent = top - down;
        if (listed && exponent + 8 < 8 && base == DEAD - SWEEP) out.revived += u64(m) << exponent + 8;
        const bool alive = listed && exponent < DEAD, odd = alive && key >= ODD;
        if (places.template add<false>(alive, key, m, exponent - base)) out.total = out.total + (wordsOf<6>(m) << exponent);
        if (__any_sync(~0u, odd)) places.template add<true>(odd, key, m, exponent - SECOND - base), whole &= !odd || (exponent >= SECOND && !bitOf(worse, key));
      }, keys);
      UNROLL for (int i = 0; i < 4; i++) {
        const Words<7> sum = places.template sum<7>(i);
        out.sums[i] = out.sums[i] + (base < 0 ? sum >> -base : sum << base);
      }
    }
    UNROLL for (int i = 0; i < 4; i++) out.sums[i] = overWarps(out.sums[i], rooms, plus);
    const Words<2> revived = overLanes(overWarps(wordsOf<2>(out.revived), rooms, plus));
    out.revived = revived.w[0] | (u64)revived.w[1] << 32, out.total = overLanes(overWarps(out.total, rooms, plus)), out.whole = __syncthreads_and(whole);
    return out;
  }
};

}  // namespace far
