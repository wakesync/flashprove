// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The experts' two products, and what leads to and from them.
#pragma once
#include "expert.cuh"
#include "neurons.h"

namespace super {
namespace {

constexpr int PICKS = 32;
constexpr int BAND = 64;  // The operand lies by bands of so many rows, by 128 neurons, and by their three unsigned bytes.

struct alignas(8) Row {
  u32 number;  // PICKS x the token + the pick
  i32 share;
};

// Bit j of word i becomes bit i of word j.
DEVICE void turnBits(u32 (&w)[32]) {
  UNROLL for (int i = 0; i < 8; i++) {
    u32 four[4] = {w[i], w[i + 8], w[i + 16], w[i + 24]};
    floats::turnBytes(four);
    UNROLL for (int k = 0; k < 4; k++) w[i + 8 * k] = four[k];
  }
  UNROLL for (int i = 0; i < 16; i++) floats::exchangeWithin<4>(w[i + (i & 12)], w[i + (i & 12) + 4]);
  UNROLL for (int i = 0; i < 16; i++) floats::exchangeWithin<2>(w[i + (i & 14)], w[i + (i & 14) + 2]);
  UNROLL for (int i = 0; i < 16; i++) floats::exchangeWithin<1>(w[2 * i], w[2 * i + 1]);
}

// A quad writes four runs of N words that follow one another, so that each store fills whole sectors of memory.
// Whole warps call these.
template <int N> DEVICE void storeRuns(uint4 *staged, void *out, const u32 (&w)[N], bool wanted) {
  const int lane = threadIdx.x % 32;
  if constexpr (N % 4) {
    UNROLL for (int i = 0; i < N; i++) ((u32 *)staged)[N * lane + i] = w[i];
    __syncwarp();
    UNROLL for (int i = 0; i < N; i += 4) {
      if (wanted && i + lane % 4 < N) __stcs((uint4 *)out + i + lane % 4, staged[lane / 4 * N + i + lane % 4]);
    }
    __syncwarp();
  } else {
    auto piece = [&](int i) -> uint4 & { return staged[i ^ (i >> 3 & 7)]; };
    UNROLL for (int i = 0; i < N; i += 4) piece(N / 4 * lane + i / 4) = make_uint4(w[i], w[i + 1], w[i + 2], w[i + 3]);
    __syncwarp();
    UNROLL for (int i = 0; i < N; i += 4) {
      if (wanted) __stcs((uint4 *)out + i + lane % 4, piece(lane / 4 * N + i + lane % 4));
    }
    __syncwarp();
  }
}

DEVICE void storeSectors(void *out, const u32 (&w)[8], bool wanted) {
  const int odd = threadIdx.x % 2;
  uint4 first, second, *p = (uint4 *)out + (threadIdx.x & 2) * 2 + odd;
  UNROLL for (int i = 0; i < 4; i++) {
    const u32 other = __shfl_xor_sync(~0u, odd ? w[i] : w[i + 4], 1);
    (&first.x)[i] = odd ? other : w[i], (&second.x)[i] = odd ? w[i + 4] : other;
  }
  if (wanted) p[0] = first, p[2] = second;
}

// Rows times up lines. The lines are read in an order that gives a thread 32 consecutive ones.
template <Rectifier R, bool IS_ROUTED, int TEAMS, bool LAYS = true> struct Up : Quads<TEAMS> {
  using Q = Quads<TEAMS>;
  static constexpr int SIDE = 0, ROWS = 4 * Q::QUADS;
  static constexpr int LOW = R.top - R.coarse, HELD = R.top < R.total, PLANES = IS_ROUTED ? R.total : R.total + R.coarse + HELD, STAGING = LAYS * 1024 * PLANES;
  using ByteOfB = i8;
  using StridesOfA = cute::Stride<i64, _1, _0>;
  using StridesOfB = cute::Stride<cute::Stride<cute::Stride<i64, i64>, i64>, _1, i64>;
  using TileShape = Shape<cute::Int<128 * TEAMS>, Shape<Shape<_2, _4>, cute::_16>, _128>;

  int all, lines;  // rows and lines
  u32 *table;
  u8 *operand;
  const u8 *grades;
  const Row *rows;
  int picks;
  u32 *signs;  // Routed neurons are a gadgets.Mirror.

  static DEVICE int rowOf(int thread, int k) { return Q::row(thread / 4, k); }

  DEVICE void operator()(auto where, const auto &sums, int thread) const {
    __shared__ uint4 room[8][8 * PLANES];
    uint4 *staged = room[threadIdx.x / 32 % 8], grade[2];
    const int first = ROWS * get<0>(where), line = 128 * get<1, 0, 1>(where), count = get<1, 1>(where) ? 0 : all - first;
    u32 own = 0;  // Each thread of a quad looks up one of its rows.
    if (const int row = rowOf(thread, thread % 4); row < count) own = IS_ROUTED ? rows[first + row].number : first + row;
    if constexpr (IS_ROUTED) {
      UNROLL for (int i = 0; i < 2; i++) grade[i] = __ldg((const uint4 *)(grades + line) + thread % 4 * 2 + i);
      own = own / PICKS * picks + own % PICKS;
    }
    UNROLL for (int k = 0; k < 4; k++) {
      const int row = rowOf(thread, k);
      u32 sorted = first + row, a[32], bytes[3][8];
      UNROLL for (int word = 0; word < 8; word++) {
        u32 h[4];
        UNROLL for (int i = 4 * word; i < 4 * word + 4; i++) {
          a[i] = Q::template sum<32>(sums, k, i) + (1 << (LOW - 1)) + (1 << (LOW - R.fine - 1));
          const u32 slope = __vimin_s32_relu((i32)a[i] >> LOW, (1 << R.coarse) - 1);
          h[i % 4] = slope * (((slope - 1) << (R.fine - 1)) + (a[i] << (32 - LOW) >> (32 - R.fine)));
          if (IS_ROUTED) h[i % 4] *= __byte_perm((&grade[word / 4].x)[word % 4], 0, 0x4440 + i % 4);
        }
        floats::turnBytes(h);
        UNROLL for (int d = 0; d < 3; d++) bytes[d][word] = h[d];
      }
      u8 *out = operand + ((i64)(sorted / BAND) * lines + line) * 3 * BAND + sorted % BAND * 128;
      UNROLL for (int d = 0; d < 3; d++) storeSectors(out + d * BAND * 128, bytes[d], row < count);
      if (!LAYS) continue;

      turnBits(a);
      u32 planes[PLANES], positive = ~a[R.total], held = 0, borrow = 0;
      const u64 slot = ((u64)__shfl_sync(~0u, own, k, 4) * lines + line) / 32;
      if constexpr (IS_ROUTED) {
        UNROLL for (int i = 0; i < PLANES; i++) planes[i] = a[i] ^ borrow, borrow |= i < LOW ? 0 : a[i] & ~positive;
        if (row < count) signs[slot + thread % 4] = ~positive;
      } else {
        UNROLL for (int i = R.top; i < R.total; i++) planes[PLANES - 1] = held |= a[i] & positive;
        UNROLL for (int i = 0; i < R.top; i++) planes[i] = i < LOW ? a[i] : (a[i] & positive) | held;
        UNROLL for (int i = LOW; i < R.total; i++) {
          const u32 plus = i < R.top ? planes[i] : 0;
          planes[i + R.coarse] = plus ^ a[i] ^ borrow, borrow = (~plus & (a[i] | borrow)) | (a[i] & borrow);
        }
      }
      storeRuns(staged, table + slot * PLANES, planes, row < count);
    }
  }

  void run(Card &c, const i8 *x, const i8 *w, i64 length) const {
    const auto shape = make_tuple(all, make_tuple(make_tuple(2, lines / 32), 16), (int)length, 1);
    const StridesOfB strides{make_tuple(make_tuple(length, 32 * length), 2 * length), _1{}, lines * length};
    OfExpert<Up>::run(c, shape, {x, {length, _1{}, _0{}}, w, strides}, IS_ROUTED ? 1 : 4, *this);
  }
};

// A block copies a token's row of so many pieces.
__global__ void gather(const Row *rows, const uint4 *in, uint4 *out, int pieces) {
  for (int i = threadIdx.x; i < pieces; i += blockDim.x) out[blockIdx.x * pieces + i] = __ldg(in + rows[blockIdx.x].number / PICKS * pieces + i);
}

// Down lines times the operand. Routed sums are added to their token's total under their shares.
template <bool IS_ROUTED, int TEAMS> struct Down : Quads<TEAMS> {
  using Q = Quads<TEAMS>;
  static constexpr int SIDE = 1, STAGING = 0;
  using ByteOfB = u8;
  using StridesOfA = cute::Stride<i64, cute::Stride<_1, i64>, i64>;
  using StridesOfB = cute::Stride<cute::Stride<i64, i64>, cute::Stride<_1, i64>, _0>;
  using TileShape = Shape<cute::Int<128 * TEAMS>, Shape<cute::Int<3 * BAND>>, Shape<_128>>;

  int all, lines;
  std::conditional_t<IS_ROUTED, i64 *, SharedExpert::Sums> out;
  const Row *rows;

  DEVICE void operator()(auto where, const auto &sums, int thread) const {
    const int first = BAND * get<1, 1>(where), count = all - first;
    Row own[2] = {};  // A warp reads each row once.
    UNROLL for (int i = 0; i < 2; i++) {
      if (const int row = thread % 32 * 2 + i; IS_ROUTED && row < count) own[i] = rows[first + row];
    }
    UNROLL for (int i = 0; i < BAND / 4; i++) {
      const int lane = i / 2 * 4 + thread % 4, row = 2 * lane + i % 2;
      const i64 token = IS_ROUTED ? __shfl_sync(~0u, own[i % 2].number, lane) / PICKS : first + row;
      const i32 share = IS_ROUTED ? __shfl_sync(~0u, own[i % 2].share, lane) : 1;
      UNROLL for (int k = 0; k < 4; k++) {
        const int line = 4 * Q::QUADS * get<0>(where) + Q::row(thread / 4, k);
        i64 total = 0, at = token * lines + line;
        UNROLL for (int d = 0; d < 3; d++) total += (i64)Q::template sum<3 * BAND / 4>(sums, k, BAND / 4 * d + i) * (1 << 8 * d);
        if (row >= count || line >= lines) continue;
        if constexpr (IS_ROUTED) {
          atomicAdd((unsigned long long *)out + at, total * share);
        } else {
          out.low[at] = total, out.high[at] = total >> 32;
        }
      }
    }
    __syncwarp();
  }

  void run(Card &c, const u8 *operand, const i8 *w, i64 length) const {
    const auto shape = make_tuple(lines, make_tuple(3 * BAND, (int)ceilDiv(all, BAND)), make_tuple(128, (int)length / 128), 1);
    const StridesOfA ofLines{length, make_tuple(_1{}, (i64)128), lines * length};
    const StridesOfB ofRows{make_tuple((i64)128, 3 * BAND * length), make_tuple(_1{}, (i64)3 * BAND * 128), _0{}};
    OfExpert<Down>::run(c, shape, {w, ofLines, operand, ofRows}, IS_ROUTED ? 1 : 2, *this);
  }
};

template <Clamp C> __global__ void layTotals(const i64 *totals, u32 quarter, Table<planes(C)> table, Digits<C.bits> out) {
  constexpr Braid B = BRAID;
  const u32 at = 4 * (blockIdx.x * blockDim.x + threadIdx.x), t = at / quarter % 4;
  const i64 *first = totals + at / quarter / 4 * 5 * quarter + at % quarter, spare = t == 0 ? B.spare[0] : t == 1 ? B.spare[1] : t == 2 ? B.spare[2] : B.spare[3];
  i32 values[4];
  Bits<planes(C)> entries[4];
  UNROLL for (int i = 0; i < 4; i += 2) {
    auto strand = [&](int k) { return k < 0 ? longlong2{} : __ldg((const longlong2 *)(first + k * quarter + i)); };
    const longlong2 own = strand(t), before = strand(t - 1), last = strand(4);
    entries[i] = clamped<C>(4 * own.x + before.x + spare * last.x, values[i]);
    entries[i + 1] = clamped<C>(4 * own.y + before.y + spare * last.y, values[i + 1]);
  }
  if (table.p) table.store(at, entries);
  out.store(at, values);
}

}  // namespace
}  // namespace super
