// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The gadgets of gadgets.py that several blocks use. Each returns an entry's planes and leaves its result in "out".
#pragma once
#include "../shared/planes.cuh"
#include "format.h"

namespace super {

using floats::Bits, floats::Digits, floats::field, floats::Int, floats::markers, floats::Unsigned;

// Where requests start. Spans are counted through all slots.
struct Starts {
  const u32 *layout;  // null if requests don't share slots
  int spans;

  Starts() = default;
  Starts(Card &c, const Json &bufs) : layout(bufs.has("layout") ? c.at<u32>(bufs["layout"]) : nullptr), spans(c.config()["positions"].num() / 32) {}

  DEVICE int first(int span) const { return layout ? __ldg(layout + span) : 0; }  // within the slot
  DEVICE bool at(int span) const { return first(span) == span % spans; }
};

// Requests of several slots (functions/menu/scan_far.py). A group's place then holds the two slots of one card, under the
// weights of this card's group. These chunks are numbered through all requests.
struct Far {
  int chunks, card;  // of a request, or 0

  Far() = default;
  Far(Card &c, const Json &j) : chunks(j["args"]["far"]["chunks"].num()), card(c.id) { REQUIRE(!(chunks & (chunks - 1))); }

  HD int number(int group, int slot) const {
    const int early = group & (chunks / 2 - 1);
    return 2 * (group - early) + (slot ? chunks - 1 - early : early);
  }
  HD int slot(int number) const { return (number & (chunks - 1)) >= chunks / 2; }
  HD int group(int number) const {
    const int own = number & (chunks - 1);
    return (number - own) / 2 + (slot(number) ? chunks - 1 - own : own);
  }
  // The place of entry i in a list of weights with so many a group, which is a power of two.
  HD int own(int i, int each) const { return chunks ? card * each + (i & (each - 1)) : i; }
};

// The settings "lower" and "scan" of a class, for all tokens of requests of several slots.
constexpr int LOWER = 8;  // Decays and weights go so many octaves further down,
constexpr int FINER = 4;  // and the scan's weights and sums have so many more bits.

// Calls use with 0 or FINER, as a type.
auto byScan(const Json &j, auto use) {
  const i64 finer = j["args"]["far"]["scan"].num();
  REQUIRE(finer == 0 || finer == FINER);
  return finer ? use(std::integral_constant<int, FINER>()) : use(std::integral_constant<int, 0>());
}

// Calls use with the bits of a position, as a type.
template <int MOST = VERY_LONGEST, int BITS = ceilLog2(LONGEST)> auto byLength(Card &c, auto use, i64 least = 0) {
  if constexpr (1 << BITS < MOST) {
    if (std::max({c.config()["positions"].num(), LONGEST + c.config()["long"].num(), least}) > 1 << BITS) return byLength<MOST, BITS + 1>(c, use, least);
  }
  return use(std::integral_constant<int, BITS>());
}

// A table whose entries have N planes, and then the few zeros that the rules add. Whole warps store, with 32 entries in
// consecutive threads. "at" numbers the thread's first entry, and FIRST is the plane at which a part of an entry begins.
template <int N> struct Table {
  u32 *p;
  int width;

  Table() = default;
  Table(Card &c, const Json &name, i64 entries) : p(nullptr), width(0) {
    if (name.type == Json::Null) return;  // A late call may lack any role that it writes.
    p = c.at<u32>(name), width = c.buffer(name).n / (entries / 32);
    REQUIRE(c.buffer(name).n == entries / 32 * width && width >= N && width <= roundUp(N, 4));
  }

  template <int FIRST = 0, int M> DEVICE void store(i64 at, const Bits<M> (&entries)[4], bool wanted = true) const {
    static_assert(FIRST % 4 == 0 && FIRST + M <= N && (M % 4 == 0 || FIRST + M == N));
    using floats::exchange, floats::exchangeWithin;
    const int row = 4 * (threadIdx.x & 7), end = M % 4 ? width - FIRST : M;
    u32 *out = p + (at >> 5) * (N % 4 ? width : N) + FIRST + row;
    UNROLL for (int k = 0; k < Bits<M>::WORDS; k++) {
      u32 w[4];
      UNROLL for (int i = 0; i < 4; i++) w[i] = entries[i].w[k];
      exchangeWithin<1>(w[0], w[1]), exchangeWithin<1>(w[2], w[3]);
      exchangeWithin<2>(w[0], w[2]), exchangeWithin<2>(w[1], w[3]);
      UNROLL for (int i = 0; i < 4; i++) w[i] = exchange<16>(exchange<8>(exchange<4>(w[i], 1), 2), 4);
      constexpr int AT_ONCE = N % 2 ? 1 : N % 4 ? 2 : 4;
      UNROLL for (int i = 0; i < 4; i += AT_ONCE) {
        if (!wanted || 32 * k + row + i >= end) continue;
        if (AT_ONCE == 4) *(uint4 *)(out + 32 * k) = make_uint4(w[0], w[1], w[2], w[3]);
        if (AT_ONCE == 2) *(uint2 *)(out + 32 * k + i) = make_uint2(w[i], w[i | 1]);
        if (AT_ONCE == 1) out[32 * k + i] = w[i];
      }
    }
  }

  DEVICE void store(i64 at, const Bits<N> &entry) const {
    using floats::exchange;
    const int row = threadIdx.x & 31;
    UNROLL for (int k = 0; k < entry.WORDS; k++) {
      u32 w = exchange<16>(exchange<8>(exchange<4>(exchange<2>(exchange<1>(entry.w[k], 1), 2), 4), 8), 16);
      if (32 * k + row < width) p[(at >> 5) * width + 32 * k + row] = w;
    }
  }
};

template <int BITS> Digits<BITS> optional(Card &c, const Json &bufs, const char *role) {
  return bufs.has(role) ? Digits<BITS>(c, bufs[role]) : Digits<BITS>(nullptr, 0);
}

template <Round R, class T> DEVICE Bits<R.total + 1> rounded(Int<R.total + 1> a, T &out) {
  constexpr Int<R.total + 1> ONE = 1;
  a += ONE << (R.cut - 1);
  out = a >> R.cut;
  return field<R.total + 1>(a + (ONE << R.total));
}

template <int CUT, class A, class T> DEVICE Bits<CUT> shifted(A a, T &out) {
  a += A(1) << CUT >> 1;
  out = a >> CUT;
  return field<CUT>(a);
}

template <int QUOTIENT, int DIVISOR, class N> DEVICE Bits<QUOTIENT + 2 * DIVISOR> divided(N n, u64 d, u64 &out) {
  out = n / d;
  u64 rest = (u64)n - out * d;
  return field<QUOTIENT>(out) + field<DIVISOR>(rest) + field<DIVISOR>(d - 1 - rest);
}

constexpr int planes(Clamp c) { return c.total + 2; }

template <Clamp C> DEVICE Bits<planes(C)> clamped(i128 a, i32 &out) {
  constexpr int LOW = C.cut + C.bits - 1;
  a += (i128)1 << (C.cut - 1);
  i32 top = a >> LOW, held = max(-2, min(top, 1));
  out = (held << (C.bits - 1)) + ((i32)(a >> C.cut) & ((1 << (C.bits - 1)) - 1));
  return field<LOW>(a) + field<2>(held + 2) + field<C.total - LOW>(top - held - (held < 0));
}

// Leaves the code, less its middle.
template <Box B> DEVICE Bits<B.held + B.excess> boxed(i32 a, i32 &out) {
  constexpr int LOW = B.bits - B.held;
  const i32 top = (a + B.middle) >> LOW, held = max(0, min(top, (1 << B.held) - 1));
  out = a - ((top - held) << LOW);
  return field<B.held>(held) + field<B.excess>(top - held - 1 + (held >> (B.held - 1)));
}

template <Curve C> struct Straight {
  static constexpr int PLANES = C.total + C.pieces - 1;
  const i64 *starts, *slopes, *constants;

  Straight(Card &c, const char *name) {
    auto column = [&](const char *key) { return c.constant(c.config()["curves"][name][key].nums()); };
    starts = column("starts"), slopes = column("slopes"), constants = column("constants");
  }

  DEVICE Bits<PLANES> lay(i64 a, i64 &out) const {
    int piece = 0;
    UNROLL for (int step = 1 << (ceilLog2(C.pieces) - 1); step; step /= 2) {
      int next = min(piece + step, C.pieces - 1);
      piece = a >= starts[next] ? next : piece;
    }
    i64 offset = a - starts[piece];
    out = slopes[piece] * (offset >> (C.point - CURVE_GRID)) + constants[piece];
    out += (slopes[piece] >> C.closer) * (offset >> (C.point - CURVE_GRID - C.closer) & ((1 << C.closer) - 1));
    return field<C.total>(offset) + markers<C.pieces - 1>(piece);
  }
};

// A cut's row words. A whole warp lays those of 32 tokens.
template <Cut C> struct CutWords {
  static constexpr int ROOM = C.top + 14 + ceilLog2(C.grain);
  Table<C.cap + 1 + C.top + 2 * ROOM> root;
  Table<3 * C.top + 1> factors;
  u64 grain;
  double perGrain;

  CutWords(Card &c, const Json &bufs, i64 rows, i64 length)
      : root(c, bufs["root"], rows), factors(c, bufs["factor"], rows), grain(C.grain * length), perGrain(1.0 / grain) {}

  DEVICE u128 bound(u64 d) const { return (u128)d * d * grain; }

  DEVICE u64 least(u128 squares) const {
    u64 d = sqrt(((double)(u64)(squares >> 64) * 0x1p64 + (double)(u64)squares) * perGrain);
    d += bound(d) <= squares;
    return d + (bound(d) <= squares);
  }

  // Returns the factor, and leaves the step as the next block reads it.
  DEVICE u64 lay(i64 at, u128 squares, u64 &step) const {
    u64 d = least(squares), factor;
    step = min(d, (u64(2) << C.cap) - 1);
    if (root.p) root.store(at, field<C.cap + 1>(step) + field<C.top>(d - step) + field<ROOM>(bound(d) - 1 - squares) + field<ROOM>(squares - bound(d - 1)));
    if (factors.p) factors.store(at, divided<C.top + 1, C.top>(1ull << C.top, d, factor));
    return factor;
  }
};

DEVICE u128 warpTotal(u128 v) {
  for (int across = 16; across; across /= 2) {
    v += (u128)__shfl_xor_sync(~0u, (u64)(v >> 64), across) << 64 | __shfl_xor_sync(~0u, (u64)v, across);
  }
  return v;
}

// One entry of an int buffer.
template <int BITS> DEVICE void put(const Digits<BITS> &out, i64 at, Int<BITS> v) {
  using D = Digits<BITS>;
  typename D::Bytes bytes = (v + D::BIAS) ^ D::BIAS;
  UNROLL for (int d = 0; d < D::COUNT; d++) out.p[d * out.n + at] = bytes >> 8 * d;
}

}  // namespace super
