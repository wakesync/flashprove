// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// silu, and a token's part of the convolutions.
#pragma once
#include <numeric>

#include "gadgets.cuh"

namespace super {
namespace {

template <Silu S> struct SiluCurve {
  static constexpr int PLANES = S.total + S.marks + 2 + S.shift;
  struct alignas(16) Piece {
    i32 start, code, slope, zero;  // A long code goes on above the slope's byte.
  };
  const Piece *pieces;  // one for each multiple of 2^grid
  u32 grid, last;
  i32 most;
  Digits<7> slopes;
  Digits<S.held + 1> levers;
  Digits<23> results;

  SiluCurve(Card &c, const Json &j) : slopes(optional<7>(c, j["bufs"], "slope")), levers(optional<S.held + 1>(c, j["bufs"], "lever")), results(optional<23>(c, j["bufs"], "silu")) {
    const Json &curve = c.config()["curves"][j["args"]["curve"].str()];
    const std::vector<i64> starts = curve["starts"].nums();
    std::vector<Piece> all;
    grid = __builtin_ctz(std::reduce(starts.begin(), starts.end(), i64(0), std::bit_or()));
    for (size_t i = 0; i < starts.size(); i++) {
      auto number = [&](const char *key) { return (i32)curve[key][i].num(); };
      all.resize(starts[i] >> grid, i ? all.back() : Piece{});
      all.push_back({number("starts"), number("codes"), number("slopes") | i32(curve["codes"][i].num() >> 32 << 8), number("zeros")});
    }
    pieces = c.constant(all), last = all.size() - 1, most = starts.back() + (1 << S.held);
    if (results.p) c.attached<EntryRange>(j["bufs"]["silu"]).bits = S.held + S.slope - S.shift + 1;
  }

  bool wanted() const { return slopes.p || levers.p || results.p; }

  template <bool STORES, class A> DEVICE void lay(i64 at, const A (&a)[4], Bits<PLANES> (&planes)[4], i32 (&out)[4], i32 *products = nullptr) const {
    i32 slope[4], lever[4];
    UNROLL for (int i = 0; i < 4; i++) {
      const i32 cut = a[i] >> S.cut, sign = cut >> 31, one = sign | 1;
      int4 p = __ldg((const int4 *)pieces + min((u32)(cut ^ sign) >> grid, last));
      const int past = cut >= most, upper = S.marks > 32 ? p.z >> 8 : 0;
      p.z -= upper << 8;
      const auto [start, code, steep, zero] = past ? int4{most, p.y, -(1 << (S.slope - 1)), 2 * most} : p;
      const i32 u = start + (((cut ^ sign) - start) & ((1 << S.held) - 1)), under = ((i32)(a[i] >> (S.cut - S.slope)) ^ sign) & ((1 << S.slope) - 1);
      slope[i] = one * steep, lever[i] = one * (u - zero);
      if (products) products[i] = steep * (u - zero);
      planes[i] = field<S.total>(a[i] - ((A)(one * start) << S.cut)) + field<S.marks + 1>(((i64)upper << 32 | (u32)code) ^ sign) + field<1>(past) +
                  shifted<S.shift>(steep * (u - zero) + one * ((u << (S.slope - 1)) + (under + 1) / 2), out[i]);
    }
    if (STORES && slopes.p) slopes.store(at, slope);
    if (STORES && levers.p) levers.store(at, lever);
    if (STORES && results.p) results.store(at, out);
  }
};

// A product of two 32-bit factors.
DEVICE i64 addProduct(i64 sum, i32 a, i32 b) {
  i64 out;
  asm("mad.wide.s32 %0, %1, %2, %3;" : "=l"(out) : "r"(a), "r"(b), "l"(sum));
  return out;
}

template <Silu S, int SHIFT> struct Conv {
  static constexpr int PLANES = SiluCurve<S>::PLANES, TOKENS = 32;
  static constexpr int CHOICES = 4 * (STATE_SHIFT - 3), ROOM = 2 * ceilLog2((STATE_LENGTH << C_FINER << STATE_SHIFT) / 9);
  Digits<23> sums, biases;
  Digits<15> taps;
  Starts starts;
  Far far;
  SiluCurve<S> silu;
  Table<PLANES + SHIFT> table;
  Digits<SHIFT ? 15 : 23> note;
  Digits<15> shifted;  // The rest is only for B and C.
  Table<CHOICES - 1 + 2 * ROOM> words;
  u32 *exponents;
  const i64 *limits, *factors, *octaves;

  Conv(Card &c, const Json &j, const Json &b)
      : sums(c, b["sums"]), biases(c, b["bias"]), taps(c, b["taps"]), starts(c, b), far(c, j), silu(c, j),
        table(c, b["table"], sums.n), note(optional<SHIFT ? 15 : 23>(c, b, "note")), shifted(optional<15>(c, b, "shifted")),
        words(c, b["words"], sums.n / STATES), exponents(b.has("exponents") ? c.at<u32>(b["exponents"]) : nullptr) {
    auto column = [&](int i) { return c.constant(c.config()["curves"]["shorter"][i].nums()); };
    limits = column(0), factors = column(1), octaves = column(2);
    REQUIRE(biases.n % 128 == 0);
  }

  // A warp has one token's 128 lines, and two of the limits in each lane. Returns the choice of B's or C's factor.
  template <bool STORES> DEVICE int lay(i64 at, const i64 (&a)[4], const u64 (&bars)[2], int side, u64 &squares) const {
    i32 v[4];
    int choice = 0;
    Bits<PLANES> planes[4];
    squares = 0;
    silu.template lay<STORES>(at, a, planes, v);
    if constexpr (SHIFT == 0) {
      if (STORES && table.p) table.store(at, planes);
    } else {
      UNROLL for (int i = 0; i < 4; i++) squares += (i64)v[i] * v[i];
      squares = ((u64)__reduce_add_sync(~0u, (u32)(squares >> 24)) << 24) + __reduce_add_sync(~0u, (u32)squares % (1 << 24));
      squares <<= 2 * C_FINER * (1 - side);
      choice = __popc(__ballot_sync(~0u, squares >= bars[0])) + __popc(__ballot_sync(~0u, squares >= bars[1]));
      const int factor = factors[choice];
      Bits<PLANES + SHIFT> all[4];
      UNROLL for (int i = 0; i < 4; i++) all[i] = planes[i] + super::shifted<SHIFT>(v[i] * factor, v[i]);
      if (STORES && table.p) table.store(at, all);
      if (STORES && shifted.p) shifted.store(at, v);
    }
    if (note.p) note.store(at, v);
    return choice;
  }
};

}  // namespace
}  // namespace super
