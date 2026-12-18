// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The logits of a few slots, if they fit 32 bits. A function with wider ones has a call of its own.
#include "../ints/contract.cuh"

namespace ints {
namespace {

// A tile has all digits of its rows and lines. Their products add up modulo 2^32.
template <int DIGITS> struct Logits {
  static constexpr int ROWS = 256 / DIGITS, LINES = 192 / DIGITS;
  using Shape = tuple<tuple<int, int>, tuple<int, int>, int, int>;
  using Tile = tuple<tuple<Int<ROWS>, Int<DIGITS>>, tuple<Int<LINES>, Int<DIGITS>>, _128>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64>, _1, _0>;
  using StrideB = StrideA;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = void;

  u32 *out;
  int rows, lines;
  i64 pitch;
  u32 gain;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    if (get<0, 1>(tile) || get<1, 1>(tile)) return;  // A tile past the end looks like one of further digits.
    UNROLL for (int r = 0; r < 4 / DIGITS; r++) {
      int row = ROWS * get<0, 0>(tile) + r / 2 * 128 + thread / 32 * 16 + r % 2 * 8 + thread / 4 % 8, first = LINES * get<1, 0>(tile) + thread % 4 * 2;
      UNROLL for (int line = 0; line < LINES; line += 8) {
        uint2 two{};
        UNROLL for (int d = 0; d < DIGITS * DIGITS; d++) {
          int at = (r / 2 + d / 2) * 96 + (d % 2 * LINES + line) / 2 + r % 2 * 2, shift = 8 * (d / 2 + d % 2);
          two.x += (u32)sums(at) << shift, two.y += (u32)sums(at + 1) << shift;
        }
        if (row < rows && first + line < lines) __stcs((uint2 *)(out + row * pitch + first + line), {gain * two.x, gain * two.y});
      }
    }
  }
};

template <int DIGITS> Step prepare(Card &c, const Json &args, const View &X, const View &W, u32 *out) {
  const i64 rows = args["rows"].num(), k = args["length"].num();
  const int m = args["slots"].num() * rows, n = roundUp(args["used"].num(), 32);
  return Contraction<Logits<DIGITS>>::prepare(c, {out, m, n, W.b->n / k, (u32)args["gain"].num(1)}, {{m, X.b->digits}, {n, W.b->digits}, (int)k, 1},
                                              (i8 *)X.p + args["first"].num() * rows * k, {{k, X.b->n}, {}, {}}, (i8 *)W.p, {{k, W.b->n}, {}, {}}, 
                                              {swizzleFor(ceilDiv(m, Logits<DIGITS>::ROWS), ceilDiv(n, 2 * Logits<DIGITS>::LINES)), Raster::AlongM});
}

}  // namespace

CALL(ends_logits) {
  const View X = c.view(j["bufs"]["X"]), W = c.view(j["bufs"]["weights"]);
  REQUIRE(X.b->digits <= 2 && W.b->digits <= 2 && j["args"]["width"].num() <= 32);
  return (X.b->digits * W.b->digits == 1 ? prepare<1> : prepare<2>)(c, j["args"], X, W, c.at<u32>(j["bufs"]["logits"]));
}

}  // namespace ints
