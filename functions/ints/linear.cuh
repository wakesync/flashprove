// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Rows of bytes times lines of byte weights: a CUTLASS product whose epilogue hands the exact sums to a functor.
#pragma once
#include "contract.cuh"
#include "sixteen.cuh"

namespace ints {

// Of 32 tokens and 128 lines, a thread gets the sums of two lines for eight tokens. A turn through shared memory gives
// it 16 consecutive lines of one token instead, a digit at a time. All threads of the epilogue take part.
struct Turn {
  static constexpr int MOST = 9;
  uint4 (*shared)[32][8];
  u32 thread;
  int token, line;  // after the turn
  bool live;

  DEVICE u32 before(int d) const { return __cvta_generic_to_shared(&shared[d][thread % 32][thread / 32 ^ thread % 8]); }
  DEVICE uint4 &after(int d) const { return shared[d][thread / 8][(thread ^ thread / 8) % 8]; }

  template <int N> DEVICE void forth(uint4 (&digits)[N]) const {
    meetInEpilogue();
    UNROLL for (int d = 0; d < N; d++) {
      asm volatile("stmatrix.sync.aligned.m8n8.x4.trans.shared.b16 [%0], {%1, %2, %3, %4};"
                   :: "r"(before(d)), "r"(digits[d].x), "r"(digits[d].y), "r"(digits[d].z), "r"(digits[d].w) : "memory");
    }
    meetInEpilogue();
    UNROLL for (int d = 0; d < N; d++) digits[d] = after(d);
  }

  template <int N> DEVICE void back(uint4 (&digits)[N]) const {
    meetInEpilogue();
    UNROLL for (int d = 0; d < N; d++) after(d) = digits[d];
    meetInEpilogue();
    UNROLL for (int d = 0; d < N; d++) {
      asm volatile("ldmatrix.sync.aligned.m8n8.x4.trans.shared.b16 {%0, %1, %2, %3}, [%4];"
                   : "=r"(digits[d].x), "=r"(digits[d].y), "=r"(digits[d].z), "=r"(digits[d].w) : "r"(before(d)) : "memory");
    }
  }
};

// A tile has 192 tokens and two halves of 128 lines, which follow each other or else come from two matrices.
// With a RADIX it has both digits of half as many tokens.
template <class Use> struct Linear {
  static constexpr int MATRICES = requires { Use::TWO_MATRICES; } ? 2 : 1, DIGITS = requires { requires Use::RADIX > 0; } ? 2 : 1, TOKENS = 192 / DIGITS;
  template <class One, class Two> using ByDigits = std::conditional_t<DIGITS == 1, One, tuple<One, Two>>;
  using Shape = tuple<tuple<int, int, int, int>, ByDigits<int, int>, int, int>;
  using Tile = tuple<tuple<_8, _2, Int<16 / MATRICES>, Int<MATRICES>>, ByDigits<Int<TOKENS>, _2>, _128>;
  using Cluster = tuple<_2, _1, _1>;
  using StrideA = tuple<tuple<i64, i64, i64, i64>, _1, _0>;
  using StrideB = tuple<ByDigits<i64, i64>, _1, _0>;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = void;

  struct Shared {
    uint4 digits[Turn::MOST][32][8];
  };
  struct Own {};

  Use use;
  int tokens;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread, Shared &shared, Own) const {
    if (get<0, 3>(tile)) return;  // A tile past the last lines looks like one of a further matrix.
    if constexpr (DIGITS == 2) {
      if (get<1, 1>(tile)) return;
    }
    const int first = 256 / MATRICES * get<0, 2>(tile);
    const auto each = use.tile(first, thread);
    UNROLL for (int round = 0; round < TOKENS / 32; round++) {
      i32 halves[2][16];
      UNROLL for (int i = 0; i < 32; i++) {
        const int at = i / 16 * 96 + 16 * round + i % 16 / 4 * 4 + i % 2 * 2 + i / 2 % 2;
        halves[i / 16][i % 16] = sums(at);
        if constexpr (DIGITS == 2) {
          halves[i / 16][i % 16] += Use::RADIX * (u32)sums(at + 48);
        }
      }
      int token = TOKENS * cute::front(get<1>(tile)) + 32 * round + thread / 8;
      each(halves, Turn{shared.digits, thread, token, int(first + thread % 8 * 16), token < tokens});
    }
  }
};

// Rows of x and lines of w have "length" entries and lie a pitch apart.
struct Operands {
  const i8 *x, *w;
  int tokens, lines, length;
  i64 pitch = length, second = 0;  // With TWO_MATRICES the other begins at w + second.
  i64 row = 0, digit = 0;          // With a RADIX these are x's strides.
};

// Calls use.tile(its first line, thread)(sums, turn) on 32 tokens at a time.
template <class Use> void linear(Card &c, Operands o, Use use) {
  constexpr int M = Linear<Use>::MATRICES;
  REQUIRE(o.lines % (M == 1 ? 16 : 128) == 0);
  const int swizzle = swizzleFor(ceilDiv(o.lines * M, 512), ceilDiv(o.tokens, Linear<Use>::TOKENS));
  if constexpr (Linear<Use>::DIGITS == 2) {
    REQUIRE(M == 2 && o.row && o.digit && (o.row | o.digit | o.pitch | o.second) % 16 == 0);
    Contraction<Linear<Use>>::prepare(c, {use, o.tokens}, {{8, 2, o.lines / 16, M}, {o.tokens, 2}, o.length, 1}, o.w,
                                      {{2 * o.pitch, o.pitch, 16 * o.pitch, o.second}, {}, {}}, o.x, {{o.row, o.digit}, {}, {}}, {swizzle, Raster::AlongN})();
  } else {
    Contraction<Linear<Use>>::prepare(c, {use, o.tokens}, {{8, 2, o.lines / 16, M}, o.tokens, o.length, 1}, o.w,
                                    {{2 * o.pitch, o.pitch, 16 * o.pitch, M == 1 ? o.pitch : o.second}, {}, {}}, o.x, {o.pitch, {}, {}}, {swizzle, Raster::AlongN})();
  }
}

DEVICE void toThreeDigits(const u32 (&w)[16], uint4 *out) {
  uint4 digits[4];
  toDigits(w, digits);
  UNROLL for (int d = 0; d < 3; d++) out[d] = digits[d];
}

DEVICE void toThreeDigits(const i32 (&v)[16], uint4 *out) {
  u32 w[16];
  UNROLL for (int i = 0; i < 16; i++) w[i] = v[i] + BIAS;
  toThreeDigits(w, out);
}

namespace {  // Each file has its own kernel.

struct StoreSums {
  i8 *out;
  i64 stride;  // of its three digits
  int lines;

  DEVICE StoreSums tile(int, u32) const { return *this; }
  DEVICE void operator()(const i32 (&sums)[2][16], const Turn &turn) const {
    uint4 digits[6];
    toThreeDigits(sums[0], digits), toThreeDigits(sums[1], digits + 3);
    turn.forth(digits);
    UNROLL for (int d = 0; d < 6; d++) {
      int line = turn.line + d / 3 * 128;
      if (turn.live && line < lines) __stcs((uint4 *)(out + d % 3 * stride + (i64)turn.token * lines + line), digits[d]);
    }
  }
};

}  // namespace
}  // namespace ints
