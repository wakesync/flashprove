// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The field G = GF(2)[T] / (T^127 + T^63 + 1): LONG.md section 1. It has F's interface.
#pragma once
#include <immintrin.h>

#include <concepts>

#include "../field.h"

struct G {
  u128 v = 0;
  G() = default;
  G(i128 x) : v(x & 1) {}  // the sum of x ones
  // The element with these bits, but for bit 127.
  static G reduce(u128 x) {
    G e;
    e.v = x << 1 >> 1;
    return e;
  }
  // The first of these that is neither 0 nor 1: either half of a string, and T.
  static G coin(u128 first, u128 second) { return reduce(first).v > 1 ? reduce(first) : reduce(reduce(second).v > 1 ? second : 2); }
};

template <>
constexpr bool in_g<G> = true;

inline u128 carryless(u64 a, u64 b) { return std::bit_cast<u128>(_mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0)); }

inline G operator+(G a, G b) { return G::reduce(a.v ^ b.v); }
inline G operator-(G a, G b) { return a + b; }
inline G operator*(G a, G b) {
  u64 a0 = a.v, a1 = a.v >> 64, b0 = b.v, b1 = b.v >> 64;
  u128 cross = carryless(a0, b1) ^ carryless(a1, b0);
  u128 low = carryless(a0, b0) ^ cross << 64, high = carryless(a1, b1) ^ cross >> 64;
  // T^127 = T^63 + 1, and what that pushes past T^126 comes round once more.
  u128 over = high << 1 | low >> 127;
  over ^= over >> 64;
  return G::reduce(low ^ over ^ over << 63);
}
inline G& operator+=(G& a, G b) { return a = a + b; }
inline G& operator*=(G& a, G b) { return a = a * b; }

template <std::same_as<G> T>  // so that integers still turn into F
G power(T x, u128 e) {
  G y = 1;
  for (; e; e >>= 1, x *= x)
    if (e & 1) y *= x;
  return y;
}
template <std::same_as<G> T>
G inverse(T x) { return power(x, (u128(1) << 127) - 2); }
