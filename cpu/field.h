// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Integers mod p = 2^128 - 9 * 2^32 + 1, or in a late line mod the drawn prime q.
#pragma once
#include <bit>
#include <cstdint>
#include <string>
#include <vector>

using std::string, std::to_string, std::vector;
using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

[[noreturn]] void fail(const string& why, int code = 1);

constexpr u64 WRAP = (9ull << 32) - 1;  // 2^128 mod p
constexpr u128 P = -u128(WRAP);

inline u128 modulus = P;  // of this line
inline u64 reciprocal;    // just under 2^189 / q, or 0 for p
inline bool late() { return reciprocal; }
inline void work_modulo(u128 m) { modulus = m, reciprocal = m == P ? 0 : (u128(1) << 127) / ((m >> 62) + 1); }

struct F {
  u128 v = 0;
  F() = default;
  F(i128 x) : v(x < 0 ? modulus + x : x) {}
  static F reduce(u128 x) {  // from under twice the modulus
    F f;
    f.v = x >= modulus ? x - modulus : x;
    return f;
  }
};

// a + b modulo this line's prime, where the true sum is below twice that.
inline F add_words(u128 a, u128 b) {
  u128 s = a + b;
  return F::reduce(s + (WRAP & -u64(s < a)));
}
inline F operator+(F a, F b) { return add_words(a.v, b.v); }
inline F operator-(F a, F b) { return add_words(a.v, modulus - b.v); }
inline F operator*(F a, F b) {
  u64 a0 = a.v, a1 = a.v >> 64, b0 = b.v, b1 = b.v >> 64;
  u128 w0 = u128(a0) * b0;
  u128 cross = u128(a0) * b1 + (w0 >> 64);
  u128 w1 = u128(a1) * b0 + u64(cross);
  u128 high = u128(a1) * b1 + (cross >> 64) + (w1 >> 64);
  if (late()) {
    auto append = [](u128 x, u64 low, int bits) {
      u64 quotient = u128(u64(x >> (124 - bits))) * reciprocal >> 65;
      return (x << bits | low % (1ull << bits)) - quotient * modulus;
    };
    u128 low = w1 << 64 | u64(w0);
    return F::reduce(append(append(append(high, low >> 86, 42), low >> 43, 43), low, 43));
  }
  u128 t0 = u128(u64(high)) * WRAP + u64(w0);
  u128 t1 = (high >> 64) * WRAP + u64(w1) + (t0 >> 64);
  return add_words(t1 << 64 | u64(t0), (t1 >> 64) * WRAP);
}
inline F& operator+=(F& a, F b) { return a = a + b; }
inline F& operator*=(F& a, F b) { return a = a * b; }

// bit x value, without a branch.
inline F if_set(bool bit, F x) {
  x.v &= -u128(bit);
  return x;
}

inline F power(F x, u128 e) {
  F y = 1;
  for (; e; e >>= 1, x *= x)
    if (e & 1) y *= x;
  return y;
}
inline F inverse(F x) { return power(x, modulus - 2); }
inline F root_of_unity(i64 n) { return power(3, (P - 1) / n); }

inline int log2_up(i64 n) { return n > 1 ? std::bit_width(u64(n - 1)) : 0; }

// Whether this is the chain's field.
template <class T>
constexpr bool in_g = false;

#ifdef CHAIN
#include "chain/g127.h"
#endif
