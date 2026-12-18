// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact numbers: short ones in registers, and Long for any. All of it also runs on the host.
#pragma once
#include <cstring>

#include "../transpose.cuh"

namespace exact {

// These sources are compiled again for ../hybrid, under another name and with more kinds of cells.
#ifdef HYBRID
constexpr bool MORE = true;
#define IF_HYBRID(...) __VA_ARGS__
#define FOUR_WORDS
#else
constexpr bool MORE = false;
#define IF_HYBRID(...)
#endif
#ifdef CHAIN
#define FOUR_WORDS
#endif

// The upper word of (high, low) << by % 32, and the lower word of (high, low) >> by % 32.
#ifdef __CUDA_ARCH__
HD u32 shiftedUp(u32 low, u32 high, int by) { return __funnelshift_l(low, high, by); }
HD u32 shiftedDown(u32 low, u32 high, int by) { return __funnelshift_r(low, high, by); }
HD int bitLength(u32 x) { return 32 - __clz(x); }
#else
HD u32 shiftedUp(u32 low, u32 high, int by) { return ((u64)high << 32 | low) << (by & 31) >> 32; }
HD u32 shiftedDown(u32 low, u32 high, int by) { return ((u64)high << 32 | low) >> (by & 31); }
HD int bitLength(u32 x) { return x ? 32 - __builtin_clz(x) : 0; }
#endif

constexpr int NO_LENGTH = -8192;  // that of 0, below every exponent

// A signed integer, lowest word first. Its arithmetic wraps.
template <int N> struct Words {
  u32 w[N];

  HD u32 fill() const { return (i32)w[N - 1] >> 31; }

  template <int M> HD Words<M> resized() const {
    Words<M> r;
    UNROLL for (int i = 0; i < M; i++) r.w[i] = i < N ? w[i % N] : fill();
    return r;
  }

  // The least b with -2^b <= x < 2^b.
  HD int length() const {
    u32 top = w[0];
    int below = top | fill() ? 0 : NO_LENGTH;
    UNROLL for (int i = 1; i < N; i++) {
      if (w[i] != fill()) top = w[i], below = 32 * i;
    }
    return below + bitLength(top ^ fill());
  }

  // The lowest set bit, or 32 N.
  HD int lowest() const {
    u32 low = 1;
    int below = 32 * N;
    UNROLL for (int i = N - 1; i >= 0; i--) {
      if (w[i]) low = w[i], below = 32 * i;
    }
    return below + bitLength(low & -low) - 1;
  }

  // floor(x / 2^from) mod 2^32, for any from.
  HD u32 window(int from) const {
    u32 low = 0, high = from >= -32 ? w[0] : 0;
    UNROLL for (int i = 0; i < N; i++) {
      if (from >= 32 * i) low = w[i], high = i + 1 < N ? w[(i + 1) % N] : fill();
    }
    return shiftedDown(low, high, min(from, 32 * N - 1));
  }
};

template <int N> HD Words<N> wordsOf(i128 x) {
  Words<N> r;
  UNROLL for (int i = 0; i < N; i++) r.w[i] = x >> (i < 4 ? 32 * i : 127);
  return r;
}

template <int N> HD Words<N> operator+(Words<N> a, const Words<N> &b) {
#ifdef __CUDA_ARCH__
  asm volatile("add.cc.u32 %0, %0, %1;" : "+r"(a.w[0]) : "r"(b.w[0]));
  UNROLL for (int i = 1; i < N; i++) asm volatile("addc.cc.u32 %0, %0, %1;" : "+r"(a.w[i]) : "r"(b.w[i]));
#else
  for (i64 i = 0, carry = 0; i < N; i++, carry >>= 32) a.w[i] = carry += (i64)a.w[i] + b.w[i];
#endif
  return a;
}

template <int N> HD Words<N> operator-(Words<N> a, const Words<N> &b) {
#ifdef __CUDA_ARCH__
  asm volatile("sub.cc.u32 %0, %0, %1;" : "+r"(a.w[0]) : "r"(b.w[0]));
  UNROLL for (int i = 1; i < N; i++) asm volatile("subc.cc.u32 %0, %0, %1;" : "+r"(a.w[i]) : "r"(b.w[i]));
#else
  for (i64 i = 0, carry = 0; i < N; i++, carry >>= 32) a.w[i] = carry += (i64)a.w[i] - b.w[i];
#endif
  return a;
}

template <int N> HD Words<N> operator-(const Words<N> &a) { return wordsOf<N>(0) - a; }

// Both shifts take 0 <= by < 32 N, and for a 0 any number.
template <int N> HD Words<N> operator<<(Words<N> a, int by) {
  if constexpr (N == 2) {
    return wordsOf<2>(((u64)a.w[1] << 32 | a.w[0]) << (by & 63));
  } else {
    UNROLL for (int b = 0; b < ceilLog2(N); b++) {
      UNROLL for (int i = N - 1; i >= 0; i--) a.w[i] = !(by & 32 << b) ? a.w[i] : i >> b ? a.w[(i + N - (1 << b)) % N] : 0;
    }
    UNROLL for (int i = N - 1; i >= 0; i--) a.w[i] = shiftedUp(i ? a.w[(i + N - 1) % N] : 0, a.w[i], by);
    return a;
  }
}

template <int N> HD Words<N> operator>>(Words<N> a, int by) {
  const u32 fill = a.fill();
  UNROLL for (int b = 0; b < ceilLog2(N); b++) {
    UNROLL for (int i = 0; i < N; i++) a.w[i] = !(by & 32 << b) ? a.w[i] : i + (1 << b) < N ? a.w[(i + (1 << b)) % N] : fill;
  }
  UNROLL for (int i = 0; i < N; i++) a.w[i] = shiftedDown(a.w[i], i + 1 < N ? a.w[(i + 1) % N] : fill, by);
  return a;
}

template <int A, int B> HD Words<A + B> operator*(const Words<A> &a, const Words<B> &b) {
  Words<A + B> r = wordsOf<A + B>(0), forA = r, forB = r;  // what the signs take from the unsigned product
  UNROLL for (int j = 0; j < B; j++) {
    u64 carry = 0;
    UNROLL for (int i = 0; i < A; i++) r.w[i + j] = carry += (u64)a.w[i] * b.w[j] + r.w[i + j], carry >>= 32;
    r.w[A + j] = carry, forA.w[A + j] = b.w[j] & a.fill();
  }
  UNROLL for (int i = 0; i < A; i++) forB.w[B + i] = a.w[i] & b.fill();
  return r - forA - forB;
}

// m 2^e, with |e| < 2,048.
template <int N> struct Number {
  Words<N> m;
  int e;

  HD u32 fill() const { return m.fill(); }
  HD int length() const { return m.length() + e; }
  HD u32 window(int from) const { return m.window(from - e); }
  template <int M> HD Number<M> resized() const { return {m.template resized<M>(), e}; }
};

template <int N> HD Number<N> numberOf(i128 m, int e) { return {wordsOf<N>(m), e}; }
template <int A, int B> HD Number<A + B> operator*(const Number<A> &a, const Number<B> &b) { return {a.m * b.m, a.e + b.e}; }

// Reads the low 16 bits.
HD Number<1> fromBf16(u32 bits) {
  const int exponent = max(bits >> 7 & 255, 1u), size = (bits & 0x7fff) - 128 * (exponent - 1);
  return numberOf<1>(bits & 0x8000 ? -size : size, exponent - 134);
}

// x is 0 or normal.
HD Number<2> fromDouble(double x) {
  i64 bits;
  memcpy(&bits, &x, 8);
  const int exponent = bits >> 52 & 2047;
  const i64 size = (bits & (1ll << 52) - 1) | (i64)min(exponent, 1) << 52;
  return numberOf<2>(bits < 0 ? -size : size, exponent - 1075);
}

// Any sum whose terms' bits lie within 1,900 places. It belongs in functions that aren't inlined.
struct Long {
  static constexpr int ROOM = 64;
  int low = 0, high = 0;  // words low to high - 1 are kept, as few as can be; word j counts 2^(32 j)
  u32 ring[ROOM];

  HD Long() {}
  template <int N> HD Long(const Number<N> &x) { add(x); }

  HD u32 &at(int j) { return ring[j & ROOM - 1]; }
  HD bool zero() const { return low == high; }
  HD u32 fill() const { return zero() ? 0 : (i32)ring[high - 1 & ROOM - 1] >> 31; }
  HD u32 word(int j) const { return j < low ? 0 : j < high ? ring[j & ROOM - 1] : fill(); }
  HD u32 window(int from) const { return shiftedDown(word(from >> 5), word((from >> 5) + 1), from); }
  HD int length() const { return zero() ? NO_LENGTH : Words<2>{{word(high - 2), word(high - 1)}}.length() + 32 * (high - 2); }
  HD int lowest() const { return zero() ? -NO_LENGTH : Words<1>{{word(low)}}.lowest() + 32 * low; }

  // Adds factor 2^e times the signed integer whose words are get(0) to get(n - 1).
  HD void addWords(int n, auto get, int e, i64 factor = 1) {
    const int first = e >> 5;
    if (zero()) low = high = first;
    const u32 old = fill();
    const int end = max(high, first + n + 3) + 1;
    while (low > first) at(--low) = 0;
    while (high < first) at(high++) = old;
    const i128 scale = (i128)factor * (1u << (e & 31));
    i128 carry = 0;
#pragma unroll 1
    for (int j = first; j < end; j++, carry >>= 32) {
      if (j < first + n) {
        const u32 x = get(j - first);
        carry += scale * (j + 1 < first + n ? (i64)x : (i64)(i32)x);
      }
      at(j) = carry += j < high ? at(j) : old;
    }
    high = end, trim();
  }

  template <int N> HD void add(const Number<N> &x, i64 factor = 1) {
    if (x.m.length() >= 0) addWords(N, [&](int i) { return x.m.w[i]; }, x.e, factor);  // a 0 may have any exponent
  }
  HD void add(i64 m, int e) { add(numberOf<2>(m, e)); }
  // Adds factor 2^e times another.
  HD void add(const Long &x, i64 factor = 1, int e = 0) {
    if (!x.zero()) addWords(x.high - x.low, [&](int i) { return x.word(x.low + i); }, 32 * x.low + e, factor);
  }
  HD void addProduct(const Long &x, const Long &y) {
    for (int j = y.low; j < y.high; j++) add(x, j + 1 < y.high ? (i64)y.word(j) : (i64)(i32)y.word(j), 32 * j);
  }

  HD void trim() {
    while (low < high && !at(low)) low++;
    while (high - low > 1 && at(high - 1) == u32((i32)at(high - 2) >> 31)) high--;
  }
};

}  // namespace exact
