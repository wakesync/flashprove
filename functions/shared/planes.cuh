// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Reading and writing digits and planes. A thread has four consecutive entries, or one if they are row words.
#pragma once
#include "format.h"

#define DEVICE __device__ __forceinline__
#define UNROLL _Pragma("unroll")

namespace floats {

template <class T> DEVICE u32 wordOf(T v, int i) {
  constexpr int TOP = 8 * sizeof(T) - 1;
  return 32 * i < TOP ? (u32)(v >> (32 * i & TOP)) : T(-1) < T(0) ? (u32)(v >> TOP) : 0;
}

DEVICE int bitLength(u32 v) { return 32 - __clz(v); }
DEVICE int bitLength(u64 v) { return 64 - __clzll(v); }
DEVICE int bitLength(u128 v) { return v >> 64 ? 64 + bitLength((u64)(v >> 64)) : bitLength((u64)v); }

// Byte j of word i becomes byte i of word j.
DEVICE void turnBytes(u32 (&w)[4]) {
  u32 a = __byte_perm(w[0], w[1], 0x5140), b = __byte_perm(w[0], w[1], 0x7362);
  u32 c = __byte_perm(w[2], w[3], 0x5140), d = __byte_perm(w[2], w[3], 0x7362);
  w[0] = __byte_perm(a, c, 0x5410), w[1] = __byte_perm(a, c, 0x7632);
  w[2] = __byte_perm(b, d, 0x5410), w[3] = __byte_perm(b, d, 0x7632);
}

// An int buffer for numbers of so many bits. Adding 128 to each signed digit makes them the bytes of a plain number.
template <int BITS> struct Digits {
  static constexpr int COUNT = digits(BITS);
  using Value = Int<BITS>;
  using Bytes = Unsigned<8 * COUNT>;
  static constexpr Bytes BIAS = ~Bytes(0) / 255 * 128 >> 8 * (sizeof(Bytes) - COUNT);
  u8 *p;
  i64 n;

  Digits() = default;
  HD Digits(u8 *p, i64 n) : p(p), n(n) {}
  Digits(Card &c, const Json &name) : p(c.at<u8>(name)), n(c.buffer(name).n) { REQUIRE(c.buffer(name).digits == COUNT); }

  DEVICE Value operator[](i64 at) const {
    Bytes bytes = 0;
    UNROLL for (int d = 0; d < COUNT; d++) bytes |= (Bytes)p[d * n + at] << 8 * d;
    return (bytes ^ BIAS) - BIAS;
  }

  DEVICE void set(i64 at, Value v) const {
    UNROLL for (int d = 0; d < COUNT; d++) p[d * n + at] = (((Bytes)v + BIAS) ^ BIAS) >> 8 * d;
  }

  DEVICE void load(i64 at, Value (&v)[4]) const {
    Bytes bytes[4] = {};
    UNROLL for (int d = 0; d < COUNT; d += 4) {
      u32 w[4];
      UNROLL for (int k = 0; k < 4; k++) w[k] = d + k < COUNT ? *(const u32 *)(p + (d + k) * n + at) : 0;
      turnBytes(w);
      UNROLL for (int i = 0; i < 4; i++) bytes[i] |= (Bytes)w[i] << 8 * d;
    }
    UNROLL for (int i = 0; i < 4; i++) v[i] = (bytes[i] ^ BIAS) - BIAS;
  }

  template <class T> DEVICE void store(i64 at, const T (&v)[4]) const {
    u8 *out = p + at;
    UNROLL for (int d = 0; d < COUNT; d += 4) {
      u32 w[4];
      UNROLL for (int i = 0; i < 4; i++) w[i] = wordOf(((Bytes)v[i] + BIAS) ^ BIAS, d / 4);
      turnBytes(w);
      UNROLL for (int k = 0; k < 4; k++) {
        if (d + k < COUNT) *(u32 *)out = w[k], out += n;
      }
    }
  }
};

// Some planes of one entry. An entry is written as the sum of its fields, in the order of format.py.
template <int N> struct Bits {
  static constexpr int WORDS = N ? (N + 31) / 32 : 1;
  u32 w[WORDS];
};

// The lowest N bits of v.
template <int N, class T> DEVICE Bits<N> field(T v) {
  Bits<N> out;
  UNROLL for (int i = 0; i < out.WORDS; i++) out.w[i] = wordOf(v, i);
  if (N % 32 || N == 0) out.w[out.WORDS - 1] &= (1u << N % 32) - 1;
  return out;
}

// The markers of N + 1 pieces. The first has none.
template <int N> DEVICE Bits<N> markers(int piece) {
  Bits<N> out;
  UNROLL for (int i = 0; i < out.WORDS; i++) out.w[i] = __funnelshift_lc(0, 1, piece - 1 - 32 * i);
  return out;
}

template <int A, int B> DEVICE Bits<A + B> operator+(const Bits<A> &a, const Bits<B> &b) {
  Bits<A + B> out{};
  UNROLL for (int i = 0; i < a.WORDS; i++) out.w[i] = a.w[i];
  UNROLL for (int i = 0; A / 32 + i < out.WORDS; i++) {
    out.w[A / 32 + i] |= __funnelshift_l(i ? b.w[i ? i - 1 : 0] : 0, i < b.WORDS ? b.w[i % b.WORDS] : 0, A % 32);
  }
  return out;
}

// One step of a transposition: bit S of a bit's position changes places with the bit "across" of the lane's number.
template <int S> DEVICE u32 exchange(u32 w, int across) {
  constexpr u32 LOW = ~0u / ((1u << S) + 1);
  bool upper = threadIdx.x & across;
  u32 other = __shfl_xor_sync(~0u, w, across);
  if (S == 16) return __byte_perm(w, other, upper ? 0x3276 : 0x5410);
  if (S == 8) return __byte_perm(w, other, upper ? 0x3715 : 0x6240);
  u32 kept = upper ? ~LOW : LOW;
  return (w & kept) | (__funnelshift_l(other, other, upper ? 32 - S : S) & ~kept);
}

// a where the mask is set, else b. It takes one instruction.
DEVICE u32 blend(u32 mask, u32 a, u32 b) {
  u32 out;
  asm("lop3.b32 %0, %1, %2, %3, 0xca;" : "=r"(out) : "r"(mask), "r"(a), "r"(b));
  return out;
}

// A step of a transposition between two words of one thread.
template <int S> DEVICE void exchangeWithin(u32 &a, u32 &b) {
  constexpr u32 LOW = ~0u / ((1u << S) + 1);
  u32 first = blend(LOW, a, b << S);
  b = blend(LOW, a >> S, b), a = first;
}

// Transposes the 32 words of eight threads.
DEVICE void transpose(u32 (&w)[4]) {
  exchangeWithin<1>(w[0], w[1]), exchangeWithin<1>(w[2], w[3]);
  exchangeWithin<2>(w[0], w[2]), exchangeWithin<2>(w[1], w[3]);
  UNROLL for (int i = 0; i < 4; i++) w[i] = exchange<16>(exchange<8>(exchange<4>(w[i], 1), 2), 4);
}

// A table whose entries have WIDTH planes, a multiple of four. Whole warps store, with 32 entries in consecutive
// threads. "at" numbers the thread's first entry, and FIRST is the plane at which a part of an entry begins.
template <int WIDTH> struct Planes {
  static_assert(WIDTH % 4 == 0);
  u32 *p;

  Planes() = default;
  Planes(Card &c, const Json &name, i64 entries) : p(c.at<u32>(name)) { REQUIRE(c.buffer(name).n == entries / 32 * WIDTH); }

  template <int FIRST = 0, int N> DEVICE void store(i64 at, const Bits<N> (&entries)[4], bool wanted = true) const {
    static_assert(FIRST + N <= WIDTH);
    constexpr int AHEAD = FIRST % 4;  // planes of another part in the first 16 bytes
    int row = 4 * (threadIdx.x & 7);
    u32 *out = p + (at >> 5) * WIDTH + FIRST - AHEAD + row;
    UNROLL for (int k = 0; k < Bits<AHEAD + N>::WORDS; k++) {
      u32 w[4];
      UNROLL for (int i = 0; i < 4; i++) w[i] = (Bits<AHEAD>{} + entries[i]).w[k];
      transpose(w);
      bool partly = AHEAD && 32 * k + row == 0;
      if (wanted && !partly && 32 * k + row < AHEAD + N) *(uint4 *)(out + 32 * k) = make_uint4(w[0], w[1], w[2], w[3]);
      UNROLL for (int i = AHEAD; i < 4; i++) {
        if (wanted && partly) out[i] = w[i];
      }
    }
  }

  // Bit j of each entry's word is its plane number plane(j).
  template <class F> DEVICE void load(i64 at, u32 (&w)[4], F plane) const {
    UNROLL for (int i = 0; i < 4; i++) w[i] = __ldg(p + (at >> 5) * WIDTH + plane(4 * (threadIdx.x & 7) + i));
    transpose(w);
  }

  template <int N> DEVICE void store(i64 at, const Bits<N> &entry) const {
    static_assert(roundUp(N, 4) == WIDTH);
    int row = threadIdx.x & 31;
    UNROLL for (int k = 0; k < entry.WORDS; k++) {
      u32 w = exchange<16>(exchange<8>(exchange<4>(exchange<2>(exchange<1>(entry.w[k], 1), 2), 4), 8), 16);
      if (32 * k + row < WIDTH) p[(at >> 5) * WIDTH + 32 * k + row] = w;
    }
  }
};

template <int N> using Table = Planes<roundUp(N, 4)>;

}  // namespace floats
