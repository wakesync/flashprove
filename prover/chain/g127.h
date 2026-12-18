// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Arithmetic in G = GF(2)[T] / (T^127 + T^63 + 1), on the host and on the card.
//
#pragma once
#ifndef __CUDA_ARCH__
#include <immintrin.h>
#endif

#include "field.h"

// An element. Bit i is the coefficient of T^i, and bit 127 is 0. Bin{} is 0, Bin{1} is 1 and Bin{2} is T.
// A *loose* element may have bit 127 set. Sums and products take loose elements, but buffers never hold them.
struct alignas(16) Bin {
  u64 lo, hi;

  Bin() = default;
  HD constexpr Bin(u64 lo, u64 hi = 0) : lo(lo), hi(hi) {}
};

constexpr u128 SIZE_OF_G = (u128)1 << 127;

HD bool operator==(Bin a, Bin b) { return a.lo == b.lo && a.hi == b.hi; }
HD bool operator!=(Bin a, Bin b) { return !(a == b); }
HD Bin operator+(Bin a, Bin b) { return {a.lo ^ b.lo, a.hi ^ b.hi}; }
HD Bin operator-(Bin a, Bin b) { return a + b; }
HD Bin operator-(Bin a) { return a; }

HD Bin tighten(Bin a) {
  u64 top = a.hi & 1ull << 63;
  return {a.lo ^ top ^ top >> 63, a.hi ^ top};
}

// The coin of a string's 32 bytes.
HD Bin coinInG(const u64 *h) {
  Bin first{h[0], h[1] << 1 >> 1}, second{h[2], h[3] << 1 >> 1};
  return first.hi || first.lo > 1 ? first : second.hi || second.lo > 1 ? second : Bin{2};
}

// c plus the low or the high word of the carry-less product of a and b.
template <bool HIGH> HD u64 carryless(u64 a, u64 b, u64 c = 0) {
#ifdef __CUDA_ARCH__
  u64 d;
  if constexpr (HIGH) {
    asm("clmad.hi.u64 %0, %1, %2, %3;" : "=l"(d) : "l"(a), "l"(b), "l"(c));
  } else {
    asm("clmad.lo.u64 %0, %1, %2, %3;" : "=l"(d) : "l"(a), "l"(b), "l"(c));
  }
  return d;
#else
  __m128i x = _mm_cvtsi64_si128(a);
  asm("vpclmulqdq $0, %2, %1, %0" : "=x"(x) : "x"(x), "x"(_mm_cvtsi64_si128(b)));  // needs no compiler flag
  return c ^ _mm_cvtsi128_si64(HIGH ? _mm_unpackhi_epi64(x, x) : x);
#endif
}

// A sum of products, reduced once at the end. A product costs six carry-less multiply-adds: Karatsuba's three
// products of words, where T^128 = T^64 + T lets two of the six halves share a word.
struct BinAcc {
  u64 low = 0, inner = 0, high = 0, crossLow = 0, crossHigh = 0;

  HD void add(Bin a, Bin b) {
    u64 x = a.lo ^ a.hi, y = b.lo ^ b.hi;
    low = carryless<false>(a.lo, b.lo, low);
    inner = carryless<false>(a.hi, b.hi, carryless<true>(a.lo, b.lo, inner));
    high = carryless<true>(a.hi, b.hi, high);
    crossLow = carryless<false>(x, y, crossLow);
    crossHigh = carryless<true>(x, y, crossHigh);
  }

  HD Bin value() const {
    u64 over = crossHigh ^ inner;  // counts T^128
    return tighten({low ^ over << 1, crossLow ^ crossHigh ^ low ^ (high << 1 | over >> 63)});
  }
};

// a * b + c, loose.
HD Bin mulLoose(Bin a, Bin b, Bin c = Bin{0}) {
  u64 x = a.lo ^ a.hi, y = b.lo ^ b.hi;
  u64 low = carryless<false>(a.lo, b.lo), high = carryless<true>(a.hi, b.hi), crossHigh = carryless<true>(x, y);
  u64 over = carryless<false>(a.hi, b.hi, carryless<true>(a.lo, b.lo, crossHigh));
  return {c.lo ^ low ^ over << 1, carryless<false>(x, y, crossHigh) ^ c.hi ^ low ^ (high << 1 | over >> 63)};
}

HD Bin mulAdd(Bin a, Bin b, Bin c) { return tighten(mulLoose(a, b, c)); }
HD Bin operator*(Bin a, Bin b) { return tighten(mulLoose(a, b)); }
HD Bin &operator+=(Bin &a, Bin b) { return a = a + b; }
HD Bin &operator-=(Bin &a, Bin b) { return a = a + b; }
HD Bin &operator*=(Bin &a, Bin b) { return a = a * b; }

HD Bin power(Bin a, u128 e) {
  Bin r{1};
  for (; e; e >>= 1, a *= a)
    if (e & 1) r *= a;
  return r;
}
HD Bin inverse(Bin a) { return power(a, SIZE_OF_G - 2); }

#ifdef __CUDACC__
__device__ __forceinline__ Bin shuffleXor(Bin a, int mask) {
  return {__shfl_xor_sync(~0u, a.lo, mask), __shfl_xor_sync(~0u, a.hi, mask)};
}

// The total over a full warp, in every lane.
__device__ __forceinline__ Bin warpSum(Bin a) {
  auto total = [](u64 x) { return (u64)__reduce_xor_sync(~0u, (u32)(x >> 32)) << 32 | __reduce_xor_sync(~0u, (u32)x); };
  return {total(a.lo), total(a.hi)};
}

// The total over a one-dimensional block of full warps, in every thread.
__device__ __forceinline__ Bin blockSum(Bin a) {
  __shared__ Bin warps[32];
  a = warpSum(a);
  __syncthreads();
  if (threadIdx.x % 32 == 0) warps[threadIdx.x / 32] = a;
  __syncthreads();
  return warpSum(threadIdx.x % 32 < blockDim.x / 32 ? warps[threadIdx.x % 32] : Bin{0});
}

__device__ __forceinline__ void addAtomically(Bin *to, Bin a) {
  atomicXor((unsigned long long *)&to->lo, (unsigned long long)a.lo);
  atomicXor((unsigned long long *)&to->hi, (unsigned long long)a.hi);
}
#endif
