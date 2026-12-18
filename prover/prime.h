// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The drawn prime q (spec/MACHINE.md, section 14). This is a part of field.h, for the sources that define MOD_Q.
#pragma once

// It serves any number between 2^125 and 2^126.
struct Prime {
  static constexpr int REACH = 2048;
  Fe q;
  Fe words[4];       // 2^(160 + 32 i)
  u64 reciprocal;    // 2^189 div q
  u64 montgomery;    // -1 / q modulo 2^64, if q is odd
  const Fe *powers;  // on the card: powers[e] = 2^e, for -REACH <= e < REACH

  static constexpr Prime of(u128 q, const Fe *powers = nullptr) {
    Prime p{{u64(q), u64(q >> 64)}, {}, 0, 1, powers};
    u128 x = u128(1) << 125;
    for (int e = 126; e <= 256; e++) {
      if (e <= 189) p.reciprocal += p.reciprocal + (2 * x >= q);
      x += 2 * x >= q ? x - q : x;
      if (e >= 160 && e % 32 == 0) p.words[e / 32 - 5] = {u64(x), u64(x >> 64)};
    }
    for (int i = 0; i < 6; i++) p.montgomery *= 2 + u64(q) * p.montgomery;
    return p;
  }
};

constexpr u128 STAND_IN = (u128(1) << 125) + 27;

// The instruction "prime" sets these: one for each card's thread, and on its stream one for each source.
// While loading, the stand-in takes q's place, so only small integers can be worked out then.
extern thread_local constinit Prime primeOnHost;
#ifdef __CUDACC__
bool registerPrime(const void *symbol);
static __constant__ Prime primeOnCard;
static const bool knownPrime = registerPrime(&primeOnCard);
#endif

HD const Prime &prime() {
#ifdef __CUDA_ARCH__
  return primeOnCard;
#else
  return primeOnHost;
#endif
}

HD u128 fieldSize() { return wide(prime().q); }
HD Fe fromSigned(i128 x) { return narrow(x + (fieldSize() & x >> 127)); }  // for -q <= x < q
HD i128 toSigned(Fe a) { return wide(a) - (a.hi >> 60 ? fieldSize() : 0); }  // for sizes under 2^124
HD Fe operator-(Fe a, Fe b) { return fromSigned(wide(a) - wide(b)); }
HD Fe operator+(Fe a, Fe b) { return fromSigned(wide(a) + wide(b) - fieldSize()); }

// (low + top * 2^128) mod q, for top below 2^60. Barrett's quotient is at most 1 too small.
HD Fe reduceShort(u128 low, u64 top) {
  const u64 quotient = (u128)(top << 4 | u64(low >> 124)) * prime().reciprocal >> 65;
  return fromSigned(low - (quotient + 1) * fieldSize());
}

// The same for a top of either sign, under 2^58 in size.
HD Fe reduceSigned(u128 low, i64 top) {
  const u128 sum = low + (fieldSize() << 61);
  return reduceShort(sum, top + u64(fieldSize() >> 67) + (sum < low));
}

// An integer under 2^124 in size that was worked out while loading.
HD Fe signedScale(Fe scale) { return fromSigned(wide(scale) - (scale.hi >> 60 ? STAND_IN : 0)); }

#ifdef __CUDACC__
__device__ __forceinline__ Fe twoTo(int e) {
  const ulonglong2 x = __ldg((const ulonglong2 *)prime().powers + e);
  return {x.x, x.y};
}
#endif
