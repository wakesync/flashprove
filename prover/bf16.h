// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// An int buffer may hold a bfloat16 number for each entry, in place of its digits (MACHINE.md section 2).
#pragma once
#include <cuda_runtime.h>

#include "field.h"

#ifdef __CUDACC__
// 2^(16 i - 144)
struct SixteenthPowers {
  u64 words[26][2] = {};

  constexpr SixteenthPowers() {
    const u128 p = -(u128)WRAP;
    u128 x = 1;
    for (int e = 0; e < 144; e++) x = x % 2 ? x / 2 + p / 2 + 1 : x / 2;
    for (int e = 0; e < 26 * 16; e++, x += x < p - x ? x : x - p)
      if (e % 16 == 0) words[e / 16][0] = x, words[e / 16][1] = x >> 64;
  }
};
alignas(16) static __device__ const SixteenthPowers SIXTEENTH_POWERS;
#endif

struct Bf16 {
  static constexpr int POWER = 133, DIGITS = 15;  // spec/MACHINE.md, section 14
  bool is = false;

  HD explicit operator bool() const { return is; }
  bool operator==(const Bf16 &) const = default;

#ifdef __CUDACC__
  // Number i of the two in a word.
  static __device__ __forceinline__ float number(u32 two, int i) { return __uint_as_float(i % 2 ? two & 0xffff0000 : two << 16); }

  // A number is mantissa x 2^(exponent - 134).
  static __device__ __forceinline__ int exponent(u32 bits) { return max(bits >> 7 & 255, 1u); }
  static __device__ __forceinline__ u32 mantissa(u32 bits) { return (bits & 0x7fff) - 128 * (exponent(bits) - 1); }

  // The entry of any number.
  static __device__ __forceinline__ Fe element(u32 bits) {
    const int shift = exponent(bits) + (DRAWN_PRIME ? 0 : POWER) + 10;
    const u64 m = mantissa(bits) << shift % 16;
#ifdef MOD_Q
    const ulonglong2 power = __ldg((const ulonglong2 *)prime().powers + (shift / 16 * 16 - 144));
#else
    const ulonglong2 power = __ldg((const ulonglong2 *)SIXTEENTH_POWERS.words + shift / 16);
#endif
    const u128 low = (u128)power.x * m, high = (u128)power.y * m + (low >> 64);
    const Fe size = reduceShort(high << 64 | (u64)low, high >> 64);
    return bits & 0x8000 ? -size : size;
  }
#endif
};

#ifdef __CUDACC__
constexpr double WHOLE = 0x1.8p52;  // adding this rounds a double, and leaves the integer in its low bits

// An integer under 2^51 in size, and its lowest 32 bits.
struct Whole {
  double value;
  u32 low;

  static __device__ __forceinline__ Whole of(i64 x) { return {__longlong_as_double(__double_as_longlong(WHOLE) + x) - WHOLE, (u32)x}; }
};
#endif
