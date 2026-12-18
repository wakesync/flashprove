// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Sums of products of elements with entries that are held as bfloat16 numbers, for the folds (folds.h).
//
// An element is four signed words. Each word's products are added twice: in a double, which errs by under 2^31, and
// modulo 2^32. Together these give the exact sum.
#pragma once
#include "folds.h"

__device__ __forceinline__ uint2 loadFourHalves(const u16 *p) {
  uint2 x;
  asm volatile("ld.global.nc.L2::256B.v2.u32 {%0, %1}, [%2];" : "=r"(x.x), "=r"(x.y) : "l"(p));
  return x;
}

__device__ __forceinline__ uint4 loadEightHalves(const void *p) {
  uint4 x;
  asm volatile("ld.global.nc.L2::256B.v4.u32 {%0, %1, %2, %3}, [%4];" : "=r"(x.x), "=r"(x.y), "=r"(x.z), "=r"(x.w) : "l"(p));
  return x;
}

struct alignas(16) SignedWords {
  double value[4];
  u32 low[4];

  static __device__ __forceinline__ SignedWords of(Fe a) {
    const Fe half{0x8000000080000000, 0x8000000080000000};
    u128 all = (DRAWN_PRIME ? wide(a) + wide(half) : wide(a + half)) ^ wide(half);
    SignedWords w;
#pragma unroll
    for (int k = 0; k < 4; k++) w.value[k] = (i32)(w.low[k] = all >> 32 * k);
    return w;
  }
};

// For entries of at most 2^37 in size, it takes 256 products, or the total of sixteen sums of 64.
struct WordSums {
  double near[4] = {};
  u32 low[4] = {};

  __device__ __forceinline__ void add(Whole x, const SignedWords &w) {
#pragma unroll
    for (int k = 0; k < 4; k++) near[k] = fma(x.value, w.value[k], near[k]), low[k] += x.low * w.low[k];
  }

  __device__ __forceinline__ void addAcross(const WordSums &given, int lanes) {
#pragma unroll
    for (int k = 0; k < 4; k++) near[k] += __shfl_xor_sync(~0u, given.near[k], lanes), low[k] += __shfl_xor_sync(~0u, given.low[k], lanes);
  }

  __device__ __forceinline__ Fe value() const {
    u128 words = 0;
    i64 carry = 0;
#pragma unroll
    for (int k = 0; k < 4; k++) {
      carry += low[k], words |= (u128)(u32)carry << 32 * k;
      carry = (carry >> 32) + (__double_as_longlong(fma(near[k] - low[k], 0x1p-32, WHOLE)) - __double_as_longlong(WHOLE));
    }
    return reduceSigned(words, carry);
  }
};

// ---- A number is an integer under 2^23 in size times 2^(16 step - 134), where the step is the upper half
// of its exponent. So a weight comes in a version for each step.

constexpr int STEPS = 16;

// Writes the versions as signed words, a stride apart. The weight includes the power of step 0.
__device__ __forceinline__ void storeSteps(int4 *to, i64 stride, Fe weight) {
#pragma unroll 4
  for (int step = 0; step < STEPS; step++, weight = reduceShort(wide(weight) << 16, weight.hi >> 48)) {
    const SignedWords w = SignedWords::of(weight);
    to[step * stride] = make_int4(w.low[0], w.low[1], w.low[2], w.low[3]);
  }
}

struct Stepped {
  u32 step;
  i32 integer;

  __device__ __forceinline__ Stepped(uint2 four, int i) {
    const float v = Bf16::number(i < 2 ? four.x : four.y, i);
    const u32 upper = __float_as_uint(v) & 15 << 27;
    step = upper >> 27, integer = __float2int_rn(v * __uint_as_float((254 << 23) - upper) * 128);
  }
};

// It takes 512 products.
struct SteppedSums {
  i64 word[4] = {};

  __device__ __forceinline__ void add(i32 x, int4 w) {
    addProduct(word[0], x, w.x), addProduct(word[1], x, w.y), addProduct(word[2], x, w.z), addProduct(word[3], x, w.w);
  }

  __device__ __forceinline__ void addAcross(const SteppedSums &given, int lanes) {
#pragma unroll
    for (int k = 0; k < 4; k++) word[k] += __shfl_xor_sync(~0u, given.word[k], lanes);
  }

  __device__ __forceinline__ Fe value() const {
    u128 words = 0;
    i64 carry = 0;
#pragma unroll
    for (int k = 0; k < 4; k++) carry += word[k], words |= (u128)(u32)carry << 32 * k, carry >>= 32;
    return reduceSigned(words, carry);
  }
};
