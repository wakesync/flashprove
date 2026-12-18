// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Rounded scores as one BF16 product.
//
// The H100 adds 16 terms at a time, and cuts each toward 0 at 25 bits below the largest sum of exponents among them. Here
// every sixteenth term is a *marker* whose exponents add up to 1, so the cut is at 2^-24. A product y rounds to
// cut(2 y) - cut(y), so each coordinate has two terms. A sum is right while it stays under 1 in size. NVIDIA doesn't
// document this, so a prover tests it at each start. It is no part of the function.
// The cut is after arXiv:2511.10909 and 2512.07004. For the marker and its form in BF16 prior art wasn't searched.
#pragma once
#include "squares.cuh"

#include "../exact/numbers.cuh"

namespace far {

constexpr int HEAD = 128, FINE = 15, CELL = 8;

struct CutProduct {
  using Kept = cutlass::bfloat16_t;
  using Passing = Kept;
  using Sum = float;
  static constexpr int SLICE = 32, DEPTH = 288;

  static HD Sum term(Kept a, Kept b) { return trunc((double)float(a) * float(b) * 0x1p24) * 0x1p-24; }
};
using Line = const CutProduct::Kept *;

HD float fromBits(u32 bf16) { return __builtin_bit_cast(float, bf16 << 16); }
// Sizes under the least normal number become 0.
HD u32 scaled(u32 bf16, int by) {
  if (!by) return bf16;
  const int exponent = (bf16 >> 7 & 255) + by;
  if (bf16 & 0x7f80) return exponent > 0 ? bf16 + 128 * by : 0;
  return by > 0 ? __builtin_bit_cast(u32, ldexpf(fromBits(bf16), by)) >> 16 : 0;
}

// Slot i of a line. A query's line has q and -2 q, so its products with a key add up to minus the score.
HD u32 slotOf(const u16 *x, int i, bool key, int by) {
  const int term = i / 16 * 15 + i % 16;
  if (i % 16 == 15) return key ? 0x7f00 | i << 11 & 0x8000 : 1;
  if (term >= 2 * HEAD) return 0;
  const bool twice = !key && term % 2;
  return scaled(x[term / 2], by + twice) ^ twice << 15;
}

// For a whole block, between the long steps of slow kernels.
DEVICE bool hasStopped(volatile u32 *fault) { return __syncthreads_or(threadIdx.x == 0 && *fault); }

// A product's sum, in cells of the gap: minus the score div 2^(FINE - CELL), plus ZERO.
constexpr u32 ZERO = 0x42c00000;
#ifdef __CUDA_ARCH__
DEVICE u32 cellsOf(i32 sum) { return __float_as_uint(__fadd_rd(__int_as_float(sum), 96.f)); }
#else
inline u32 cellsOf(i32 sum) { return ZERO + (int)floor(__builtin_bit_cast(float, sum) * 0x1p17); }
#endif

}  // namespace far
