// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Digits and planes, for threads that hold 16 consecutive entries.
#pragma once
#include "common.cuh"

namespace ints {

constexpr u32 BIAS = 0x80808080;

// The first digits of 16 entries, as the bytes of 16 words with 128 added to each. Missing digits are 0.
DEVICE void loadBytes(const i8 *p, i64 n, int count, u32 (&w)[16]) {
  uint4 digits[4] = {};
  UNROLL for (int d = 0; d < 4; d++) {
    if (d < count) digits[d] = __ldcs((const uint4 *)(p + d * n));
  }
  UNROLL for (int q = 0; q < 4; q++) {
    u32 four[4];
    UNROLL for (int d = 0; d < 4; d++) four[d] = (&digits[d].x)[q] ^ BIAS;
    turnBytes(four);
    UNROLL for (int i = 0; i < 4; i++) w[4 * q + i] = four[i];
  }
}

DEVICE void toDigits(const u32 (&w)[16], uint4 (&digits)[4]) {
  UNROLL for (int q = 0; q < 4; q++) {
    u32 four[4] = {w[4 * q], w[4 * q + 1], w[4 * q + 2], w[4 * q + 3]};
    turnBytes(four);
    UNROLL for (int d = 0; d < 4; d++) (&digits[d].x)[q] = four[d] ^ BIAS;
  }
}

DEVICE void storeBytes(i8 *p, i64 n, int count, const u32 (&w)[16]) {
  uint4 digits[4];
  toDigits(w, digits);
  UNROLL for (int d = 0; d < 4; d++) {
    if (d < count) __stcs((uint4 *)(p + d * n), digits[d]);
  }
}

// Two neighbouring threads hold a run. The first gets planes 0 to 15, the second the others.
DEVICE void turnRun(u32 (&w)[16]) {
  const bool second = threadIdx.x & 1;
  UNROLL for (int i = 0; i < 8; i++) {
    u32 kept = __byte_perm(w[i], w[i + 8], second ? 0x7362 : 0x5140);
    u32 other = __shfl_xor_sync(~0u, __byte_perm(w[i], w[i + 8], second ? 0x5140 : 0x7362), 1);
    w[i] = __byte_perm(kept, other, second ? 0x1054 : 0x5410), w[i + 8] = __byte_perm(kept, other, second ? 0x3276 : 0x7632);
  }
  toPlanes(w), toPlanes(w + 8);
}

// They write so many of those planes.
DEVICE void layRun(u32 *out, int planes, u32 (&w)[16]) {
  turnRun(w);
  const int first = threadIdx.x % 2 * 16;
  UNROLL for (int i = 0; i < 16; i++) {
    if (i < planes - first) out[first + i] = w[i];
  }
}

// The whole warp calls this once it has filled some places in shared memory. It copies those of the chosen threads out.
DEVICE void sendPlaces(bool chosen, u32 *out, const u32 *shared, int words) {
  __syncwarp();
  for (u32 left = __ballot_sync(~0u, chosen); left; left &= left - 1) {
    uint4 *to = (uint4 *)__shfl_sync(~0u, (u64)out, __ffs(left) - 1);
    const uint4 *from = (const uint4 *)__shfl_sync(~0u, (u64)shared, __ffs(left) - 1);
    __builtin_assume(__isGlobal(to) && __isShared(from));
    for (int i = threadIdx.x % 32; i < words / 4; i += 32) to[i] = from[i];
  }
  __syncwarp();
}

}  // namespace ints
