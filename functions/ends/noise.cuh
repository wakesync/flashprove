// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The noise of spec/ENDS.md, section 2.
#pragma once
#include "machine.h"

namespace {

constexpr int TABLE = 1 << 16;

// The hash that holds the words of 16 tokens.
__device__ Blake noiseWords(const Digest &seed, u32 t, u32 group) {
  const u64 message[16] = {seed.w[0], seed.w[1], seed.w[2], seed.w[3], t | (u64)group << 32, 64};
  Blake b;
  b.block(message, 41, true);
  return b;
}

__device__ u32 noiseOf(const u32 *table, u32 word, u32 temperature) {
  const u32 a = min(word, ~word), k = min(a, 0x7fffffff - a);
  // A float's exponent and first ten fraction bits are the bit length and the ten bits after the leading one.
  const int index = max((__float_as_int(__uint2float_rz(k)) >> 13) - (126 << 10), 0);
  return __ldg(table + (a >> 30 << 15 | index)) * temperature >> 8;
}

__global__ void tableKernel(u32 *out, const Fe *in) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  out[i] = in[i].lo;
}

}  // namespace
