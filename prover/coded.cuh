// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Weighted sums of rows of a coded buffer's product or mark (MACHINE.md section 7).
#pragma once
#include "forms.h"

// A sum of an element and up to MOST products of an element and an entry, in limbs that have room for the carries.
template <bool MARK> struct CodedSum {
  static constexpr int BITS = MARK ? 26 : 32, LIMBS = MARK ? 5 : 4, MOST = MARK ? 60 : 500;
  std::conditional_t<MARK, u32, u64> limb[LIMBS] = {};

  __device__ __forceinline__ void add(Fe weight, u32 entry) {
#pragma unroll
    for (int l = 0; l < LIMBS; l++) limb[l] += (u64)(u32(wide(weight) >> BITS * l) & ~0u >> (32 - BITS)) * entry;
  }

  __device__ __forceinline__ Fe value() const {
    constexpr int LAST = BITS * (LIMBS - 1);
    u128 low = 0;
#pragma unroll
    for (int l = 0; l < LIMBS - 1; l++) low += (u128)limb[l] << BITS * l;
    const u64 last = limb[LIMBS - 1] + u64(low >> LAST);
    return reduceShort(low % ((u128)1 << LAST) | (u128)last << LAST, last >> (128 - LAST));
  }
};

// A thread adds up eight columns of the rows at these places, and reads four rows ahead. It calls use(column, total).
template <bool MARK, bool MANY> __device__ __forceinline__ void addCodedRows(const Coded &x, i64 start, const i64 *places, const Fe *weights, int rows, auto use) {
  const i8 *run = x.p + start / 32 * 64 + start % 32;
  uint2 bytes[4], nibbles[4];
  i64 ahead[4] = {};
  auto look = [&](int row) { return __ldg(places + min(row, rows - 1)); };
  auto load = [&](int r) {
    if (!MARK) bytes[r] = __ldg((const uint2 *)(run + 2 * ahead[r]));
    nibbles[r] = __ldg((const uint2 *)(run + 2 * ahead[r] + 32));
  };
#pragma unroll
  for (int r = 0; r < 4; r++) ahead[r] = look(r), load(r), ahead[r] = look(r + 4);

  CodedSum<MARK> sums[8];
  for (int row = 0;;) {
#pragma unroll 1
    for (int end = min(rows, row + sums->MOST); row < end; row += 4) {
#pragma unroll
      for (int r = 0; r < 4; r++) {
        const ulonglong2 w = row + r < rows ? __ldg((const ulonglong2 *)weights + row + r) : ulonglong2{0, 0};
#pragma unroll
        for (int i = 0; i < 8; i++) {
          const u32 four = i < 4 ? nibbles[r].x : nibbles[r].y;
          sums[i].add({w.x, w.y}, MARK ? x.mark<MANY>(four, i % 4) : x.step<MANY>(four, i % 4) * x.factor<MANY>(i < 4 ? bytes[r].x : bytes[r].y, four, i % 4));
        }
        load(r), ahead[r] = look(row + r + 8);
      }
    }
    if (row >= rows) break;
#pragma unroll
    for (auto &sum : sums) sum.add(std::exchange(sum, {}).value(), 1);
  }
#pragma unroll
  for (int i = 0; i < 8; i++) use(i, sums[i].value());
}
