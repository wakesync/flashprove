// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Attention's words and exact totals.
#pragma once
#include "quick.cuh"

namespace exact {

constexpr int HEAD = 128, LONGEST = 8192, MEAN_GRID = -38, SCORE_UNIT = -3;

DEVICE double two(int e) { return __hiloint2double((1023 + e) << 20, 0); }

// Minus the reference is the *least*, which counts 2^UNIT.
struct alignas(16) QueryWords {
  static constexpr int UNIT = 3, TOP = 260;
  u64 factor;
  Words<6> under, over;
  Words<9> reference;
  u32 others;
};

// A query's total of P. Limb j counts 2^(-43 - 32 j).
struct Total {
  u64 limbs[5];
  u32 highest;

  // These two leave out the other limbs. The count goes with limb 0.
  template <int FIRST, int END> DEVICE void add(Cell cell, u32 size) {
    const u32 key = cell.key;
    UNROLL for (int j = FIRST; j < END; j++) limbs[j] += (u64)size * __funnelshift_rc(1u << 31, 0, key - 32 * j);
    highest += !FIRST && key < 8;
  }
  template <int FIRST, int END> DEVICE void addLanes() {
    UNROLL for (int j = FIRST; j < END; j++) limbs[j] = ((u64)__reduce_add_sync(~0u, u32(limbs[j] >> 26)) << 26) + __reduce_add_sync(~0u, u32(limbs[j]) % (1 << 26));
    if (!FIRST) highest = __reduce_add_sync(~0u, highest);
  }
  DEVICE Total operator+(Total other) const {
    UNROLL for (int j = 0; j < 5; j++) other.limbs[j] += limbs[j];
    return other.highest += highest, other;
  }

  DEVICE QueryWords words(const Words<9> &least) const {
    Words<6> total = wordsOf<6>(0);
    UNROLL for (int j = 0; j < 5; j++) total = (total << 32) + wordsOf<6>(limbs[j]);
    u64 factor = __double2ull_rn(two(107 - MEAN_GRID) / ((limbs[0] * 0x1p32 + limbs[1]) * 0x1p32 + limbs[2]));
    total = total >> 16;
    Words<6> under = -(total * wordsOf<2>(factor % (1ull << 48))).resized<6>();
    if (under.fill()) under = under + total, factor--;
    return {factor, under, total - under - wordsOf<6>(1), (wordsOf<9>(1) << 260) - least, highest - 1};
  }
};

// Any sum of attention's products. Those within 16 octaves share a double, which holds them exactly.
struct Terms {
  static constexpr int FIRST = (1023 - 288) / 16, COUNT = (1023 + 256) / 16 + 1 - FIRST;
  double parts[COUNT] = {};

  DEVICE void add(double x) { parts[min((__double2hiint(x) >> 24 & 127u) - FIRST, COUNT - 1u)] += x; }
  // Gives factor 2^e times their sum, and starts anew.
  DEVICE void take(Long &sum, i64 factor, int e) {
    u64 used = 0;
    UNROLL for (int i = 0; i < COUNT; i++) used |= u64(parts[i] != 0) << i;
    for (sum.low = sum.high = 0; used; used &= used - 1) {
      double &part = parts[__ffsll(used) - 1];
      sum.add(fromDouble(part * two(e)), factor), part = 0;
    }
  }
};

}  // namespace exact
