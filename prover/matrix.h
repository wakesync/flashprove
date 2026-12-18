// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The check matrix of spec/MATRIX.md, as it lies on a card.
#pragma once
#include "machine.h"

constexpr int DEALINGS = 3;
constexpr int BLOCK_SUMS = 16;  // the check sums of one block of the mix
constexpr u32 FLIP = 1u << 31;  // rides on the number of a place or a slot

struct Dealing {
  u32 slots, k, block, blocks;
  u32 before;  // the number of check sums in earlier dealings

  u32 *dealt;       // the place and flip in each slot; null in dealing 0
  u8 *flips;        // only in dealing 0
  u32 *order;       // which first sum each input of the mix is
  u32 *position;    // and the other way round
  i8 *coefficient;  // see coefficientAt

  HD u32 firstSums() const { return firstSum(slots); }
  HD u32 inputs() const { return blocks * block; }
  HD u32 sums() const { return blocks * BLOCK_SUMS; }
  HD u32 place(u32 slot) const { return dealt ? dealt[slot] : slot | flips[slot] * FLIP; }
  // The number of the first sum of half 0 in the slot's cube.
  HD u32 firstSum(u32 slot) const { return (slot >> k) * (k + 1); }
  // Four inputs' coefficients for one check sum share a word.
  HD i8 &coefficientAt(u32 input, int sum) const { return coefficient[(input / 4 * BLOCK_SUMS + sum) * 4 + input % 4]; }
  HD bool inHalf(u32 slot, int q) const { return q < k ? slot >> q & 1 : q == k && !(slot & 1); }
  // A warp finds the first sum q of a row of zeros. Bit g of lane l's flips is the flip of address 32 g + l.
  __device__ int sumOfFlips(u64 flips, int q) const {
    const u64 half = q < 5 || q >= k ? -(u64)inHalf(threadIdx.x % 32, q) : ~(~0ull / ((1ull << (1 << (q - 5))) + 1));  // 0xaaaa..., 0xcccc..., ...
    return __reduce_add_sync(~0u, __popcll(flips & half)) - (1 << (k - 2));
  }
};

struct CheckMatrix {
  Dealing dealings[DEALINGS];
  u32 slots, sums, width;
  u32 *signs;    // a secret bit for each place, which is part of its flips
  i32 *offsets;  // d, less 2^(width - 1)

  // A place's slots and flips in dealings 1 and 2. Each card has them for a share of the places.
  uint2 *slotsOf;
  u32 share;
};
