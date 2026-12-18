// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The words of a row's factor (CALLS.md).
//
#pragma once
#include "../exact/codes.cuh"

namespace far {

struct RowWords {
  u32 *words;
  bool all;  // The total program has two words for the factor and two for above, and last the margin.

  RowWords() = default;
  RowWords(Card &c, const Json &b) : words(c.at<u32>(b["words"])), all(c.config()["total"].flag()) {}
  static const char *site(Card &) { return "far_mixed"; }

  // The factor is m 2^e.
  struct Factor {
    u32 m;
    int e;
  };
  DEVICE u32 *of(u32 row) const { return words + (u64)row * (16 + 8 * all); }
  DEVICE Factor odd(u32 row) const {
    const uint2 x = *(const uint2 *)of(row);
    return all && x.y ? Factor{1, 32} : Factor{x.x >> (__ffs(x.x) - 1), __ffs(x.x) - 1};
  }
  DEVICE exact::Words<6> total(u32 row) const {
    const u32 *w = of(row) + 2 * all;
    exact::Words<6> under, over;
    UNROLL for (int l = 0; l < 6; l++) under.w[l] = w[2 + l], over.w[l] = w[8 + l];
    return under + over + exact::wordsOf<6>(1);
  }
  DEVICE exact::Words<6> revived(u32 row) const {
    exact::Words<6> margin;
    UNROLL for (int l = 0; l < 6; l++) margin.w[l] = of(row)[16 + l];
    return margin + (exact::wordsOf<6>(1) << 179) + exact::wordsOf<6>(1) - (total(row) << 8);
  }
};

}  // namespace far
