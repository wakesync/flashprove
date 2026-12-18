// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The shared expert, for so many tokens at a time. It lays its neurons and leaves its exact sums.
// Its down lines are chained: two lines w become three lines z of bytes, with w[t] = z[t] + LINK z[t + 1].
#pragma once
#include "linear.h"

namespace super {

struct SharedExpert {
  static constexpr int AT_ONCE = 8192;
  Rows x, up, down;
  int width, neurons;
  u32 *table;
  i8 *chained;
  u8 *operand;
  struct Sums {
    u32 *low;
    i16 *high;
  } sums;

  SharedExpert(Card &c, const Json &b, int tokens);
  void run(Card &c, i64 first, int tokens) const;

  HD int lines() const { return width / 2 * 3; }

  DEVICE void load(int token, int line, i64 (&four)[4]) const {
    UNROLL for (int t = 0; t < 2; t++) {
      const int at = token * lines() + line + t * (width / 2);
      const uint4 low = __ldg((const uint4 *)(sums.low + at));
      const short4 high = __ldg((const short4 *)(sums.high + at));
      UNROLL for (int i = 0; i < 4; i++) {
        const i64 sum = (i64)(&high.x)[i] << 32 | (&low.x)[i];
        four[i] = t ? four[i] + LINK * sum : sum;
      }
    }
  }
};

}  // namespace super
