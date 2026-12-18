// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A key's weight.
#pragma once
#include "gadgets.cuh"

namespace super {
namespace {

constexpr int FLOOR = 1 - (1 << (GAP - 1));

// Falling of attention.py.
struct Falling {
  static constexpr int CELLS = 1 << FALL_READ, ALL = (FALL_STEPS + 1) * CELLS;
  const i32 *tops;
  const i32 *cells, *steps;  // The upper half of a word is the factor, and the lower half the gates or markers. The top's are at -1.

  struct Entry {
    i32 offset, cell, step;

    DEVICE u32 weight() const { return (cell >> 16) * (step >> 16); }
  };

  Falling() = default;
  Falling(Card &c, const Json &b) : tops(b.has("tops") ? c.at<i32>(b["tops"]) : nullptr) {
    const Json &curve = c.config()["curves"]["fall"];
    std::vector<i32> list(1);
    for (u32 cell = 0; cell < ALL; cell++) {
      u32 planes = cell % CELLS * 2 + 1;
      auto form = [&](const Json &coefs) {
        i64 sum = 0, i = 0;
        for (i64 coef : coefs.nums()) sum += coef * (planes >> i++ & 1);
        return (u32)sum;
      };
      for (int i = 0; i < FALL_GATES; i++) planes |= form(curve["gates"][i]) / 2 << (1 + FALL_READ + i);
      list.push_back((form(curve["fine"]) + curve["lifts"][int(1 + cell / CELLS)].num()) << 16 | planes >> (1 + FALL_READ));
    }
    list[0] = list[1] + (curve["lifts"].nums()[0] << 16);
    for (int i = -1; i <= FALL_STEPS; i++) list.push_back((i < FALL_STEPS ? (u32)curve["coarse"][std::max(i, 0)].num() << 16 : 0) | 2 << (i + 1) >> 2);
    cells = c.constant(list) + 1, steps = cells + ALL + 1;
  }

  DEVICE Entry operator()(i32 top, i32 score, bool seen) const {
    const i32 past = (seen ? top + (FLOOR - 1) : 1 - FLOOR) - score, step = ::min(past >> FALL_STEP, seen * FALL_STEPS);
    const i32 cell = ::min(past, (past >> (FALL_STEP - FALL_READ)) & (CELLS - 1));
    return {past < 0 ? 0 : past - (step << FALL_STEP), __ldg(cells + ::max(step, 0) * CELLS + cell), __ldg(steps + (seen ? step : FALL_STEPS))};
  }
};

}  // namespace
}  // namespace super
