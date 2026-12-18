// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The mark on a refused row.
#pragma once
#include "../transpose.cuh"

namespace far {

// Marks a row that this program can't prove (Marks in machine.h).
struct Refusal {
  Marks *all;
  u32 card, mark;

  Refusal() = default;
  Refusal(Card &c) : all(marks), card(c.id), mark(markFor("refused")) {
    REQUIRE(c.config()["slots"].num() * c.config()["positions"].num() <= 32 * Marks::SPANS);
  }
  // The token counts through all of this card's slots.
  DEVICE void operator()(u32 token) const { all->spans[card][token / 32] = mark, all->any = 1; }
};

}  // namespace far
