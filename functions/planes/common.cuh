// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the calls for long requests share.
#pragma once
#include "../ints/common.cuh"

namespace ints::spread {

// With "spread" among its far settings, a call works the card's own heads of whole requests (WHOLE.md).
struct Share {
  int parts, own, slots, positions, keyHeads;

  Share(const Card &c, const Json &j)
      : parts(j["args"]["far"].has("spread") ? c.cards : 1), own(c.id % parts), slots(c.config()["slots"].num()),
        positions(parts * c.config()["positions"].num()), keyHeads(c.config()["key_heads"].num() / parts) {}
  int tokens() const { return slots * positions; }

  // Its part of a list that has so many numbers a head.
  std::vector<i64> of(const Json &list, int each = 1) const {
    std::vector<i64> all = list.nums(), part;
    for (size_t i = 0; i < all.size(); i++)
      if (parts == 1 || i / (keyHeads * each) % parts == own) part.push_back(all[i]);
    return part;
  }
};

HD int paddingAfter(const Table &t, u32 run) { return run / t.skip % t.slots == t.slots - 1 ? t.rows - t.slots * t.width : 0; }

}  // namespace ints::spread
