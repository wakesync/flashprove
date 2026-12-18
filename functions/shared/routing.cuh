// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Tables stay on their token's card, so a routed token's row visits its expert and the
// residues of its sums come back.
#pragma once
#include "padding.h"
#include "planes.cuh"
#include "product.cuh"

namespace floats {

// Some of one expert's tokens. Rows from end[k - 1] to end[k] are card k's, and lie at row + offset[k] in its order.
struct Visit {
  int expert, end[MAX_CARDS], offset[MAX_CARDS];

  // Where a row's token has its bytes, in a buffer of its own card.
  DEVICE u8 *find(int row, const Peers<u32> &order, const Peers<u8> &buffer, i64 bytes) const {
    const u32 *token = nullptr;
    u8 *p = nullptr;
    UNROLL for (int k = MAX_CARDS - 1; k >= 0; k--) {
      if (row < end[k]) token = order.p[k] + row + offset[k], p = buffer.p[k];
    }
    return p + *token * bytes;
  }
};

// Sorts a card's tokens by expert, and shares out the experts' work.
class Routing {
  Card &c;
  const u32 *choice;
  int tokens, picks = 0, live = 0;
  u32 *counts;

 public:
  const int experts;
  u32 *const order;

  Routing(Card &c, const Json &choice);
  // A token has a row for each pick, and the first "live" of these are worked, among so many rows at a time.
  Routing(Card &c, const Json &choice, int experts, int rows, int picks, int live);
  std::vector<Visit> visits(i64 first = 0) const;  // this card's; together
  static constexpr int LARGEST_VISIT = 2048;
};

inline const std::string PARTS[2] = {"", "routed_"};

}  // namespace floats
