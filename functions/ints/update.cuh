// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The products that add to the stream, with weights of up to ten bits.
#pragma once
#include "wide.cuh"

namespace ints {

// Rows on any card. A row's number is MAX_CARDS x its index there + the card.
struct Rows {
  const u32 *numbers;  // or null, if rows are this card's and in order
  const i64 *distances;

  DEVICE i64 offset(u32 i, int length) const {
    return numbers ? distances[numbers[i] % MAX_CARDS] + (i64)(numbers[i] / MAX_CARDS) * length : (i64)i * length;
  }
};

// A matrix of so many channels and inputs, with three lines to four of bytes: w[t] = z[t] + 5 z[t + 1].
struct Chains {
  static constexpr int CHANNELS = 192, LINES = 256;  // of a tile
  i8 *z;
  int channels, inputs;

  int lines() const { return ceilDiv(channels, CHANNELS) * LINES; }
  size_t bytes() const { return (size_t)lines() * inputs; }
  void fill(Card &c, const Digits &w, int pitch) const;
};

// These rows of out = factor x weight x (the sums + offsets) + keep x the same rows of before + those of earlier.
// Any of the addends may be absent.
struct Update {
  Digits out, before, earlier;
  int width;
  u32 keep;
  Rows rows;
  Factors factors;
  u32 weight = 1;
  u32 loudGroup, loud;  // With three digits: a group, not the first, that counts so often. Only zero weights follow it.
  const u32 *carries;   // With two: keep for each row.
  const int *offsets;

  // x has two or three digits, in rows that lie a pitch apart.
  void operator()(Card &c, const Digits &x, int tokens, int pitch, const Chains &w) const;
};

}  // namespace ints
