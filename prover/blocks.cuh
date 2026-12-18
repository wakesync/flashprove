// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Rows of a commitment that are gathered from blocks of other buffers (MACHINE.md section 5).
#pragma once
#include "machine.h"

// Lines of bytes. Its numbers count places, which are runs of "width" entries.
struct Gathered {
  static constexpr int DIMS = 8;
  const i8 *p;
  i64 digitStride, s[DIMS];
  u32 first, last, dims, len, digits, odd, n[DIMS], to[DIMS];

  // The line at this place, or null.
  __device__ const i8 *line(u32 place) const {
    if (place < first || place > last) return nullptr;
    const i8 *at = p;
    place -= first;
    for (u32 d = 0; d < dims; d++) {
      const u32 i = place / to[d];
      if (i >= n[d]) return nullptr;
      at += i * s[d], place -= i * to[d];
    }
    return place ? nullptr : at;
  }
};

// Sorted by their first place. Only neighbours interleave.
struct Gathering {
  const Gathered *blocks;
  u32 count, width;

  __device__ const i8 *find(u32 place, const Gathered *&block) const {
    u32 at = 0;
    for (u32 left = count; left > 1; left -= left / 2) at += left / 2 * (blocks[at + left / 2].first <= place);
    const i8 *line = count ? (block = blocks + at)->line(place) : nullptr;
    return line || !at ? line : (block = blocks + at - 1)->line(place);
  }
};

struct Blocks {
  struct Row {
    i64 len = 0;  // up to its last block's end
    int digits = 0;
  };
  std::vector<Gathered> blocks;
  std::vector<Row> rows;
  i64 len, width;

  Blocks(Card &c, const Json &part);
  // Those that meet some places.
  Gathering within(const Gathered *all, i64 first, i64 end) const;
  // The step sets to[d digitStride + r pitch + i] to digit d of entry from + r len + i, for i < pitch, with 0 from i = take on.
  Step gather(Card &c, i8 *to, int digits, i64 digitStride, i64 count, i64 pitch, i64 take, i64 from) const;
  // Makes all lines whole and aligned, by a copy of those that aren't.
  Step fillLines(Card &c);
  // Removes the blocks that are evaluated in place. The step adds their share of the rows' values, on (row, point).
  std::vector<Gathered> takeLarge(Card &c);
  Step evaluate(Card &c, const std::vector<Gathered> &large, u32 t, const Fe *points, Fe *values) const;

 private:
  void measureRows();
};
