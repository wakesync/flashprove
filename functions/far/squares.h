// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What an epilogue of squares.cuh sees.
//
#pragma once
#include "../transpose.cuh"

namespace far {

constexpr int SIDE = 256;

// In squares. The count is at least 1. Only the first "depth" entries of a line count.
struct Strip {
  int kept, first, count, depth;
};

// A square, and the part of its lines that counts. The start is a multiple of the product's slice.
struct Visit {
  int kept, passing, start, depth;
};

template <class End> DEVICE Visit visitOf(const End &end, const Strip &strip, int at) {
  if constexpr (requires { end.visit(strip, at); }) {
    return end.visit(strip, at);
  } else {
    return {strip.kept, strip.first + at, 0, strip.depth};
  }
}

struct Nothing {};

// One thread's part of a square. Four neighbouring threads have the same kept lines.
template <class End> struct Square {
  i32 sums[2][64];  // of a float, its bits
  int strip;
  bool opens, closes;  // its strip
  int firstKept, firstPassing;
  const typename End::Column *columns;
  const typename End::Table &table;

  HD int kept(int e) const { return firstKept + 8 * e; }
  HD int passing(int i) const { return firstPassing + i / 16 * 64 + i % 16; }
};

}  // namespace far
