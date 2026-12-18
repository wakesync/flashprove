// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the calls need for the wide frame (wide.py).
#pragma once
#include "common.cuh"
#include "padding.h"

namespace ints {

// Without this option the calls also work the weights that a model leaves at zero, or repeats.
inline bool skipsPadding(const Card &c) { return c.option("padding") == "skip"; }

inline bool isSkipped(const Card &c, const Json &weights) {
  const Json &padding = skippedPadding(c, weights);
  return padding.has("blocks") && std::ranges::max(padding["blocks"].nums()) < 0;
}

// The zeros that may be skipped at the end of a matrix's lines (dimension 0) or columns (1).
inline int spareOf(const Card &c, const Json &weights, int dimension) {
  const Json &padding = skippedPadding(c, weights);
  return padding.has("own") ? padding["room"][dimension].num() - padding["own"][dimension].num() : 0;
}

// k and v repeat after so many heads.
inline int keyHeadsOf(const Card &c, const Json &j, int all) {
  return skipsPadding(c) && !j["args"]["joined"].flag() ? j["args"]["key_heads"].num(all) : all;
}

// A number for each row, or without a list the same for all.
struct Factors {
  u32 fixed = 1;
  u32 *list = nullptr;

  DEVICE u32 operator[](u32 row) const { return list ? list[row] : fixed; }
};

// The factors of a further norm, by token and head, and the step that finds them from the sums. An idle norm has no squares.
std::pair<Factors, Step> normFactors(Card &c, const Json &j, const std::string &name, const Digits &sums, int heads, bool idle);

inline void clear(Card &c, const Digits &x) {
  if (x.count) CUDA(cudaMemsetAsync(x.p, 0, x.count * x.n, c.stream));
}

}  // namespace ints
