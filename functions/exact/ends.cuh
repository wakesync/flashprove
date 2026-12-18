// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The numbers of ends.py.
#pragma once
#include "codes.cuh"

namespace exact::ends {

constexpr int NORM_GRID = -148, UNIT = 10, DROP = 272, CARRIED = 100;
constexpr int LEVEL_LIMBS = 20, LEVEL_GRID = -416, LOGIT_LIMBS = 28, FINER = 17, LOGIT_GRID = -UNIT - 32 * FINER, CEILING_LIMBS = 12;

// A hashed number has this bit flipped.
HD u32 topBit(int limb, int limbs) { return u32(limb == limbs - 1) << 31; }
template <int N> HD Words<N> flipped(Words<N> x) { return x.w[N - 1] ^= 1u << 31, x; }

// A normed input.
struct Rows {
  const u16 *x, *gain;
  const u32 *factors;
  int count, width;

  // Without a gain it is normed already.
  Rows(Card &c, const Json &bufs) : x(c.at<u16>(bufs["in"])), width(bufs.has("gain") ? c.buffer(bufs["gain"]).n : c.config()["width"].num()) {
    count = c.buffer(bufs["in"]).n / width;
    if (bufs.has("gain")) gain = c.at<u16>(bufs["gain"]), factors = c.at<u32>(bufs["factor"]);
    else gain = c.constant(std::vector<u16>(width, 0x3f80)), factors = c.constant(std::vector<u32>(count, 8192 - 65536 * (NORM_GRID + 13)));
  }
};

}  // namespace exact::ends
