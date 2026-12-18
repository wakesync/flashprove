// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The public layout of bands (CALLS.md). Bands count in the order of the chunks' numbers.
//
#pragma once
#include "../transpose.cuh"

namespace far {

struct Layout {
  const u32 *list = nullptr;  // or none
  const i64 *chunks;          // of this card's slots
  u32 count, g, step;

  Layout() = default;
  Layout(Card &c, const Json &bufs) {
    if (!bufs.has("layout")) return;
    const std::vector<i64> all = c.config()["chunks"].nums();
    const i64 slots = c.config()["slots"].num();
    list = c.at<u32>(bufs["layout"]), chunks = c.constant(all.data() + c.id * slots, slots);
    count = c.buffer(bufs["layout"]).n, g = c.config()["g"].num(), step = c.config()["positions"].num() / g;
  }
  std::vector<u32> onHost(const Card &c) const {
    std::vector<u32> out(list ? count : 0);
    if (list) CUDA(cudaMemcpyAsync(out.data(), list, 4 * count, cudaMemcpyDefault, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
    return out;
  }
  // Of this card's tokens.
  DEVICE bool alive(u32 token) const { return !list || list[chunks[token / g / step] * step + token / g % step] % step == 0; }
};

}  // namespace far
