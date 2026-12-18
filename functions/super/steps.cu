// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The words of each token and head (steps.py).
#include "linear.h"
#include "steps.cuh"

namespace super {
namespace {

// A thread takes one head through a slot.
__global__ void __launch_bounds__(32) walkKernel(Heads h) {
  const int head = blockIdx.x * 32 + threadIdx.x;
  if (head >= h.heads) return;
  State *states = h.states + blockIdx.y * h.positions * h.heads + head;
  Walk walk;
  for (int first = 0; first < h.positions; first += 32, states += 32 * h.heads) {
    if (h.starts.at((blockIdx.y * h.positions + first) / 32)) walk.depth = -STRIDE, walk.total = 0;
    Given given[32];
    UNROLL for (int t = 0; t < 32; t++) given[t] = *(Given *)(states + t * h.heads);
    UNROLL for (int t = 0; t < 32; t++) states[t * h.heads] = walk.step(h, given[t]);
  }
}

// The same through the chunks of a request.
template <bool LOW> __global__ void __launch_bounds__(32) walkFar(Heads h) {
  const int members = h.heads / h.groups, request = blockIdx.x;
  if (threadIdx.x >= members) return;
  Walk walk;
  for (int number = request * h.far.chunks; number < (request + 1) * h.far.chunks; number++) {
    State *states = h.states + h.far.slot(number) * h.positions * h.heads + h.far.group(number) * members + threadIdx.x;
    for (int first = 0; first < h.positions; first += 32, states += 32 * h.heads) {
      Given given[32];
      UNROLL for (int t = 0; t < 32; t++) given[t] = *(Given *)(states + t * h.heads);
      UNROLL for (int t = 0; t < 32; t++) states[t * h.heads] = walk.step<LOW>(h, given[t]);
    }
  }
}

}  // namespace

CALL(super_step_sums) {
  const Json &b = j["bufs"];
  const int heads = c.config()["heads"].num(), tokens = c.buffer(b["sums"]).n / heads, length = c.buffer(b["lines"]).n / heads;
  return [=, &c, stream = Rows(c, b["stream"]), lines = Rows(c, b["lines"]), sums = c.at<i32>(b["sums"])] {
    linear(c, stream, lines, tokens, heads, length, sums);
  };
}

CALL(super_steps) {
  return stepsAround<true>(c, j, [&](const Heads &h, auto low) -> Step {
    if (h.far.chunks) return [=, &c] { walkFar<(low > 0)><<<2 * h.groups / h.far.chunks, 32, 0, c.stream>>>(h); };
    const dim3 blocks(ceilDiv(h.heads, 32), c.buffer(j["bufs"]["sums"]).n / h.heads / h.positions);
    return [=, &c] { walkKernel<<<blocks, 32, 0, c.stream>>>(h); };
  });
}

}  // namespace super
