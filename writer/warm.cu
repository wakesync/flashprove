// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// q of a layer that doesn't turn, in a class's rooms past a chunk. It follows functions/menu/far_model.py.
#include "../functions/ints/common.cuh"

namespace ints {
namespace {

__global__ void warmQueries(Digits sums, Digits q, const i64 *scale, const i64 *warmth, const u32 *places, u32 chunk, u32 from, int shift) {
  const i64 head = blockIdx.y, at = (blockIdx.x * (i64)gridDim.y + head) * HEAD + threadIdx.x;
  const i128 y = (i128)(scale[head * (HEAD / 2) + threadIdx.x % (HEAD / 2)] * warmth[(places[blockIdx.x] + from) / chunk]) * sums[at];
  q.set(at, (y >> (shift - 1)) + 1 >> 1);
}

CALL(cached_warm) {
  const Json &args = j["args"];
  const Digits sums(c, j, "q_sum"), q(c, j, "q");
  const int rows = tokensOf(c), chunk = c.config()["chunk"].num(), from = c.config()["warm_from"].num();
  REQUIRE(sums.n == q.n && q.n == (i64)args["scale"].size() * 2 * rows && (i64)args["warmth"].size() * chunk >= c.config()["longest"].num() + from);
  return [=, &c, scale = c.constant(args["scale"].nums()), warmth = c.constant(args["warmth"].nums()), places = c.at<u32>(j["bufs"]["places"]), shift = (int)args["shift"].num()] {
    warmQueries<<<dim3(rows, q.n / rows / HEAD), HEAD, 0, c.stream>>>(sums, q, scale, warmth, places, chunk, from, shift);
  };
}

}  // namespace
}  // namespace ints
