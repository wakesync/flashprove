// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Super's routed experts for a step's few rows. The weights stay on their card: rows go to them, and totals come back.
#include "../functions/super/neurons.cuh"

namespace super {
namespace {

using RoutedUp = Up<ROUTED, true, 1, false>;
using RoutedDown = Down<true, 1>;

// A block has a span of one card's rows. It copies them, and lists their picks among this card's experts.
__global__ void collect(Peers<const u32> choices, Peers<u8> shares, Peers<const uint4> rows, int pieces, u32 first, u32 owned,
                        uint4 *out, u32 *counts, Row *lists) {
  const int card = blockIdx.y, span = card * gridDim.x + blockIdx.x, thread = threadIdx.y * 32 + threadIdx.x, threads = 32 * blockDim.y;
  const u32 at = blockIdx.x * threads + thread, expert = choices.p[card][at] - first;
  if (expert < owned) {
    const i32 share = Digits<23>(shares.p[card], gridDim.x * threads)[at];
    lists[expert * 32 * gridDim.x * gridDim.y + atomicAdd(counts + expert, 1)] = {(32 * span + threadIdx.x) * PICKS + threadIdx.y, share};
  }
  for (int i = thread; i < 32 * pieces; i += threads) out[32 * span * pieces + i] = rows.p[card][32 * blockIdx.x * pieces + i];
}

__global__ void bringHome(Peers<i64> totals, int cards, i64 *out) {
  const int at = blockIdx.x * blockDim.x + threadIdx.x;
  i64 sum = 0;
  UNROLL for (int k = 0; k < MAX_CARDS; k++) {
    if (k < cards) sum += totals.p[k][at];
  }
  out[at] = sum;
}

}  // namespace

CALL(cached_super_routed) {
  const Json &b = j["bufs"], &config = c.config();
  const Rows latent(c, b["latent"]);
  const int length = config["latent"].num(), lines = config["neurons"].num(), picks = config["chosen"].num(), owned = config["experts"].num() / c.cards;
  const int tokens = c.buffer(b["choice"]).n / picks, all = tokens * c.cards, depth = latent.next / tokens, strands = length / 4 * 5;
  const Digits<GATHERED.bits> gathered(c, b["gathered"]);
  const Digits<23> shares(c, b["share"]);
  const u32 *choice = c.at<u32>(b["choice"]);
  const i8 *up = c.at<i8>(b["w_up"]), *down = c.at<i8>(b["w_down"]);
  const u8 *grades = c.at<u8>(b["w_grade"]);
  u32 *counts = c.scratch<u32>(owned);
  uint4 *collected = c.scratch<uint4>((i64)all * depth / 16);
  i8 *inputs = c.scratch<i8>((i64)all * depth);
  u8 *operand = c.scratch<u8>(3 * roundUp(all, BAND) * lines);
  Row *rows = c.scratch<Row>(owned * all);
  i64 *totals = c.scratch<i64>((i64)all * strands), *home = c.scratch<i64>(tokens * strands);
  REQUIRE(length % 32 == 0 && lines % 128 == 0 && picks <= PICKS);

  return [=, &c] {
    CUDA(cudaMemsetAsync(counts, 0, 4 * owned, c.stream));
    CUDA(cudaMemsetAsync(totals, 0, 8ll * all * strands, c.stream));
    c.barrier();
    collect<<<dim3(tokens / 32, c.cards), dim3(32, picks), 0, c.stream>>>(c.peers(choice), c.peers(shares.p), c.peers((const uint4 *)latent.p), depth / 16,
                                                                          c.id * owned, owned, collected, counts, rows);
    const int *count = (const int *)c.fetch(counts, 4 * owned, true) + c.id * owned;
    for (i64 e = 0; e < owned; e++) {
      if (!count[e]) continue;
      gather<<<count[e], 64, 0, c.stream>>>(rows + e * all, collected, (uint4 *)inputs, depth / 16);
      RoutedUp{{}, count[e], lines, nullptr, operand, grades + e * lines, rows + e * all, picks}.run(c, inputs, up + e * lines * depth, depth);
      RoutedDown{{}, count[e], strands, totals, rows + e * all}.run(c, operand, down + e * strands * lines, lines);
    }
    c.barrier();
    bringHome<<<tokens * strands / 256, 256, 0, c.stream>>>(c.peers(totals + c.id * tokens * strands), c.cards, home);
    layTotals<GATHERED><<<tokens * length / 1024, 256, 0, c.stream>>>(home, length / 4, {}, gathered);
    c.barrier();
  };
}

}  // namespace super
