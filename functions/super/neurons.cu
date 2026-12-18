// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The experts' neurons. The first product's epilogue lays them and writes the second's operand.
//
// A token has many experts, so it stays on its card, and every card fetches every expert's weights once.
#include <numeric>
#include <utility>

#include "neurons.cuh"

namespace super {
namespace {

static_assert((CHAINED + 128) / LINK <= 127);

// A thread has four entries of either half of the lines.
__global__ void chain(Rows in, u32 *out) {
  const i64 at = blockIdx.x * blockDim.x + threadIdx.x, half = in.next / 8;
  u32 chains[4];
  UNROLL for (int i = 0; i < 4; i++) {
    auto digit = [&](int k) { return i8(((const u32 *)in.p)[k * half + at] >> 8 * i); };
    const i32 w[2] = {digit(0) + 256 * digit(2), digit(1) + 256 * digit(3)};
    i32 z = i8(w[0] - LINK * w[1]);  // so that both divisions are exact
    chains[i] = z & 255;
    UNROLL for (int t = 0; t < 2; t++) z = (w[t] - z) / LINK, chains[i] |= (z & 255u) << 8 * (t + 1);
  }
  floats::turnBytes(chains);
  UNROLL for (int t = 0; t < 3; t++) out[t * half + at] = chains[t];
}

// Notes lie by span, pick and position.
__global__ void listRows(const u32 *choice, Digits<23> shares, int tokens, u32 *counts, Row *lists) {
  const u32 at = (blockIdx.x * blockDim.y + threadIdx.y) * 32 + threadIdx.x, expert = choice[at];
  lists[expert * tokens + atomicAdd(counts + expert, 1)] = {(32 * blockIdx.x + threadIdx.x) * PICKS + threadIdx.y, shares[at]};
}

// Experts' weights come a bundle at a time.
constexpr int BUNDLE = 16;

using SharedUp = Up<SHARED, false, 2>;
using SharedDown = Down<false, 2>;

template <class RoutedUp, class RoutedDown, Clamp C> Step routed(Card &c, const Json &b) {
  const Json &config = c.config();
  const Rows latent(c, b["latent"]);
  const int length = config["latent"].num(), lines = config["neurons"].num(), picks = config["chosen"].num();
  const int experts = config["experts"].num(), owned = experts / c.cards, tokens = c.buffer(b["choice"]).n / picks, depth = latent.next / tokens;
  const i64 entries = (i64)tokens * length;
  const int bundle = std::gcd(owned, BUNDLE);
  const Table<planes(C)> total(c, b["total"], entries);
  const Digits<C.bits> gathered(c, b["gathered"]);
  const Digits<23> shares(c, b["share"]);
  u32 *choice = c.at<u32>(b["choice"]), *table = c.at<u32>(b["table"]), *signs = c.at<u32>(b["signs"]), *counts = c.scratch<u32>(experts);
  REQUIRE(length % 32 == 0 && lines % 128 == 0 && picks <= PICKS && c.buffer(b["table"]).n == (i64)tokens * picks * lines / 32 * RoutedUp::PLANES);

  struct Weights {
    const i8 *own;
    i64 each;  // bundle
    i8 *copy;
  };
  std::vector<Weights> weights;
  for (const char *role : {"w_up", "w_grade", "w_down"}) {
    const i64 each = c.buffer(b[role]).n / owned * bundle;
    weights.push_back({c.at<i8>(b[role]), each, c.scratch<i8>(each)});
  }
  i8 *inputs = c.scratch<i8>((i64)tokens * depth);
  u8 *operand = c.scratch<u8>(3 * roundUp(tokens, BAND) * lines);
  Row *rows = c.scratch<Row>(experts * tokens);
  i64 *totals = c.scratch<i64>(entries / 4 * 5);

  return [=, &c] {
    CUDA(cudaMemsetAsync(counts, 0, 4 * experts, c.stream));
    listRows<<<tokens / 32, dim3(32, picks), 0, c.stream>>>(choice, shares, tokens, counts, rows);
    c.barrier();
    const int *count = (const int *)c.fetch(counts, 4 * experts, true) + c.id * experts;
    CUDA(cudaMemsetAsync(totals, 0, 8 * entries / 4 * 5, c.stream));
    // Each card goes round the owners, beginning with itself.
    for (int i = 0; i < experts; i++) {
      const int e = (c.id * owned + i) % experts, owner = e / owned, round = e % owned / bundle;
      auto matrix = [&](const Weights &w) { return (owner == c.id ? w.own + round * w.each : w.copy) + e % bundle * (w.each / bundle); };
      for (const Weights &w : weights) {
        if (owner != c.id && e % bundle == 0) CUDA(cudaMemcpyAsync(w.copy, c.peer(w.own, owner) + round * w.each, w.each, cudaMemcpyDefault, c.stream));
      }
      if (!count[e]) continue;
      gather<<<count[e], 64, 0, c.stream>>>(rows + e * tokens, (const uint4 *)latent.p, (uint4 *)inputs, depth / 16);
      RoutedUp{{}, count[e], lines, table, operand, (const u8 *)matrix(weights[1]), rows + e * tokens, picks, signs}.run(c, inputs, matrix(weights[0]), depth);
      RoutedDown{{}, count[e], length / 4 * 5, totals, rows + e * tokens}.run(c, operand, matrix(weights[2]), lines);
    }
    layTotals<C><<<entries / 1024, 256, 0, c.stream>>>(totals, length / 4, total, gathered);
    c.barrier();
  };
}

}  // namespace

CALL(super_routed) { return routed<Up<ROUTED, true, 1>, Down<true, 1>, GATHERED>(c, j["bufs"]); }

SharedExpert::SharedExpert(Card &c, const Json &b, int tokens)
    : x(c, b["stream"]), up(c, b["w_shared_up"]), down(c, b["w_shared_down"]), width(x.next / tokens / CODE_BYTES), neurons(down.next / width),
      table(c.at<u32>(b["table"])), chained(c.scratch<i8>(down.next / 2 * 3)) {
  const i64 most = roundUp(std::min(tokens, AT_ONCE), BAND);
  operand = c.scratch<u8>(3 * most * neurons), sums = {c.scratch<u32>(most * lines()), c.scratch<i16>(most * lines())};
  REQUIRE(width % 16 == 0 && neurons % 128 == 0 && c.buffer(b["table"]).n == (i64)tokens * neurons / 32 * SharedUp::PLANES);
}

void SharedExpert::run(Card &c, i64 first, int tokens) const {
  if (first == 0) chain<<<down.next / 8 / 256, 256, 0, c.stream>>>(down, (u32 *)chained);
  SharedUp{{}, tokens, neurons, table + first * neurons / 32 * SharedUp::PLANES, operand}
      .run(c, x.p + first * CODE_BYTES * width, up.p, CODE_BYTES * width);
  SharedDown{{}, tokens, lines(), sums}.run(c, operand, chained, neurons);
}

}  // namespace super
