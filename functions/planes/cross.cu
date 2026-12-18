// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls that turn the layout of requests that are spread over the cards (WHOLE.md): ints_cross brings the sums of
// q, k and v from the tokens' cards to the heads' cards, and ints_back brings o home.
// WHOLE.md has the layout.
#include "../ints/linear.cuh"
#include "../ints/wide.cuh"
#include "common.cuh"

namespace ints::spread {
namespace {

// A card's lines are those of its key heads.
struct StoreAcross {
  Peers<i8> out;
  i64 stride;
  int lines, pitch, own, positions, cards, card;

  DEVICE StoreAcross tile(int, u32) const { return *this; }
  DEVICE void operator()(const i32 (&sums)[2][16], const Turn &turn) const {
    uint4 digits[6];
    toThreeDigits(sums[0], digits), toThreeDigits(sums[1], digits + 3);
    turn.forth(digits);
    const i64 row = turn.token + (turn.token / positions * (cards - 1) + card) * positions;
    UNROLL for (int half = 0; half < 2; half++) {
      const int line = turn.line + half * 128;
      i8 *to = out.p[line / own % cards] + row * pitch + line / (own * cards) * own + line % own;
      UNROLL for (int d = 0; d < 3; d++) {
        if (turn.live && line < lines) *(uint4 *)(to + d * stride) = digits[3 * half + d];
      }
    }
  }
};

// The card's lines come in runs of "own", so far apart.
__global__ void copyFirst(Digits first, Digits sums, u32 own, u32 apart) {
  for (int d = 0; d < 3; d++) sums.p[d * sums.n + sums.n / gridDim.x * blockIdx.x + threadIdx.x] = first.p[d * first.n + threadIdx.x / own * apart + threadIdx.x % own];
}

CALL(ints_cross) {
  const Json &config = c.config();
  const Digits features(c, j, "features");
  const int tokens = tokensOf(c), depth = features.n / tokens, keys = config["key_heads"].num() / c.cards * HEAD, own = keys;
  std::vector<Step> steps;
  for (std::string name : {"q", "k", "v"}) {
    const Digits sums(c, j, name + "_sum"), weights(c, j, "w" + name);
    if (!sums.count) continue;
    const StoreAcross store{c.peers(sums.p), sums.n, int(weights.n / depth), int(sums.n / tokens / c.cards), own, (int)config["positions"].num(), c.cards, c.id};
    REQUIRE(sums.count == 3 && depth % 16 == 0 && keys <= 1024 && store.lines == c.cards * store.pitch);
    steps.push_back([=, &c] { linear(c, {features.p, weights.p, tokens, store.lines, depth, depth}, store); });
  }
  steps.push_back([&c] { c.barrier(); });
  for (std::string name : {"k", "v"}) {
    Digits first(c, j, "first_" + name);
    if (!first.count || !j["bufs"].has(name + "_sum")) continue;
    first.p += c.id * own;
    steps.push_back([=, &c, sums = Digits(c, j, name + "_sum"), slots = config["slots"].num()] { copyFirst<<<slots, keys, 0, c.stream>>>(first, sums, own, own * c.cards); });
  }
  return [=, &c] {
    c.barrier();
    for (const Step &step : steps) step();
  };
}

// Two neighbouring threads have a run. Each turns the planes of one digit, and writes half of the entries.
__global__ void __launch_bounds__(256) sendBack(Table code, Peers<i8> out, i64 n, u32 heads, u32 own, u32 positions, u32 cards, u32 card, u32 slots, u32 runs) {
  const u32 first = gridDim.x / cards * card, run = ((blockIdx.x + first / slots) % gridDim.x * 256 + threadIdx.x) / 2, second = threadIdx.x % 2;  // Each begins with another home.
  const u32 head = run / runs % heads, token = run / runs / heads;
  alignas(16) u32 w[2][4], planes[8];
  UNROLL for (int i = 0; i < 2; i++) ((uint4 *)planes)[i] = __ldcs((const uint4 *)(code.p + code.offset<i64>(run)) + 2 * second + i);
  toPlanes(planes);
  UNROLL for (int i = 0; i < 8; i++) w[i / 4][i % 4] = planes[i] ^ BIAS;
  turnBytes(w[0]), turnBytes(w[1]);
  UNROLL for (int i = 0; i < 4; i++) {
    const u32 halves[2] = {w[i % 2][i / 2], w[i % 2][2 + i / 2]}, other = __shfl_xor_sync(~0u, second ? halves[0] : halves[1], 1);
    planes[i] = second ? other : halves[0], planes[4 + i] = second ? halves[1] : other;
  }
  const i64 home = token / (positions * cards) * positions + token % positions;
  i8 *to = out.p[token / positions % cards] + (home * heads * cards + (head / own * cards + card) * own + head % own) * 32 * runs + run % runs * 32 + 16 * second;
  UNROLL for (int d = 0; d < 2; d++) *(uint4 *)(to + d * n) = ((uint4 *)planes)[d];
}

CALL(ints_back) {
  const Table code(c, j, "code");
  const Digits o(c, j, "o");
  const int tokens = tokensOf(c), heads = o.n / HEAD / tokens / c.cards, own = c.config()["key_heads"].num() / c.cards, positions = c.config()["positions"].num();
  REQUIRE(code.width == 16 && o.count == 2);
  return [=, &c, out = c.peers(o.p)] {
    c.barrier();
    sendBack<<<o.n / 16 / 256, 256, 0, c.stream>>>(code, out, o.n, heads, own, positions, c.cards, c.id, tokens / positions, HEAD / 32);
    c.barrier();
  };
}

}  // namespace
}  // namespace ints::spread
