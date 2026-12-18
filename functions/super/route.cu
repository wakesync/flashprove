// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The router: which experts a token takes, and their shares.
#include "gadgets.cuh"
#include "linear.h"

namespace super {
namespace {

constexpr int MOST_EXPERTS = 512, SCORE = SIGMOID.unit + 1;
using Sigmoid = Straight<SIGMOID>;

struct Router {
  int experts;
  const i64 *sums;
  Digits<7> scale;
  Digits<23> bonus;
  Sigmoid sigmoid;
  int room, each, apart;  // In a room for more experts, those of each card are numbered so much further apart.

  DEVICE Bits<Sigmoid::PLANES> lay(i64 token, int expert, i64 &score, i64 &key) const {
    auto planes = sigmoid.lay(scale[expert] * sums[token * experts + expert], score);
    key = room * (score + bonus[expert] * (1 << BONUS)) - (expert + expert / each * apart);
    return planes;
  }
};

// A warp takes a token, and finds the last chosen key bit by bit.
__global__ void choose(Router r, int picks, i64 *edges, u32 *choice) {
  int token = blockIdx.x * 4 + threadIdx.x / 32, lane = threadIdx.x % 32;
  i64 keys[MOST_EXPERTS / 32], edge = -(1ll << MARGIN);
  UNROLL for (int i = 0; i < MOST_EXPERTS / 32; i++) {
    i64 score;
    keys[i] = edge;
    if (32 * i + lane < r.experts) r.lay(token, 32 * i + lane, score, keys[i]);
  }
  for (i64 step = 1ll << MARGIN; step; step /= 2) {
    int above = 0;
    UNROLL for (i64 key : keys) above += key >= edge + step;
    if (__reduce_add_sync(~0u, above) >= picks) edge += step;
  }
  int pick = token / 32 * picks;
  UNROLL for (int i = 0; i < MOST_EXPERTS / 32; i++) {
    u32 chosen = __ballot_sync(~0u, keys[i] >= edge);
    if (keys[i] >= edge) choice[(pick + __popc(chosen % (1u << lane))) * 32 + token % 32] = 32 * i + lane;
    pick += __popc(chosen);
  }
  edges[token] = edge;
}

// A warp takes one expert for 32 tokens.
__global__ void margins(Router r, const i64 *edges, Table<Sigmoid::PLANES + MARGIN + 1> table, Digits<SCORE> scores, Table<MARGIN + 1> words) {
  int token = 32 * blockIdx.y + threadIdx.x % 32, expert = 8 * blockIdx.x + threadIdx.x / 32;
  i64 at = ((i64)blockIdx.y * r.experts + expert) * 32 + token % 32, score, key;
  auto planes = r.lay(token, expert, score, key);
  table.store(at, planes + field<MARGIN + 1>(key - edges[token] + (1ll << MARGIN)));
  put(scores, at, score);
  if (expert == 0) words.store(token, field<MARGIN + 1>(edges[token] + (1ll << MARGIN)));
}

constexpr int TOTAL = SIGMOID.unit + 5;
using Picks = Table<SCORE + EXPERT_SCALE + 1 + SHARE.total + 1>;
using Ratios = Table<RATIO_BITS + 2 * TOTAL>;

// A warp takes one pick of 32 tokens.
__global__ void __launch_bounds__(1024) shares(int experts, const u32 *choice, Digits<SCORE> scores, Digits<15> scales, Digits<39> steps,
                                               Picks words, Ratios ratios, Digits<23> out) {
  __shared__ u32 all[32][32];
  const int token = 32 * blockIdx.x + threadIdx.x, at = 32 * (blockIdx.x * blockDim.y + threadIdx.y) + threadIdx.x, expert = choice[at];
  const i64 score = all[threadIdx.y][threadIdx.x] = scores[((i64)blockIdx.x * experts + expert) * 32 + threadIdx.x];
  __syncthreads();
  u64 total = 0, step = steps[token], ratio;
  for (int pick = 0; pick < blockDim.y; pick++) total += all[pick][threadIdx.x];
  const auto division = divided<RATIO_BITS, TOTAL>(step * step << RATIO, total, ratio);
  if (threadIdx.y == 0) ratios.store(token, division);
  i32 scale = scales[expert], share;
  words.store(at, field<SCORE>(score) + field<EXPERT_SCALE + 1>(scale + (1 << EXPERT_SCALE)) + rounded<SHARE>((i64)ratio * score * scale, share));
  put(out, at, share);
}

}  // namespace

CALL(super_route) {
  const Json &b = j["bufs"];
  Rows x(c, b["stream"]), w(c, b["w_router"]);
  int width = c.config()["width"].num(), experts = c.config()["experts"].num(), picks = c.config()["chosen"].num();
  int tokens = c.buffer(b["stream"]).n / width, room = j["args"]["room"].num(experts);
  REQUIRE(experts <= MOST_EXPERTS && experts % 8 == 0);
  Digits<SCORE> scores(c, b["score"]);
  i64 *sums = c.scratch<i64>(scores.n);
  i64 *edges = c.scratch<i64>(tokens);
  Router router{experts, sums, {c, b["w_router_scale"]}, {c, b["w_bonus"]}, {c, "sigmoid"}, room, experts / c.cards, (room - experts) / c.cards};
  Table<Sigmoid::PLANES + MARGIN + 1> table(c, b["table"], scores.n);
  Table<MARGIN + 1> words(c, b["words"], tokens);
  u32 *choice = c.at<u32>(b["choice"]);
  return [=, &c] {
    linear(c, x, w, tokens, experts, width, sums);
    choose<<<tokens / 4, 128, 0, c.stream>>>(router, picks, edges, choice);
    margins<<<dim3(experts / 8, tokens / 32), 256, 0, c.stream>>>(router, edges, table, scores, words);
  };
}

CALL(super_shares) {
  const Json &b = j["bufs"];
  Digits<SCORE> scores(c, b["score"]);
  Digits<39> steps(c, b["step"]);
  int tokens = steps.n, experts = scores.n / tokens, picks = c.config()["chosen"].num();
  Picks words(c, b["words"], tokens * picks);
  Ratios ratios(c, b["ratio"], tokens);
  Digits<15> scales(c, b["w_expert_scale"]);
  Digits<23> out(c, b["share"]);
  const u32 *choice = c.at<u32>(b["choice"]);
  return [=, &c] { shares<<<tokens / 32, dim3(32, picks), 0, c.stream>>>(experts, choice, scores, scales, steps, words, ratios, out); };
}

}  // namespace super
