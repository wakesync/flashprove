// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Which experts a token picks, and their shares (CALLS.md).
#include "../exact/linear.cuh"

namespace exact {
namespace {

constexpr int SCORE_GRID = std::ranges::min(CURVES.sigmoid.keys, {}, &Sigmoid::Key::exponent).exponent, RANK_TOP = 131, SHARE_GRID = -24, LEAST = -66;  // as in experts_format.py
using Key = Words<11>;
using Score = Words<6>;

struct alignas(16) RankWords {
  Key edge;
  Score total;
  Words<3> factor;
  Score under, over;
  u32 last[32], lower[32], spare[32], higher[32];
};

struct alignas(16) PickWords {
  Score score;
  Words<7> share;
  u32 rise, seat, rest;
};

struct Ranking {
  Codes<3> scores, ranks, shares;
  const u16 *bonus, *live, *scale;
  u32 pool, seats, picks;
  Key *bonuses;
  RankWords *words;
  PickWords *pickWords;
  u32 *choice, *share;

  DEVICE Number<3> score(u32 token, u32 seat) const {
    const Numbers x(SIGMOID, scores.cell(scores.source(token * seats + seat)));
    return numberOf<3>(i128((i64)x.size * x.rate) * x.E2, x.E1.e);
  }
  template <int N, int M> static DEVICE Words<N> onGrid(const Number<M> &x) { return x.m.template resized<N>() << (x.e - SCORE_GRID); }
};

__global__ void addBonuses(const Ranking r) {
  Key sum = wordsOf<11>(0);
  for (int i = 0; i < 4; i++) sum = sum + r.onGrid<11>(fromBf16(r.bonus[4 * threadIdx.x + i]));
  r.bonuses[threadIdx.x] = sum;
}

// The number of earlier threads that say yes. "words" gets all answers.
DEVICE u32 countBefore(bool yes, u32 *words) {
  const u32 lane = threadIdx.x % 32, warp = threadIdx.x / 32, own = words[warp] = __ballot_sync(~0u, yes);
  __syncthreads();
  return __reduce_add_sync(~0u, lane < warp ? __popc(words[lane]) : 0) + __popc(own % (1u << lane));
}

// A block takes a token, and a thread a seat. The edge is found bit by bit. A bit counts where the keys that may still be it differ.
__global__ void __launch_bounds__(1024) rankKeys(const Ranking *ranking) {
  __shared__ u32 some[11], all[11], level[34], chosen[32], last;
  __shared__ Key edge;
  const Ranking &r = *ranking;
  const u32 token = blockIdx.x, seat = threadIdx.x;
  if (seat < 34) level[seat] = some[seat % 11] = 0, all[seat % 11] = ~0u;
  const u32 live = __syncthreads_count(seat < r.picks && r.live[seat] & 0x7fff);
  bool open = seat < r.pool, above = false;
  Key key = r.onGrid<11>(r.score(token, seat)) + (open ? r.bonuses[seat] : wordsOf<11>(-1) << -SCORE_GRID);
  u32 wanted = live;
  UNROLL for (int l = 10; l >= 0; l--) {
    const u32 word = key.w[l] ^ u32(l == 10) << 31, any = __reduce_or_sync(~0u, open ? word : 0), every = __reduce_and_sync(~0u, open ? word : ~0u);
    if (seat % 32 == 0) atomicOr(some + l, any), atomicAnd(all + l, every);
    __syncthreads();
#pragma unroll 1
    for (u32 differ = some[l] ^ all[l], bit = 1u << 31; bit; bit /= 2) {
      const bool one = (word & differ & bit) && open;
      const u32 ones = __syncthreads_count(one), few = ones < wanted || !(differ & bit);
      wanted -= few * ones, above |= one & few, open &= one ^ few;
    }
  }
  const u32 tied = countBefore(open, level);
  if (open && tied + 1 == wanted) edge = key, last = seat;
  const u32 pick = countBefore(above |= open && tied < wanted, chosen);
  if (above) r.choice[token * r.picks + pick] = seat;
  if (seat >= live && seat < r.picks) r.choice[token * r.picks + seat] = r.pool - 1;
  if (seat < r.pool) key = key - edge;
  r.ranks.put(token * r.seats + seat, r.ranks.encode<EITHER>(token * r.seats + seat, Number<11>{key, SCORE_GRID}));

  if (seat >= 32) return;
  RankWords &w = r.words[token];
  const u32 below = __funnelshift_lc(~0u, 0, max(int(last - 32 * seat), 0)), from = min(seat + (last + 1) / 32, 32);
  w.last[seat] = u32(seat == last / 32) << last % 32, w.lower[seat] = level[seat] & below, w.spare[seat] = ~level[seat] & below;
  w.higher[seat] = __funnelshift_r(level[from], level[from + 1], last + 1);
  if (!seat) w.edge = edge + (wordsOf<11>(1) << (RANK_TOP - SCORE_GRID));
}

// A warp takes a token, and a lane a pick.
__global__ void __launch_bounds__(128) sharePicks(const Ranking *ranking) {
  const Ranking &r = *ranking;
  const u32 token = blockIdx.x * 4 + threadIdx.x / 32, lane = threadIdx.x % 32, there = lane < r.picks, at = token * r.picks + lane * there;
  const u32 seat = r.choice[at], before = __shfl_up_sync(~0u, seat, 1), live = there && r.live[lane] & 0x7fff;
  const Number<3> score = r.score(token, seat);
  Score total = live ? r.onGrid<6>(score) : wordsOf<6>(0);
  UNROLL for (int by = 1; by < 32; by *= 2) {
    Score other;
    UNROLL for (int l = 0; l < 6; l++) other.w[l] = __shfl_xor_sync(~0u, total.w[l], by);
    total = total + other;
  }
  total = total + (wordsOf<6>(1) << (LEAST - SCORE_GRID));
  Score rest = wordsOf<6>(1) << (LEAST - SCORE_GRID - 1);
  Words<3> factor = wordsOf<3>(0);
#pragma unroll 1
  for (int left = 1 - SHARE_GRID - LEAST; left--;) {
    const Score less = (rest = rest + rest) - total;
    factor = factor + factor;
    if (!less.fill()) rest = less, factor.w[0]++;
  }
  if (RankWords &w = r.words[token]; !lane) w.total = total, w.factor = factor, w.under = rest, w.over = total - rest - wordsOf<6>(1);

  const Code<3> code = r.shares.encode<STORE>(128 * token + lane, fromBf16(there * r.scale[lane]) * Number<3>{factor, SHARE_GRID} * score);
  UNROLL for (int i = 0; i < 128; i += 32) r.shares.put(128 * token + lane + i, i ? Code<3>{wordsOf<3>(0), r.shares.site.last, {0, 0}} : code);
  if (!there) return;
  const Number<1> share = fromBf16(r.share[at] = bf16Of(code));
  r.pickWords[at] = {r.onGrid<6>(score), share.m.resized<7>() << (share.e - GRID), lane ? seat - before - live : seat, seat * live};
}

// A block lays one pick of 32 tokens.
__global__ void __launch_bounds__(128) layPicks(const u32 *choice, u32 rows, u32 *table) {
  __shared__ u32 planes[1024];
  for (u32 i = threadIdx.x; i < rows; i += 128) planes[i] = 0;
  __syncthreads();
  if (threadIdx.x < 32) atomicOr(planes + choice[(32 * blockIdx.y + threadIdx.x) * gridDim.x + blockIdx.x], 1u << threadIdx.x);
  __syncthreads();
  for (u32 i = threadIdx.x; i < rows; i += 128) table[i64(blockIdx.y * gridDim.x + blockIdx.x) * rows + i] = planes[i];
}

}  // namespace

CALL(experts_rank) {
  Normed n{c, j["bufs"]};
  const Json &b = n.b, &keys = c.config()["sigmoid_keys"];
  REQUIRE(keys.size() == Sigmoid::KEYS);
  for (auto *own = &CURVES.sigmoid.keys->start; const Json &key : keys)
    for (i64 x : key.nums()) REQUIRE(x == *own++);
  const Scaled logits = n.times({"sorter"})[0];
  const u32 tokens = n.tokens, pool = logits.sums.w.outputs, seats = roundUp(pool, 128), picks = c.config()["chosen"].num(), rows = roundUp(pool, 4);
  Matrix row = logits.sums.w;
  row.outputs = seats, n.steps.push_back(coding(c, tokens, row, Projection<SIGMOID, 3>{logits, {c, b, "score_", "sigmoid"}}));
  const Ranking r{{c, b, "score_", "sigmoid"}, {c, b, "rank_", "rank"}, {c, b, "share_", "share"}, c.at<u16>(b["bonus"]), c.at<u16>(b["live"]), c.at<u16>(b["scale"]), pool, seats, picks,
                  c.scratch<Key>(pool), c.at<RankWords>(b["words"]), c.at<PickWords>(b["pick_words"]), c.at<u32>(b["choice"]), c.at<u32>(b["share"])};
  REQUIRE(seats <= 1024 && picks <= 32 && r.ranks.n == tokens * seats && r.shares.n == tokens * 128 && c.buffer(b["picks"]).n == tokens / 32 * picks * rows);
  REQUIRE(4 * c.buffer(b["words"]).n == tokens * sizeof(RankWords) && 4 * c.buffer(b["pick_words"]).n == tokens * picks * sizeof(PickWords));
  n.steps.push_back([=, &c, copy = c.constant(&r, 1), table = c.at<u32>(b["picks"])] {
    r.ranks.clear(c), r.shares.clear(c);
    addBonuses<<<1, pool, 0, c.stream>>>(r), rankKeys<<<tokens, seats, 0, c.stream>>>(copy), sharePicks<<<tokens / 4, 128, 0, c.stream>>>(copy);
    layPicks<<<dim3(picks, tokens / 32), 128, 0, c.stream>>>(r.choice, rows, table);
  });
  return inTurn(n.steps);
}

}  // namespace exact
