// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Which card works which of an expert's tokens.
#include "routing.cuh"

namespace floats {
namespace {

// Making the residues of an expert's weights takes as long as so many rows, on its own card and on another.
constexpr int AT_HOME = 420, ABROAD = 700;
constexpr int TILE = 128, POOL = 1024;

template <int MOST> __global__ void __launch_bounds__(1024) sortTokens(const u32 *choice, int tokens, int experts, u32 *counts, u32 *order, u32 picks, u32 live) {
  __shared__ u32 count[MOST], next[MOST];
  auto works = [&](int t) { return MOST == EXPERTS || t % picks < live; };
  if (threadIdx.x < experts) count[threadIdx.x] = 0;
  __syncthreads();
  for (int t = threadIdx.x; t < tokens; t += blockDim.x) atomicAdd(count + choice[t] % experts, works(t));
  __syncthreads();
  if (threadIdx.x < experts) {
    u32 before = 0;
    for (int e = 0; e < threadIdx.x; e++) before += count[e];
    next[threadIdx.x] = before, counts[threadIdx.x] = count[threadIdx.x];
  }
  __syncthreads();
  for (int t = threadIdx.x; t < tokens; t += blockDim.x)
    if (works(t)) order[atomicAdd(next + choice[t] % experts, 1)] = t;
}

struct Share {
  int expert, first, rows;
};

// Each card starts with its own experts. The busiest then gives rows to the idlest for as long as that pays.
std::vector<std::vector<Share>> shareOut(const std::vector<int> &rows, int cards) {
  std::vector<std::vector<Share>> shares(cards);
  std::vector<int> load(cards);
  for (int e = 0, held = rows.size() / cards; e < (int)rows.size(); e++) {
    shares[e / held].push_back({e, 0, rows[e]}), load[e / held] += rows[e] ? AT_HOME + std::max<int>(roundUp(rows[e], TILE), 2 * TILE) : 0;
  }
  for (size_t step = 0; step < rows.size(); step++) {
    auto [idlest, busiest] = std::minmax_element(load.begin(), load.end());
    Share &largest = *std::ranges::max_element(shares[busiest - load.begin()], {}, &Share::rows);
    int moved = std::min((*busiest - *idlest - ABROAD) / 2, largest.rows) / TILE * TILE;
    if (moved <= 0) break;
    largest.rows -= moved, *busiest -= moved, *idlest += ABROAD + moved;
    shares[idlest - load.begin()].push_back({largest.expert, largest.first + largest.rows, moved});
  }
  return shares;
}

}  // namespace

Routing::Routing(Card &c, const Json &list)
    : c(c), choice(c.at<u32>(list)), tokens(c.buffer(list).n), counts(c.scratch<u32>(EXPERTS)),
      experts(c.config()["experts"].num()), order(c.scratch<u32>(tokens)) {
  REQUIRE(experts <= EXPERTS && experts % c.cards == 0);
}

Routing::Routing(Card &c, const Json &list, int experts, int rows, int picks, int live)
    : c(c), choice(c.at<u32>(list)), tokens(rows), picks(picks), live(live), counts(c.scratch<u32>(experts)), experts(experts), order(c.scratch<u32>(rows)) {
  REQUIRE(experts <= POOL && experts % c.cards == 0 && rows % picks == 0 && c.buffer(list).n % rows == 0);
}

std::vector<Visit> Routing::visits(i64 first) const {
  (picks ? sortTokens<POOL> : sortTokens<EXPERTS>)<<<1, 1024, 0, c.stream>>>(choice + first, tokens, experts, counts, order, picks, live);
  auto count = (const int *)c.fetch(counts, experts * sizeof(u32), true);
  std::vector<int> total(experts), start(c.cards * experts);
  for (int i = 0; i < c.cards * experts; i++) total[i % experts] += count[i], start[i] = i % experts ? start[i - 1] + count[i - 1] : 0;

  std::vector<Visit> all;
  auto shares = shareOut(total, c.cards);
  for (Share share : shares[c.id]) {
    const int most = picks <= 1 ? LARGEST_VISIT : roundUp(share.rows / (share.rows / (2 * LARGEST_VISIT) + 1) + 1, TILE);  // These rows are short.
    for (int done = 0, size; (size = std::min({share.rows - done, tokens, most})); done += size) {
      Visit visit{share.expert};
      for (int k = 0, row = -share.first - done; k < MAX_CARDS; k++) {
        if (k < c.cards) visit.offset[k] = start[k * experts + share.expert] - row, row += count[k * experts + share.expert];
        visit.end[k] = std::clamp(row, 0, size);
      }
      all.push_back(visit);
    }
  }
  return all;
}

}  // namespace floats
