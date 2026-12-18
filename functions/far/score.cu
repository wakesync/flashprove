// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The score of requests that take several slots (ends.py).
//
#include "requests.h"

namespace {

constexpr int UNIT = SCORE_UNIT, NOISE_BITS = 15;
constexpr i64 CLIP = 11 << UNIT - 2, EDGE = 1 << UNIT - 1;

struct Judged {
  int from, to, finished, number;  // rows count from the start of the piece or slot
};

std::vector<Judged> judgedIn(Card &c, i64 first, i64 count, i64 rows) {
  const i64 chunk = c.config()["positions"].num();
  std::vector<Judged> all;
  for (i64 i = first; i < first + count; i++) {
    const auto [r, start] = spansOf(c, c.id, i, 1, rows)[0];
    const int number = ownerOf(c, c.config()["chunks"][c.id * c.config()["slots"].num() + i * rows / chunk].num());
    all.push_back({32 * start + (int)r->prompt - 1, 32 * start + (int)r->tokens.size() - 1, r->ended, number});
  }
  return all;
}

__device__ void put(u32 *&planes, u64 value, int bits) {
  for (; bits--; value /= 2) *planes++ = __ballot_sync(~0u, value & 1);
}

// A warp takes one span. A row has the next token's logit, its noise, and the largest noisy logit.
__global__ void scoreKernel(u32 *planes, int R, Fe *counts, const i64 *rows, Judged text) {
  const int row = 32 * blockIdx.x + threadIdx.x;
  const i64 gap = rows[3 * row + 2] - rows[3 * row] - rows[3 * row + 1], judged = text.from <= row && row < text.to, near = judged * min(gap, CLIP);
  const bool end = text.finished && row == text.to - 1 && gap < EDGE, far = judged && gap > CLIP;
  u32 *const stop = (planes += blockIdx.x * R) + R;
  put(planes, near, UNIT + 2), put(planes, (end ? EDGE - 1 : CLIP) - near, UNIT + 2);
  put(planes, judged && !far, 1), put(planes, far, 1), put(planes, end, 1), put(planes, rows[3 * row + 1], NOISE_BITS), put(planes, 0, stop - planes);
  const u32 totals[3] = {__reduce_add_sync(~0u, u32(near)), __reduce_add_sync(~0u, u32(far)), __reduce_add_sync(~0u, u32(end))};
  if (threadIdx.x < 3) atomicAdd((unsigned long long *)&counts[threadIdx.x].lo, totals[threadIdx.x]);
}

struct Class {
  i64 G, K;

  __device__ Class(const Fe *totals, i64 m) {
    const i64 total = totals[0].lo, outliers = totals[1].lo;
    G = total == 0 ? 0 : m * CLIP, K = outliers == 0 ? 0 : outliers <= 1 + m / 1024 ? 1 + m / 1024 : m;
    for (int shift = 4; shift <= 8; shift++)
      if (const i64 bound = (m + 128) << UNIT >> shift; total <= bound) G = min(G, bound);
  }
};

__global__ void padsKernel(u32 *planes, int R, const Fe *totals, const Judged *texts, int rows) {
  const Judged text = texts[32 * blockIdx.x / rows];
  const int row = (32 * blockIdx.x + threadIdx.x) % rows, t = row - text.from, judged = t >= 0 && row < text.to;
  const Class own(totals += 3 * text.number, text.to - text.from);
  u32 *const stop = (planes += blockIdx.x * R) + R;
  put(planes, judged * max(i64(0), min(own.G - i64(totals[0].lo) - t * CLIP, CLIP)), UNIT + 2);
  put(planes, judged && t < own.K - i64(totals[1].lo), 1), put(planes, 0, stop - planes);
}

__global__ void classesKernel(Fe *score, const Fe *totals, const u32 *lengths) {
  const Class own(totals + 3 * blockIdx.x, lengths[blockIdx.x]);
  score[3 * blockIdx.x] = {u64(own.G)}, score[3 * blockIdx.x + 1] = {u64(own.K)}, score[3 * blockIdx.x + 2] = totals[3 * blockIdx.x + 2];
}

}  // namespace

// The score words of a piece, and its sums of near, far and end.
CALL(far_score) {
  const i64 first = j["args"]["first"].num(), rows = j["args"]["rows"].num();
  const View words = c.view(j["bufs"]["words"]);
  return [=, &c, counts = c.at<Fe>(j["bufs"]["counts"]) + 3 * first, given = c.at<i64>(j["bufs"]["rows"])] {
    CUDA(cudaMemsetAsync(counts, 0, 3 * sizeof(Fe), c.stream));
    scoreKernel<<<rows / 32, 32, 0, c.stream>>>((u32 *)words.p, words.b->n / (rows / 32), counts, given, judgedIn(c, first, 1, rows)[0]);
  };
}

// From each request's sums, its score and what fills the sums up to it.
CALL(far_pads) {
  const i64 slots = c.config()["slots"].num(), rows = c.config()["positions"].num(), count = c.buffer(j["bufs"]["score"]).n / 3;
  const View table = c.view(j["bufs"]["table"]);
  return [=, &c, totals = c.at<Fe>(j["bufs"]["totals"]), score = c.at<Fe>(j["bufs"]["score"]), texts = c.scratch<Judged>(slots), lengths = c.scratch<u32>(count)] {
    std::vector<u32> replies(count);
    for (int i = 0; i < c.cards * slots; i++) {
      const Request *r = spansOf(c, i / slots, i % slots, 1, rows)[0].request;
      replies[ownerOf(c, c.config()["chunks"][i].num())] = r->tokens.size() - r->prompt;
    }
    c.upload(texts, judgedIn(c, 0, slots, rows)), c.upload(lengths, replies);
    padsKernel<<<slots * rows / 32, 32, 0, c.stream>>>((u32 *)table.p, table.b->n / (slots * rows / 32), totals, texts, rows);
    classesKernel<<<count, 1, 0, c.stream>>>(score, totals, lengths);
  };
}
