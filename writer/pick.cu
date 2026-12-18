// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls at the two ends of a step.
#include "../functions/ends/noise.cuh"
#include "requests.h"
#include "seats.h"

namespace {

using Key = unsigned long long;
constexpr int TOKEN_BITS = 20, LAST = (1 << TOKEN_BITS) - 1;

// A thread takes 16 tokens. A key orders by the noisy logit, then by the smaller token.
__global__ void __launch_bounds__(128) bestKernel(const Wish *wishes, const u32 *table, const int *logits, int lines, int vocabulary, int used, int width, int low, Key *best) {
  const Wish wish = wishes[blockIdx.y];
  const int first = 16 * (blockIdx.x * blockDim.x + threadIdx.x);
  Key key = 0;
  if (first < vocabulary) {
    const Blake words = noiseWords(wish.seed, wish.position, first / 16);
#pragma unroll
    for (int i = 0; i < 16; i++) {
      const int v = first + i, logit = v < used ? logits[(i64)wish.row * lines + v] : -1 << (width - 1);
      key = max(key, Key((logit >> low) + (1ll << 31) + noiseOf(table, words.h[i / 2] >> i % 2 * 32, wish.temperature)) << TOKEN_BITS | (LAST - v));
    }
  }
  for (int s = 16; s; s /= 2) key = max(key, __shfl_xor_sync(~0u, key, s));
  if (threadIdx.x % 32 == 0) atomicMax(best + blockIdx.y, key);
}

__global__ void tellKernel(const Key *best, u32 *picked) { picked[blockIdx.x] = LAST - best[blockIdx.x] % (LAST + 1); }

}  // namespace

CALL(write_tokens) {
  Seats &seats = c.state<Seats>();
  seats.vocabulary = j["args"]["vocabulary"].num();
  u32 *tokens = c.at<u32>(j["bufs"]["out"]), *places = c.at<u32>(j["bufs"]["places"]);
  if (!j["bufs"].has("heats")) return [=, &c, &seats] { c.upload(tokens, seats.tokens), c.upload(places, seats.positions); };
  // Places count from a chunk's start, and heats go by the whole chunks up to a row.
  return [=, &c, &seats, chunk = c.config()["chunk"].num(), heats = c.at<i64>(j["bufs"]["heats"])] {
    std::vector<u32> within;
    std::vector<i64> chunks;
    for (u32 position : seats.positions) within.push_back(position % chunk), chunks.push_back((position + 1) / chunk);
    c.upload(tokens, seats.tokens), c.upload(places, within), c.upload(heats, chunks);
  };
}

// The first largest of logit + noise.
CALL(ends_pick) {
  const Json &args = j["args"];
  const int lines = args["lines"].num(), vocabulary = args["vocabulary"].num(), used = args["used"].num(), width = args["width"].num(), low = args["unit"].num() - SCORE_UNIT;
  if (width > 32) fail("the writer has no form of wide logits");
  REQUIRE(vocabulary % 16 == 0 && vocabulary <= LAST);
  u32 *table = c.scratch<u32>(TABLE);
  Key *best = c.scratch<Key>(args["rows"].num());
  return [=, &c, &seats = c.state<Seats>(), given = c.at<Fe>(j["bufs"]["table"]), logits = c.at<int>(j["bufs"]["logits"])] {
    if (!seats.wishCount) return;
    tableKernel<<<TABLE / 256, 256, 0, c.stream>>>(table, given);
    CUDA(cudaMemsetAsync(best, 0, 8 * seats.wishCount, c.stream));
    bestKernel<<<dim3(ceilDiv(vocabulary, 2048), seats.wishCount), 128, 0, c.stream>>>(seats.wishes, table, logits, lines, vocabulary, used, width, low, best);
    tellKernel<<<seats.wishCount, 1, 0, c.stream>>>(best, seats.picked);
  };
}
