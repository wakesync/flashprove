// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Token numbers, their one-hots and their lines of a weight matrix.
#include "requests.h"

namespace {

// A warp takes the 32 tokens of one place.
__global__ void onehotKernel(u32 *planes, u32 *list, const u32 *tokens, u32 divisor, u32 size, int R) {
  const i64 t = blockIdx.x * 32 + threadIdx.x;
  const u32 digit = list[t] = tokens[t] / divisor % size;
  for (int row = 0; row < R; row++) planes[(i64)blockIdx.x * R + row] = __ballot_sync(~0u, digit == row);
}

// Of the rows with the same token, any one leads.
__global__ void leadersKernel(u32 *leaders, const u32 *tokens) { leaders[tokens[blockIdx.x]] = blockIdx.x; }

// A block copies one digit of one token's line. Card k holds the lines from k x share on, so the first has all common ones.
// Hence only leaders read there, and the other rows follow.
__global__ void linesKernel(uint4 *out, Peers<uint4> weights, const u32 *tokens, const u32 *leaders, bool follow, i64 share, i64 length) {
  const i64 token = tokens[blockIdx.x], digit = blockIdx.y;
  if (follow == (leaders[token] == blockIdx.x)) return;
  const uint4 *line = follow ? out + (digit * gridDim.x + leaders[token]) * length : weights.p[token / share] + (digit * share + token % share) * length;
  out += (digit * gridDim.x + blockIdx.x) * length;
  for (i64 i = threadIdx.x; i < length; i += blockDim.x) out[i] = line[i];
}

}  // namespace

// The token so far ahead of each row in its request, or 0 past the end.
CALL(ends_tokens) {
  const Json &args = j["args"];
  const size_t rows = args["rows"].num(), ahead = args["ahead"].num();
  return [=, &c, &args, out = c.view(j["bufs"]["out"])] {
    std::vector<u32> tokens(out.b->n);
    for (size_t slot = 0; slot < tokens.size() / rows; slot++) {
      const std::vector<Span> spans = spansOf(c, c.id, slot, args["spans"].num(1), rows);
      for (size_t row = 0; row < rows; row++) {
        const auto [r, first] = spans[row / 32];
        const size_t t = row - 32 * first + ahead;
        if (r && t < r->tokens.size()) tokens[slot * rows + row] = r->tokens[t];
      }
    }
    REQUIRE(std::ranges::max(tokens) < args["vocabulary"].num());
    c.upload((u32 *)out.p, tokens);
  };
}

CALL(ends_onehot) {
  const Json &bufs = j["bufs"];
  u32 *planes = c.at<u32>(bufs["table"]), *list = c.at<u32>(bufs["list"]), *tokens = c.at<u32>(bufs["tokens"]);
  const i64 places = c.buffer(bufs["tokens"]).n / 32, R = c.buffer(bufs["table"]).n / places;
  const u32 divisor = j["args"]["divisor"].num(), size = j["args"]["size"].num();
  return [=, &c] { onehotKernel<<<places, 32, 0, c.stream>>>(planes, list, tokens, divisor, size, R); };
}

CALL(ends_lines) {
  const View out = c.view(j["bufs"]["out"]), weights = c.view(j["bufs"]["weights"]), tokens = c.view(j["bufs"]["tokens"]);
  const i64 length = out.b->n / tokens.b->n, share = weights.b->n / length;
  const bool sharded = weights.b->each;
  const Peers<uint4> from = sharded ? c.peers((uint4 *)weights.p) : Peers<uint4>{{(uint4 *)weights.p}};
  const dim3 grid(tokens.b->n, out.b->digits);
  REQUIRE(length % 16 == 0 && out.b->digits == weights.b->digits);
  return [=, &c, leaders = c.scratch<u32>(sharded ? c.cards * share : share)] {
    leadersKernel<<<grid.x, 1, 0, c.stream>>>(leaders, (u32 *)tokens.p);
    if (sharded) c.barrier();
    for (bool follow : {false, true})
      linesKernel<<<grid, 64, 0, c.stream>>>((uint4 *)out.p, from, (u32 *)tokens.p, leaders, follow, share, length * out.b->entryBytes() / 16);
    if (sharded) c.barrier();
  };
}
