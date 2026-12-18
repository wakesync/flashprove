// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// For limits.py: counts a table's entries that meet a condition, on the requests' own tokens. No proof has this call.
#include <fstream>

#include "files.h"
#include "requests.h"

namespace {

// An OR of ANDs, each ended by 0. p + 1 stands for plane p, and -p - 1 for its complement.
struct Condition {
  int n;
  short literals[250];
};

__global__ void tallyKernel(u32 *counts, const u32 *planes, i64 places, int R, int slots, int width, int each, bool words, Condition condition) {
  const i64 i = blockIdx.x * (i64)blockDim.x + threadIdx.x, place = i / slots;
  if (place >= places) return;
  const u32 *entry = planes + place * R + i % slots * width;
  u32 any = 0, all = ~0u;
  for (int k = 0; k < condition.n; k++) {
    const int literal = condition.literals[k];
    if (literal) all &= literal > 0 ? entry[literal - 1] : ~entry[-literal - 1];
    else any |= all, all = ~0u;
  }
  if (any && !words) atomicAdd(counts + place / each, __popc(any));
  for (; any && words; any &= any - 1) atomicAdd(counts + place / each * 32 + __ffs(any) - 1, 1);
}

}  // namespace

CALL(super_tally) {
  const Json &a = j["args"];
  const i64 places = a["places"].num(), R = a["R"].num(), slots = a["slots"].num(), width = a["width"].num(), words = a["words"].num();
  const i64 positions = c.config()["positions"].num(), tokens = c.config()["slots"].num() * positions, rows = words ? tokens / 32 : tokens;
  REQUIRE(c.buffer(j["bufs"]["table"]).bytes >= 4 * places * R && slots * width <= R && places % rows == 0 && a["condition"].size() <= 250);
  Condition condition{};
  for (i64 literal : a["condition"].nums()) REQUIRE(std::abs(literal) <= width), condition.literals[condition.n++] = literal;
  const u32 *planes = c.at<u32>(j["bufs"]["table"]);
  u32 *counts = c.scratch<u32>(tokens);
  return [=, &c, name = a["name"].str()] {
    std::vector<u32> found(tokens);
    CUDA(cudaMemsetAsync(counts, 0, 4 * tokens, c.stream));
    tallyKernel<<<ceilDiv(places * slots, 256), 256, 0, c.stream>>>(counts, planes, places, R, slots, width, places / rows, words, condition);
    CUDA(cudaMemcpyAsync(found.data(), counts, 4 * tokens, cudaMemcpyDeviceToHost, c.stream));
    CUDA(cudaStreamSynchronize(c.stream));
    i64 total[2] = {};  // at position 0, and later
    std::string where;  // the tokens at which a limit is passed
    for (i64 slot = 0; slot < tokens / positions; slot++) {
      const i64 length = std::ssize(spansOf(c, c.id, slot, 1, positions)[0].request->tokens) - 1;
      for (i64 i = 0; i < length; i++) {
        total[i > 0] += found[slot * positions + i];
        if (found[slot * positions + i] && name.ends_with("past")) where += ' ' + std::to_string(slot * positions + i);
      }
    }
    std::ofstream(mine(c.option("proof") + ".tally" + std::to_string(c.id)), std::ios::app) << name << ' ' << total[0] << ' ' << total[1] << where << '\n';
  };
}

// Names the buffers that --dump is to save.
CALL(super_show) { return [] {}; }
