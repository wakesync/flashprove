// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A late sum-check's first rounds are large, and its later ones small. So reads of tables that may run
// beside it aren't launched at once. Each such sum-check takes a share of them, which starts behind its last heavy pass.
#include <algorithm>
#include <utility>

#include "runtime.h"

namespace {

struct Spared {
  Line *line;
  const Step *step;
  int track;
  cudaStream_t stream;
  i64 bytes;

  void swap(Card &c) { std::swap(line, currentLine), std::swap(track, c.track), std::swap(stream, c.stream); }
  void launch(Card &c) { swap(c), (*step)(), swap(c); }
};
thread_local std::deque<Spared> spared;
thread_local int sharesLeft;

// The late sum-checks that a line can wait for.
int chancesOf(const Line &line) {
  if (!line.aside || (line.op != "gram" && line.op != "bitproduct" && line.op != "bitsum" && line.op != "raise")) return 0;
  int count = 0;
  for (const Line *next = &line; next->op != "join" && (next->op != "sumcheck" || next->json.has("prime")); next++) count += next->op == "sumcheck";
  return count;
}

i64 bytesOf(const Card &c, const Json &j) {
  i64 bytes = (64 << 20) + (j.has("planes") ? c.buffer(j["planes"]).bytes : 0);  // A start takes as long as the first of these.
  for (const Json &table : j["tables"]) bytes += bytesOf(c, table);
  return bytes;
}

}  // namespace

void spare(Card &c, Line &line, Step &step) {
  static thread_local bool some;  // may be waiting at this line
  if (!step) return;
  if (const int chances = chancesOf(line)) {
    some = true;
    step = [=, &c, &line, bytes = bytesOf(c, line.json)] { spared.push_back({&line, &step, c.track, c.stream, bytes}), sharesLeft = chances; };
  } else if ((line.aside || line.op == "join") && std::exchange(some, false)) {
    step = [&c, step] {
      for (; !spared.empty(); spared.pop_front()) spared[0].launch(c);
      step();
    };
  }
}

void useSpareTime(Card &c) {
  if (spared.empty()) return;
  static thread_local cudaEvent_t passed;
  if (!passed) CUDA(cudaEventCreateWithFlags(&passed, cudaEventDisableTiming));
  CUDA(cudaEventRecord(passed, c.stream)), CUDA(cudaStreamWaitEvent(spared[0].stream, passed));
  i64 share = 0, taken = 0;
  for (const Spared &read : spared) share += read.bytes / std::max(sharesLeft, 1);
  for (sharesLeft--; !spared.empty() && (4 * taken < share || taken + spared[0].bytes / 2 < share); spared.pop_front())
    spared[0].launch(c), taken += spared[0].bytes;
}
