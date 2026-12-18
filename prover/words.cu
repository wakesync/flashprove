// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions bind and words: the model's words (spec/MACHINE.md, section 3; HIDING.md, section 6).
#include "files.h"

namespace {

__global__ void wordsKernel(Fe *out, const i8 *digits, i64 n, int count) {
  const i64 i = (i64)blockIdx.x * 256 + threadIdx.x;
  if (i >= n) return;
  i128 x = 0;
  for (int d = count; d--;) x = x * 256 + digits[d * n + i];
  out[i] = fromSigned(x);
}

std::string pathOf(const Card &c) { return c.option("words", c.option("program") + ".words"); }

}  // namespace

INSTRUCTION(bind) {
  return [&c, digest = tagged(File(pathOf(c)).all(), TAG_FILE)] { c.transcript.chain("words", digest); };
}

// The card keeps the digits that "bits" asks for.
INSTRUCTION(words) {
  const File file(pathOf(c));
  const i64 first = j["first"].num(), n = j["n"].num(), all = file.size() / 8, count = std::min<i64>(8, (j["bits"].num(63) + 1) / 8 + 1);
  REQUIRE(first + n <= all && !c.view(j["out"]).dependsOnCard());
  if (!n) return {};
  std::vector<i8> digits(8 * n);
  for (int d = 0; d < 8; d++) file.read(&digits[d * n], n, d * all + first);
  REQUIRE(std::all_of(digits.begin() + count * n, digits.end(), [](i8 x) { return !x; }));
  return [=, &c, out = c.at<Fe>(j["out"]), from = c.constant(digits.data(), count * n)] { wordsKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(out, from, n, count); };
}
