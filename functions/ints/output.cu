// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Attention's output matrix.
#include "update.cuh"

namespace ints::output {

// o is stored less 128, so a line's sums lack 128 times its total. A warp takes a line.
__global__ void findOffsets(int *offsets, Digits w, int inputs) {
  int total = 0;
  for (int input = 4 * threadIdx.x; input < inputs; input += 128) {
    i64 four[4];
    w.load((i64)blockIdx.x * inputs + input, four);
    total += four[0] + four[1] + four[2] + four[3];
  }
  offsets[blockIdx.x] = 128 * __reduce_add_sync(~0u, total);
}

__global__ void joinDigits(u32 *out, Digits x) { out[32 * blockIdx.x + threadIdx.x] = x[32 * blockIdx.x + threadIdx.x]; }

Step prepare(Card &c, const Json &j, Digits w, Digits out, Digits carry, Factors factors) {
  Digits o(c, j, "o");
  int tokens = tokensOf(c), inputs = o.n / tokens, width = w.n / inputs, *offsets = c.scratch<int>(width);
  u32 *carries = c.scratch<u32>(tokens);
  Chains chains{nullptr, width, inputs};
  chains.z = c.scratch<i8>(chains.bytes());
  Update update{.out = out, .before = {c, j, "x"}, .width = width, .factors = factors, .carries = carries, .offsets = offsets};
  REQUIRE(o.count == 2);
  return [=, &c] {
    chains.fill(c, w, inputs);
    findOffsets<<<width, 32, 0, c.stream>>>(offsets, w, inputs);
    joinDigits<<<tokens / 32, 32, 0, c.stream>>>(carries, carry);
    update(c, o, tokens, inputs, chains);
  };
}

CALL(ints_output) {
  REQUIRE(j["args"]["bits"].num(9) <= 10);
  Digits sums(c, j, "second_sums");
  bool idle = !sums.count || isSkipped(c, j["bufs"]["second"]);
  Step second = idle ? [=, &c] { clear(c, sums); } : prepare(c, j, {c, j, "second"}, sums, {}, {});
  auto norm = normFactors(c, j, "o", sums, 1, idle);
  Step first = prepare(c, j, {c, j, "wo"}, {c, j, "out"}, {c, j, "carry"}, norm.first);
  return [=] { second(), norm.second(), first(); };
}

}  // namespace ints::output
