// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The one-hots of a list's digits.
#include "gadgets.cuh"

namespace super {
namespace {

// A warp lays one place, which has the digits of so many entries.
__global__ void oneHotKernel(const u32 *numbers, int divisor, int modulus, int size, int entries, int places, u32 *table, u32 *list) {
  const int place = blockIdx.x * 8 + threadIdx.x / 32, lane = threadIdx.x % 32, used = entries * size, rows = roundUp(used, 4);
  if (place >= places) return;
  table += (i64)place * rows;
  for (int entry = 0; entry < entries; entry++) {
    const int at = (place * entries + entry) * 32 + lane, digit = list[at] = numbers[at] / divisor % modulus;
    for (int first = 0; first < size; first += 32) {
      u32 plane = 0;
      UNROLL for (int k = 0; k < 32; k++) {
        u32 those = __ballot_sync(~0u, digit == first + k);
        plane = lane == k ? those : plane;
      }
      if (first + lane < size) table[entry * size + first + lane] = plane;
    }
  }
  if (used + lane < rows) table[used + lane] = 0;
}

}  // namespace

CALL(super_one_hot) {
  const Json &b = j["bufs"], &args = j["args"];
  const int divisor = args["divisor"].num(), size = args["size"].num(), entries = args["entries"].num(), modulus = args["modulus"].num(size);
  const int places = c.buffer(b["numbers"]).n / 32 / entries;
  return [=, &c, numbers = c.at<u32>(b["numbers"]), table = c.at<u32>(b["table"]), list = c.at<u32>(b["list"])] {
    oneHotKernel<<<ceilDiv(places, 8), 256, 0, c.stream>>>(numbers, divisor, modulus, size, entries, places, table, list);
  };
}

}  // namespace super
