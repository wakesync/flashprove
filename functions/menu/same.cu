// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call menu_same copies each buffer "in_X" to "X".
#include "machine.h"

CALL(menu_same) {
  std::vector<std::tuple<void *, const void *, size_t>> copies;
  for (const Json &role : j["writes"]) {
    const Json &to = j["bufs"][role.str()], &from = j["bufs"]["in_" + role.str()];
    REQUIRE(c.buffer(to).bytes == c.buffer(from).bytes);
    copies.emplace_back(c.at<u8>(to), c.at<u8>(from), c.buffer(to).bytes);
  }
  return [=, &c] { for (auto [to, from, bytes] : copies) CUDA(cudaMemcpyAsync(to, from, bytes, cudaMemcpyDeviceToDevice, c.stream)); };
}
