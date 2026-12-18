// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "recast" (LONG.md section 1), which turns elements into planes.
//
#include "machine.h"

INSTRUCTION(recast) {
  return [&c, out = c.at<u8>(j["out"]), in = c.at<u8>(j["in"]), n = j["n"].num()] {
    CUDA(cudaMemcpyAsync(out, in, 16 * n, cudaMemcpyDeviceToDevice, c.stream));
  };
}
