// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
#pragma once

constexpr int SPREAD = 37837;  // its deviation

// Roughly normal about 0: the total of a random word's four quarters.
HD i64 quarters(u64 x) {
  i64 total = -131070;
  for (; x; x /= 65536) total += x % 65536;
  return total;
}
