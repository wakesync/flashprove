// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A call that has some weights at hand anyway may evaluate them for this batch's "early", which then leaves them out.
#pragma once
#include "machine.h"

// It is attached to a buffer that is one part, with its rows end to end.
struct EarlyPart {
  std::function<std::vector<Fe>()> points;  // none unless an opening waits
  i64 rows = 0, len = 0;
  Fe *values = nullptr;  // on (row, point)
  bool ready = false;
};
