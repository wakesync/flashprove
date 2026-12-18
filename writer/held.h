// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The weights that don't stay in their buffers (held.cu).
#pragma once
#include "runtime.h"

// A card's memory beside the buffers. It is taken in one piece, before any kernel waits for another card.
struct Pool {
  u8 *next, *end;

  Pool();
  size_t left() const { return end - next; }
  u8 *take(size_t bytes);
};

// Runs the lines that load weights, and returns the steps that use what these have left. Together.
Steps holdWeights(Card &c, const Steps &steps);
