// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Which tiles of 32 x 32 scores a slot has, as in ends/layout.py. They lie span after span.
#pragma once
#include "machine.h"

struct Tiles {
  int spans, longest;  // of a slot, and of a request

  Tiles() = default;
  explicit Tiles(const Json &config) : spans(config["positions"].num() / 32), longest(config["longest"].num(32 * spans) / 32) {}

  HD int firstKey(int span) const {
    if (span < longest || spans == longest) return 0;
    if (spans < 2 * longest) return spans / 8 * 4;
    return 2 * span < 3 * longest ? longest - (longest + 15) / 16 * 4 : longest;
  }
  // The sum of firstKey over the spans before this one.
  HD int skipped(int span) const {
    const int past = span > longest ? span - longest : 0, late = spans == 2 * longest && 2 * past > longest ? past - longest / 2 : 0;
    return (past - late) * firstKey(longest) + late * longest;
  }
  HD int before(int span) const { return span * (span + 1) / 2 - skipped(span); }
  HD int before(int slot, int span) const { return slot * before(spans) + before(span); }
};

// Where the folded triangle has a tile (menu/folded.py). The row is -1 if it has none.
struct Fold {
  int row, fold;

  HD Fold(int spans, int span, int keys) {
    const int half = spans / 2, spare = span / 4 * 2 + span % 4;
    if (keys > span) row = keys == span + 1 && span % 4 < 2 && spare < half ? spare : -1, fold = half;
    else if (span - keys > half) row = spans - 1 - span, fold = half - 1 - keys;
    else row = span, fold = span - keys;
  }
};

// Whether a span sees one that isn't later. The lists are null unless requests share slots, and unless they nest.
struct Seen {
  const int *first = nullptr, *last = nullptr;

  Seen() = default;
  Seen(Card &c, const Json &bufs, int skipped = 0) {
    if (bufs.has("layout")) first = c.at<int>(bufs["layout"]) + skipped;
    if (bufs.has("last")) last = c.at<int>(bufs["last"]) + skipped;
  }
  __device__ bool operator()(int slotStart, int span, int keySpan) const {
    return last ? span <= __ldg(last + slotStart + keySpan) : !first || __ldg(first + slotStart + span) <= keySpan;
  }
};
