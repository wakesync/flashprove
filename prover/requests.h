// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The requests of a batch (spec/ENDS.md section 1).
#pragma once
#include "machine.h"

constexpr int SCORE_UNIT = 10;  // A nat is 2^this units of the noise and of a score.

struct Request {
  std::string line;  // as in the file, with its number and without the closing brace
  Digest seed;
  u32 temperature, prompt;  // in 256ths; the prompt's length
  std::vector<u32> tokens;  // the prompt and then the reply
  u32 extra;                // further rows that it takes
  int shared;               // spans that it shares with the request before it
  bool ended = false;       // whether its last token is one of its stops

  bool piece() const { return !~(seed.w[0] & seed.w[1] & seed.w[2] & seed.w[3]); }  // of a longer text
};

// 32 positions of a slot.
struct Span {
  const Request *request;  // null if it is left over
  int first;               // the request's first span, less those that it shares
};

// In a step. So many numbers belong to a slot: one, or one for each span.
// If requests are spread over the cards, a slot is a request, whose first span lies ahead of all cards but the first.
std::vector<Span> spansOf(Card &c, int card, i64 slot, int numbers, int rows);

#ifdef CHAIN
// In a step, where requests take several slots (ENDS.md section 9): the request that has the slot with this number in the config's list.
i64 ownerOf(Card &c, i64 chunk);
#endif
