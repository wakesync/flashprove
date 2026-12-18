// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The writer (main.cu) runs a function's pass one step at a time. A step's rows belong to the texts in a card's seats,
// and calls that look at earlier positions find these in a cache.
#pragma once
#include "machine.h"

// Neighbouring rows that continue one seat's text.
struct Stint {
  int seat, row, count, position;  // of the first row
};

// What a kernel sees of a step. Rows from "rows" on are idle: nothing reads their results.
struct Seated {
  static constexpr int PAGE = 32, TILE = 16;  // Stints of long requests don't cross a multiple of the latter.
  const Stint *stints;
  const u32 *seats, *positions;  // by row
  const u32 *pages;              // by seat and position / PAGE
  int count, rows, pagesASeat;   // The first is that of the stints.

  // The number of a position's entry in a cache.
  HD i64 entry(u32 seat, u32 position) const { return (i64)pages[seat * pagesASeat + position / PAGE] * PAGE + position % PAGE; }
};

// A row whose next token is wanted.
struct Wish {
  Digest seed;
  u32 temperature, row, position;
};

// c.state<Seats>(). A call asks for its memory while loading, and reads the address in its step.
// A text may lose its seat and start again from position 0, which finds the memory as the seat's last text left it.
struct Seats {
  Seated now{};
  std::vector<u32> tokens, positions;  // by row
  const Wish *wishes;                  // on the card,
  u32 *picked;                         // and the tokens for them
  int wishCount = 0, vocabulary = 0;

  int keys() const { return std::ranges::max(positions) + 1; }  // the most that a row of this step has
  u8 *const *cache(Card &c, size_t bytesAPosition) { return ask(c, caches, bytesAPosition); }
  u8 *const *state(Card &c, size_t bytesASeat) { return ask(c, states, bytesASeat); }

  using Wanted = std::vector<std::pair<size_t, u8 **>>;
  Wanted caches, states;
  u8 **ask(Card &c, Wanted &all, size_t bytes) { return c.sizing ? nullptr : all.emplace_back(roundUp(bytes, 16), new u8 *()).second; }
};
