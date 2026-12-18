// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The Gram matrices of a tick's tables, which the instruction sums makes on the side.
#pragma once
#include "padding.h"
#include "places.h"

constexpr int SPAN = 1024;  // a block of threads takes so many places at a time

struct Grams {
  struct Matrix {
    Fe *G;
    u32 *totals;
    int R;
  };

  // The first "own" of every "room" places from the tick's place "at" on, each of which stands for so many repeats.
  // In memory they are "stride" apart, and "pitch" from one run of them to the next.
  struct Strand : Matrix {
    const u32 *words;
    i64 own, room, places, at;
    u32 repeats;
    i64 stride, pitch;
    bool leads = false;  // whether dealing 0 follows it
  };

  struct Work {
    Step prepare, launch;  // the launch starts beside the kernel before it
    double picoseconds;
  };

  std::vector<Matrix> matrices;
  std::vector<Strand> strands;

  void add(Card &c, const Json &table, i64 firstPlace, const Numbering &numbering, Sources sources);
  Step clear(Card &c) const;
  // The work in some of the tick's spans. It keeps the end of those that it has begun in *begun.
  Work count(Card &c, i64 firstSpan, i64 endSpan, u32 *begun) const;
  Step finish(Card &c) const;
};
