// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Streams on which steps of track 0 run beside one another. Such steps hold no barrier and share no memory that they write.
// On other tracks, within another fork and with --one-track they just run in turn. A card has one set, its state<Sides>().
#pragma once
#include "machine.h"

class Sides {
 public:
  static constexpr int COUNT = 8, SLOW = 3;  // The first few are for long kernels, and give way to the others.

  Sides();
  void fork(Card &c);  // The steps from now on follow the track's work so far.
  void run(Card &c, int side, const Step &step);
  void join(Card &c);

 private:
  cudaStream_t streams[COUNT];
  cudaEvent_t forked, ended;
  int depth;
  bool busy[COUNT] = {};
};
