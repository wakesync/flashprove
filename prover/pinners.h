// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Pinned pages are mapped on every card that their process uses.
// So with --pin each card has a pinner: a process that uses no other card, pins its weights and copies them to it.
#pragma once
#include "machine.h"

constexpr int UPLOAD_THREADS = 6;  // on each card; each has its own socket to the pinner

// A stretch of a file, to be pinned or, if it has a place in the card's memory, copied there.
struct Stretch {
  i64 offset, bytes;
  i64 place = -1, line = 1, pitch = 1, stride = 1;  // the bytes of a line, and from line to line on the card and in the file
};

void startPinners();  // before any thread or call of CUDA
void openPinner(const Card &c);
void showArena(const Card &c);  // ahead of the first copy
void hideArena(const Card &c);  // before it is given back
void pinWeights(Card &c);       // once the first pass of loading has named them
void askPinner(const Card &c, int thread, const std::string &path, const Stretch &stretch);  // returns once that is done
bool dismissPinners();  // returns once they have let go of the cards' memory, or with false after five minutes
bool stopPinners();     // and once they have ended, or after ten
