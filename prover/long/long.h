// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What this folder gives the others.
#pragma once

// passes.cpp
void setOpeningAside(std::vector<Line> &lines);
void setPassesAside(std::vector<Line> &lines, const std::string &calls);

// needs.cpp
void readFit();
void checkCards(int gpus);
void placed(const Card &c);
size_t neededBeside(const Card &c);  // the arena, when that is taken
void allLoaded(Card &c, size_t free);
void noteRead(const std::string &path, i64 from, i64 to);
void noteSaved(size_t bytes);

// park.cu
void pinGarage(Card &c);
void awaitGarage(Card &c);
void findAwaits();
struct Parking {
  std::atomic<bool> running = false, wanted = false;  // a buffer's copy; and in the card's state, whether a line waits for one
};
