// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The one block of memory of a card (arena.cpp).
#pragma once
#include <cstddef>
#include <set>

struct Mapped {
  unsigned long long address = 0, handle = 0;
  size_t bytes = 0, beyond = 0;  // The latter are only addresses.

  char *take(int device, size_t least, const std::set<int> &readers);
  char *adopt(int device, size_t all, int file);  // what another process shares
  int share() const;                              // a file descriptor
  void release();

 private:
  void map(const std::set<int> &readers);
};

extern Mapped mapped[];  // by card
