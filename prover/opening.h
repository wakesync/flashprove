// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Where an open's bytes lie (spec/MACHINE.md, section 5).
#pragma once
#include "machine.h"

struct Opening {
  std::vector<u64> drawn;             // the positions with all their bits
  std::vector<u32> positions, slots;  // as drawn, and the number of each one's leaf in the proof
  std::vector<u64> missing;           // the nodes that follow the leaves
  i64 rows, sets, leaves;             // A leaf has one set of rows for each card, unless they are woven.
  size_t offset, leafBytes;           // where in a leaf this commitment's values begin, and its size
  size_t bytes;                       // 0 for all but the last of a stack

  Opening() = default;
  Opening(const Card &c, const Json &open);  // under the current toss

  u8 *siblings(u8 *place) const { return place + leaves * leafBytes; }
  size_t valueAt(i64 q, i64 row, int card) const { return slots[q] * leafBytes + offset + (row * sets + card % sets) * sizeof(Fe); }
  // Together. Makes room in the proof, and writes the salts.
  u8 *reserve(Card &c, const Json &open) const;
  // Copies this card's values[row * rowStride + q * pointStride] to the proof, or back.
  void move(Card &c, u8 *place, Fe *values, i64 rowStride, i64 pointStride, bool back = false) const;

  std::vector<Fe> points(const Json &j) const;
  void setPos(Card &c, const Json &j, void *pos) const;  // the positions, or on cosets their points
};
