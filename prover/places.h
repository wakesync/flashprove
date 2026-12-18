// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The numbers of a tick's places (spec/MACHINE.md, "Numbered places").
#pragma once
#include <map>

#include "machine.h"

constexpr u32 ABSENT = ~0u;  // in place of a place

// Divides numbers under 2^31.
struct QuickDivisor {
  u32 n, shift, magic;

  QuickDivisor(u32 n = 1) : n(n), shift(31 + ceilLog2(n)), magic(((1ull << shift) + n - 1) / n) {}
  HD u32 into(u32 x) const { return (u64)x * magic >> shift; }
};

// Takes a table's numbers, less its first, to its places.
struct Numbering {
  u32 A = 0, count = 0;
  QuickDivisor pitch, J2;

  Numbering() = default;
  Numbering(const Json &line, const Json &table) {
    A = table["A"].num(), pitch = table["pitch"].num(roundUp(A, line["block"].num())), J2 = table["J2"].num(), count = table["J1"].num() * J2.n * pitch.n;
    REQUIRE(table["first"].num() + table["J1"].num() * J2.n * pitch.n <= line["numbers"].num() && table["J1"].num() * J2.n * A == table["places"].num());
  }
  HD u32 place(u32 x) const {
    const u32 chunk = pitch.into(x), a = x - chunk * pitch.n, j1 = J2.into(chunk);
    return x < count && a < A ? (j1 * (A - 1) + a) * J2.n + chunk : ABSENT;
  }
};

// What one card holds of a table's part of u, as *items* in the order of their places.
struct CardShare {
  u32 A = 0, block = 0, count = 0;
  QuickDivisor J2, run, own;  // the last two are of a block and of a chunk

  CardShare() = default;
  CardShare(u32 J1, u32 A, u32 chunks, u32 block, u32 cards, u32 pitch = 1) : A(A), block(block) {
    REQUIRE(block && block % cards == 0);
    J2 = chunks, run = block / cards, own = ceilDiv(std::max(A, pitch), block) * run.n, count = J1 * own.n * J2.n;
  }
  HD u32 place(u32 card, u32 item) const {
    const u32 row = J2.into(item), j1 = own.into(row), i = row - j1 * own.n, a = i + run.into(i) * (block - run.n) + card * run.n;
    return a < A ? (j1 * A + a - row) * J2.n + item : ABSENT;
  }
  HD u32 entry(u32 item) const {
    const u32 row = J2.into(item), j1 = own.into(row);
    return ((j1 - row) * J2.n + item - j1) * own.n + row;
  }
};

// Where a line's tables lie in a card's side of u.
struct CardShares {
  std::vector<u32> firsts;
  std::map<u32, u32> ends;  // of the tables, by their firsts
  u32 used = 0, pitch;

  CardShares(const Json &line, u32 cards) {
    for (const Json &t : line["tables"]) {
      const u32 count = CardShare(t["J1"].num(), t["A"].num(), t["J2"].num(), line["block"].num(), cards, t["pitch"].num(1)).count;
      firsts.push_back(t["first"].num() / cards), used += count, ends[firsts.back()] = std::max(ends[firsts.back()], firsts.back() + count);
      REQUIRE(firsts.back() + count <= line["numbers"].num() / cards);
    }
    pitch = line["numbers"].num() / cards;
    REQUIRE(used <= pitch);
    ends[pitch] = pitch;
  }
  void clearRest(Card &c, Fe *u, int sides) const {
    u32 from = 0;
    auto upTo = [&](u32 end) {
      if (from < end) CUDA(cudaMemset2DAsync(u + from, pitch * sizeof(Fe), 0, (end - from) * sizeof(Fe), sides, c.stream));
    };
    for (auto [first, end] : ends) upTo(first), from = end;
    upTo(pitch);
  }
};
