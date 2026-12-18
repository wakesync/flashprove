// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// For long requests a card has some key heads of all texts.
#pragma once
#include "../functions/ints/attend.cuh"
#include "seats.h"

namespace ints {

template <class Entry, class Query> struct Dealt {
  Seated s;
  Entry *cache;
  Query *queries;
  int own, each, card, cards, rows;  // key heads a card, queries a key head, and rows a card

  Dealt(Card &c) : own(c.config()["key_heads"].num() / c.cards), each(c.config()["queries"].num()), card(c.id), cards(c.cards), rows(tokensOf(c)) {}
  DEVICE Entry &entry(int seat, int position, int keyHead) const { return cache[s.entry(seat, position) * own + keyHead]; }
  DEVICE int head(int i) const { return (i % each * cards + card) * own + i / each; }  // among all, of the card's i-th
};

// Rows that lie on their own cards.
struct Afar {
  Digits x;
  Peers<i8> peers;

  Afar(Card &c, const Json &j, const char *role) : x(c, j, role), peers(c.peers(x.p)) { REQUIRE(x.count == 2); }
  DEVICE Digits of(const auto &h, int row, int head) const {
    Digits own = x;
    return own.p = peers.p[row / h.rows] + row % h.rows * (x.n / h.rows) + head * HEAD, own;
  }
};

// The low digits of two numbers and then their high ones.
DEVICE int digits(int x, int y) { return __byte_perm(x + 128, y + 128, 0x5140) ^ 0x8080; }

}  // namespace ints
