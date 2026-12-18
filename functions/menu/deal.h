// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Which chunk of which request a card's slot holds, and what a far piece joins (deal.py). All of it is public.
#pragma once
#include "../ints/common.cuh"

namespace menu {

// A request has so many chunks, two on a card. A far piece has a part of a pair of chunks: two segments of the earlier one.
struct Deal {
  int chunks = 0, parts = 1, card = 0;

  Deal() = default;
  Deal(int chunks, int parts, int card) : chunks(chunks), parts(parts), card(card) {}
  explicit Deal(const Card &c) : Deal(c.config()["dealt"].num(), c.config()["join"]["parts"].num(1), c.id) {}

  HD int cards() const { return chunks / 2; }  // of one request
  HD int request() const { return card / cards(); }
  HD int early() const { return card % cards(); }
  HD int chunk(int slot) const { return slot ? chunks - 1 - early() : early(); }
  HD bool late(int slot) const { return chunk(slot) > 0; }
  HD int pieces() const { return (chunks - 1) * parts; }

  // Of a piece: the slot of its queries, the chunk of its keys, and where that chunk lies.
  HD int asks(int piece) const { return piece / parts >= early(); }
  HD int keys(int piece) const { return piece / parts - asks(piece) * early(); }
  HD int part(int piece) const { return piece % parts; }
  HD int slotOf(int chunk) const { return chunk >= cards(); }
  HD int cardOf(int chunk) const { return request() * cards() + (slotOf(chunk) ? chunks - 1 - chunk : chunk); }
};

}  // namespace menu
