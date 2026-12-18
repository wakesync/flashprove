// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call menu_turn (scan_far.py). A row has a part for each card. Part j of this card's row becomes this card's part of the same row on card j.
#include "machine.h"

namespace {

template <class T> __global__ void turnKernel(const T *given, Peers<T> out, i64 n, u32 each, u32 cards, u32 card) {
  const i64 at = blockIdx.x * 256ll + threadIdx.x, row = at / (each * cards) * (each * cards);
  const u32 to = (at / each + card) % cards;  // Each begins with another card.
  if (at < n) out.p[to][row + card * each + at % each] = given[row + to * each + at % each];
}

template <class T> Step turn(Card &c, const Json &b, i64 bytes, i64 each) {
  return [=, &c, given = c.at<T>(b["given"]), out = c.peers(c.at<T>(b["out"]))] {
    c.barrier();
    turnKernel<<<ceilDiv(bytes / sizeof(T), 256), 256, 0, c.stream>>>(given, out, bytes / sizeof(T), each / sizeof(T), c.cards, c.id);
    c.barrier();
  };
}

}  // namespace

CALL(menu_turn) {
  const Json &b = j["bufs"];
  const Buffer &given = c.buffer(b["given"]), &out = c.buffer(b["out"]);
  const i64 rows = c.config()["slots"].num() * c.config()["positions"].num(), each = given.n * given.entryBytes() / rows / c.cards;
  REQUIRE(given.kind == out.kind && given.n == out.n && given.digits == out.digits && each % 4 == 0 && given.n % (rows * c.cards) == 0);
  return (each % 16 ? turn<u32> : turn<uint4>)(c, b, each * rows * c.cards * (given.kind == Buffer::Int ? given.digits : 1), each);
}
