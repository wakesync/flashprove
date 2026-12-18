// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Copies between the cards of a request, as in same.cu, inside barriers as in ../planes/cross.cu.
#include "deal.h"

namespace {

using Copies = std::vector<std::tuple<void *, const void *, size_t>>;

Step between(Card &c, const Copies &copies, bool crosses) {
  return [=, &c] {
    if (crosses) c.barrier();
    for (auto [to, from, bytes] : copies) CUDA(cudaMemcpyAsync(to, from, bytes, cudaMemcpyDefault, c.stream));
    if (crosses) c.barrier();
  };
}

}  // namespace

// For a far piece: from each buffer "in_X" to "X" the tokens of its keys (k, v) or of its queries (all others).
CALL(menu_gather) {
  const menu::Deal deal(c);
  const int piece = j["args"]["piece"].num(), chunk = deal.keys(piece);
  REQUIRE(piece >= 0 && piece < deal.pieces());
  Copies copies;
  bool crosses = false;
  for (const Json &role : j["writes"]) {
    if (!j["bufs"].has(role.text)) continue;
    const ints::Digits to(c, j, role.text), from(c, j, "in_" + role.str());
    const bool keys = role.text == "k" || role.text == "v";
    REQUIRE(to.count && to.count == from.count && from.n == 2 * to.n * (keys ? deal.parts : 1));
    const i8 *first = keys ? c.peer(from.p, deal.cardOf(chunk)) + (deal.slotOf(chunk) * deal.parts + deal.part(piece)) * to.n : from.p + deal.asks(piece) * to.n;
    for (int d = 0; d < to.count; d++) copies.emplace_back(to.p + d * to.n, first + d * from.n, to.n);
    crosses |= keys && deal.chunks > 2;
  }
  return between(c, copies, crosses);
}

// Spans of tokens from the layers' slots to the ends, or back (long_ends.py).
CALL(menu_move) {
  const ints::Digits to(c, j, "out"), from(c, j, "given");
  const int chunks = j["args"]["chunks"].num(), spans = j["args"]["spans"].num(), own = chunks * spans / c.cards;
  const i64 bytes = to.n / (2 * spans);
  REQUIRE(to.count == from.count && to.n == from.n && to.n == 2 * spans * bytes && 2 * c.cards % chunks == 0 && chunks * spans % c.cards == 0);
  std::vector<int> source(2 * spans * c.cards);
  for (int spread = 0; spread < std::ssize(source); spread++) {
    const int inRequest = spread / (2 * spans) * own + spread % own, chunk = inRequest / spans;
    const menu::Deal deal(chunks, 1, spread % (2 * spans) / own * (chunks / 2));
    const int dealt = (2 * deal.cardOf(chunk) + deal.slotOf(chunk)) * spans + inRequest % spans;
    if (j["args"]["back"].flag()) source[dealt] = spread;
    else source[spread] = dealt;
  }
  Copies copies;
  const int *wanted = source.data() + 2 * spans * c.id;
  for (int first = 0, end = 1; first < 2 * spans; first = end++) {
    while (end < 2 * spans && wanted[end] == wanted[end - 1] + 1 && wanted[end] % (2 * spans)) end++;
    const i8 *run = c.peer(from.p, wanted[first] / (2 * spans)) + wanted[first] % (2 * spans) * bytes;
    for (int d = 0; d < to.count; d++) copies.emplace_back(to.p + d * to.n + first * bytes, run + d * from.n, (end - first) * bytes);
  }
  return between(c, copies, true);
}
