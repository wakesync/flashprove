// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions of the one-time proof: MACHINE.md, section 16.
#include "machine.h"

static vector<F> entries(const View& in, int card, i64 n) {
  in.expect_numbers();
  vector<F> x(n);
  for (i64 i = 0, first = in.start(card, n); i < n; i++) x[i] = in.b->exact() ? F(in.b->on<uint16_t>(card)[first + i]) : in.b->value(card, first + i);
  return x;
}

INSTRUCTION(limbs) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n"), width = op.num("width");
  out.b->expect("int");
  for (int card = 0; card < cards_for(out, {in}); card++) {
    vector<F> x = entries(in, card, n);
    for (i64 i = 0; i < out.b->n; i++) out.b->set_integer(card, i, (std::min(x[i % n].v, (F(0) - x[i % n]).v) >> i / n * width) % (1 << width));
  }
}

INSTRUCTION(count) {
  View out = op["out"], in = op["in"];
  i64 m = op.num("m");
  std::map<u128, i64> place;
  for (F value : entries(op["values"], 0, m)) place.emplace(value.v, place.size());
  for (int card = 0; card < cards_for(out, {in}); card++) {
    F* counts = out.field(card, m);
    for (F x : entries(in, card, op.num("n"))) counts[place[x.v]] += 1;
  }
}

INSTRUCTION(products) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n"), run = op.num("run");
  F* point = View(op["x"]).shared(in.b->exact() ? 5 : 1);
  for (int card = 0; card < cards_for(out, {in}); card++) {
    vector<F> x = entries(in, card, n * run), y(n, 1);
    if (in.b->exact())
      for (F& word : x) word = point[1 + Limb(word.v).number] * F(Limb(word.v).value);
    parallel(n, run, [&](i64 i) {
      for (i64 k = 0; k < run; k++) y[i] = y[i] * (*point - x[i * run + k]);
    });
    out.put(card, y);
  }
}
