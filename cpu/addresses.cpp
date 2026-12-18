// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Instructions on lists of addresses: MACHINE.md, section 17.
#include "machine.h"

INSTRUCTION(hot) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n"), shift = op.num("shift"), rows = 1 << op.num("bits"), stride = op.num("stride");
  out.b->expect("int");
  for (int card = 0; card < cards_for(out, {in}); card++) {
    const u32* list = in.run<u32>("list", card, n);
    i64 first = out.start(card, (rows - 1) * stride + n);
    parallel(rows * n, 1, [&](i64 i) { out.b->set_integer(card, first + i / n * stride + i % n, (list[i % n] >> shift) % rows == i / n); });
  }
}

INSTRUCTION(pick) {
  View out = op["out"], in = op["in"], table = op["table"];
  i64 n = op.num("n"), shift = op.num("shift"), rows = 1l << op.num("bits");
  for (int card = 0; card < cards_for(out, {in, table}); card++) {
    const u32* list = in.run<u32>("list", card, n);
    F *to = out.field(card, n), *from = table.field(card, rows);
    parallel(n, 1, [&](i64 i) { to[i] = from[(list[i] >> shift) % rows]; });
  }
}

INSTRUCTION(scatter) {
  View out = op["out"];
  i64 n = op.num("n"), run = op.num("run"), len = op.num("len"), bits = log2_up(len);
  const u32* list = View(op["in"]).run<u32>("list", 0, n);
  const F *high = View(op["high"]).shared(n / run), *low = View(op["low"]).shared(run);
  vector<vector<F>> totals(cards, vector<F>(len));
  for (i64 i = 0; i < n; i++) totals.at(list[i] >> bits).at(list[i] % (1 << bits)) += high[i / run] * low[i % run];
  for (int card = 0; card < cards; card++) out.put(card, totals[card]);
}
