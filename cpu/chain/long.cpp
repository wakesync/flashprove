// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions that LONG.md section 1 adds.
#include "../machine.h"

INSTRUCTION(power) {
  vector<i64> dims = op.nums("dims");
  View out = op["out"], base = op["base"], in = op["in"];
  out.b->expect("g127"), base.b->expect("g127"), in.expect_numbers();
  if (!out.b->each && out.depends_on_card()) fail(out.b->name + " is shared, but its view depends on the card");
  i64 n = 1;
  for (i64 d : dims) n *= d;
  for (int card = 0; n && card < cards_for(out, {base, in}); card++) {
    vector<i64> where = out.entries(card, dims, 0, n), bases = base.entries(card, dims, 0, n), exponents = in.entries(card, dims, 0, n);
    vector<G> factors(n);
    parallel(n, 64, [&](i64 i) {
      if (in.b->digits && in.b->integer(card, exponents[i]) < 0) fail(in.b->name + " has a negative entry");
      factors[i] = power(base.b->on<G>(card)[bases[i]], in.b->value(card, exponents[i]).v);
    });
    G* product = out.b->on<G>(card);
    for (i64 e : where) product[e] = 1;
    for (i64 i = 0; i < n; i++) product[where[i]] *= factors[i];
  }
}

INSTRUCTION(recast) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n");
  for (int card = 0; card < cards_for(out, {in}); card++) memcpy(out.planes(card, 4 * n), in.run<G>(in.b->kind == "field" ? "field" : "g127", card, n), 16 * n);
}

INSTRUCTION(draw) {
  Buffer& out = buffer(op["out"]);
  i64 m = out.n, n = op.num("n");
  out.expect("list");
  if (m > n) fail("more draws than places");
  for (i64 i = 0; i < m; i++) out.on<u32>(0)[i] = i * n / m + modulo(transcript.strings(op.num("first") + i), (i + 1) * n / m - i * n / m);
}

INSTRUCTION(order) {
  Buffer& out = buffer(op["out"]);
  out.expect("list");
  vector<std::pair<u64, u32>> numbers(out.n);
  parallel(out.n, 100, [&](i64 i) { numbers[i] = {item<u64>(transcript.strings(op.num("first") + i / 4), i % 4), i}; });
  std::ranges::sort(numbers);
  for (i64 i = 0; i < out.n; i++) out.on<u32>(0)[numbers[i].second] = i;
}

static void wired_trees(const Json& op) {
  View in = op["in"];
  const i64 size = op.num("size"), pages = op.num("pages"), lines = op.num("lines"), width = op.num("width");
  vector<View> levels(op["out"].begin(), op["out"].end());
  if (op.find("top")) {
    for (int card = 0; card < cards_for(levels[0], {in}); card++) {
      const G* cells = in.field<G>(card, pages * size);
      const u32* wires = View(op["wires"]).run<u32>("list", card, lines * width);
      G* roots = levels[0].field<G>(card, pages * width);
      parallel(pages * width, lines, [&](i64 e) {
        roots[e] = 1;
        for (i64 j = 0; j < lines; j++)
          if (const u32 w = wires[j * width + e % width]; w < size) roots[e] = roots[e] * cells[e / width * size + w];
      });
    }
    return;
  }
  vector<i64> rows = {op.num("rows")};
  while (rows.back() > 1) rows.push_back(rows.back() / 2 + (rows.back() / 2 % 2 && rows.back() > 2));
  if (rows.size() != levels.size() || lines > rows[0] || (rows[0] > 1 && rows[0] % 2)) fail("the levels don't match the rows");
  for (int card = 0; card < cards_for(levels[0], {in}); card++) {
    const G* cells = in.field<G>(card, pages * size);
    const u32* wires = View(op["wires"]).run<u32>("list", card, lines * width);
    for (int l = 0; l < levels.size(); l++) {
      G *level = levels[l].field<G>(card, pages * rows[l] * width), *below = l ? levels[l - 1].field<G>(card, pages * rows[l - 1] * width) : nullptr;
      parallel(pages * rows[l], width, [&](i64 row) {
        const i64 page = row / rows[l], j = row % rows[l];
        for (i64 i = 0; i < width; i++) {
          G& x = level[row * width + i];
          if (l) x = 2 * j < rows[l - 1] ? below[(page * rows[l - 1] + 2 * j) * width + i] * below[(page * rows[l - 1] + 2 * j + 1) * width + i] : 1;
          else if (j < lines) x = wires[j * width + i] < size ? cells[page * size + wires[j * width + i]] : 1;
        }
      });
    }
  }
}

INSTRUCTION(trees) { wired_trees(op); }
