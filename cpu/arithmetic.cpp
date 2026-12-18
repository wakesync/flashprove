// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Arithmetic, coins and messages: MACHINE.md, sections 3 and 4.
#include "machine.h"

vector<i64> strided(i64 first, vector<i64> s, const vector<i64>& dims, i64 from, i64 to) {
  if (s.size() > dims.size()) fail("more strides than dims");
  s.resize(dims.size());
  vector<i64> i(dims.size()), out(to - from);
  for (int d = dims.size(); d--; from /= dims[d]) {
    i[d] = from % dims[d];
    first += s[d] * i[d];
  }
  for (i64& x : out) {
    x = first;
    for (int d = dims.size(); d--;) {
      first += s[d];
      if (++i[d] < dims[d]) break;
      first -= s[d] * dims[d];
      i[d] = 0;
    }
  }
  return out;
}

vector<i64> View::entries(int card, const vector<i64>& dims, i64 from, i64 to) const {
  vector<i64> out = strided(o + c * card, s, dims, from, to);
  for (auto& l : list)
    for (i64 i = 0; i64 e : l.entries(card, dims, from, to)) out[i++] += ls * l.b->on<u32>(card)[e];
  for (i64 e : out)
    if (u64(e) >= b->n) b->check(e, 1);
  return out;
}

static i64 volume(const vector<i64>& dims) {
  i64 n = 1;
  for (i64 d : dims) n *= d;
  return n;
}

// Calls f(card, from, to) on pieces of the indices.
static void walk(int n_cards, const vector<i64>& dims, auto f) {
  for (int card = 0; card < n_cards; card++) in_pieces(volume(dims), 4096, [&](i64 from, i64 to) { f(card, from, to); });
}

static void refuse_overlap(const vector<i64>& dims, const View& out, const vector<View>& in) {
  for (auto& v : in) {
    if (v.b != out.b || !volume(dims)) continue;
    vector<bool> written(out.b->n);
    for (i64 e : out.entries(0, dims, 0, volume(dims))) written[e] = true;
    for (i64 e : v.entries(0, dims, 0, volume(dims)))
      if (written[e]) fail("the output overlaps an input in " + out.b->name);
  }
}

FIELD_INSTRUCTION(const, "out") {
  Buffer& out = buffer(op["out"]);
  out.check(0, op["data"].items.size());
  if (out.kind != "list") out.expect(kind_of<F>);
  for (int card = 0; card < out.copies(); card++)
    for (i64 i = 0; auto& x : op["data"])
      if (out.kind == "list") out.on<u32>(card)[i++] = x.as<u32>();
      else out.on<F>(card)[i++] = x.as<F>();
}

INSTRUCTION(zero) { std::ranges::fill(buffer(op["out"]).data, 0); }

FIELD_INSTRUCTION(sum, "out") {
  vector<i64> dims = op.nums("dims");
  View out = op["out"];
  vector<View> in(op["in"].begin(), op["in"].end());
  F scale = op.num<F>("scale", 1);
  out.b->expect(kind_of<F>);
  refuse_overlap(dims, out, in);
  int n_cards = out.depends_on_card() ? cards : 1;
  for (auto& v : in) {
    v.expect_numbers<F>();
    if (v.depends_on_card()) n_cards = cards;
  }
  if (!op.flag("add"))
    walk(n_cards, dims, [&](int card, i64 from, i64 to) {
      vector<i64> where = out.entries(card, dims, from, to);
#pragma omp critical
      for (i64 e : where) out.b->on<F>(card)[e] = 0;
    });
  walk(n_cards, dims, [&](int card, i64 from, i64 to) {
    vector<F> product(to - from, scale);
    for (auto& v : in)
      for (i64 i = 0; i64 e : v.entries(card, dims, from, to)) product[i++] *= v.b->value<F>(card, e);
    vector<i64> where = out.entries(card, dims, from, to);
    F* total = out.b->on<F>(card);
#pragma omp critical
    for (i64 i = 0; i < to - from; i++) total[where[i]] += product[i];
  });
}

INSTRUCTION(copy) {
  vector<i64> dims = op.nums("dims");
  View out = op["out"], in = op["in"];
  if (in.b->kind == "list" && out.b->digits)
    return walk(cards_for(out, {in}), dims, [&](int card, i64 from, i64 to) {
      vector<i64> source = in.entries(card, dims, from, to), target = out.entries(card, dims, from, to);
      for (i64 i = 0; i < to - from; i++)
        if (!out.b->set_integer(card, target[i], in.b->on<u32>(card)[source[i]])) fail(out.b->name + " has too few digits");
    });
  in.b->expect(out.b->kind);
  if (in.b->digits != out.b->digits || in.b->kind == "bits" || in.b->bf16 != out.b->bf16) fail("can't copy " + in.b->name + " to " + out.b->name);
  refuse_overlap(dims, out, {in});
  walk(cards_for(out, {in}), dims, [&](int card, i64 from, i64 to) {
    int arrays = in.b->arrays(), width = in.b->size() / in.b->n / arrays;
    vector<i64> source = in.entries(card, dims, from, to), target = out.entries(card, dims, from, to);
    for (int d = 0; d < arrays; d++)
      for (i64 i = 0; i < to - from; i++)
        memcpy(out.b->on<u8>(card) + (d * out.b->n + target[i]) * width, in.b->on<u8>(card) + (d * in.b->n + source[i]) * width, width);
  });
}

INSTRUCTION(index) {
  vector<i64> dims = op.nums("dims");
  View out = op["out"];
  vector<View> in;
  if (op.find("in"))
    for (auto& term : op["in"]) in.emplace_back(term["view"]).b->expect("list");
  out.b->expect("list");
  refuse_overlap(dims, out, in);
  walk(cards_for(out, in), dims, [&](int card, i64 from, i64 to) {
    vector<i64> x = strided(op.num("o", 0), op.nums("s"), dims, from, to);
    for (int t = 0; t < in.size(); t++) {
      auto& term = op["in"].items[t];
      i64 div = term.num("div", 1), mod = term.num("mod", 0), mul = term.num("mul", 1);
      for (i64 i = 0; i64 e : in[t].entries(card, dims, from, to)) {
        i64 y = in[t].b->on<u32>(card)[e] / div;
        x[i++] += mul * (mod ? y % mod : y);
      }
    }
    for (i64 i = 0; i64 e : out.entries(card, dims, from, to)) out.b->on<u32>(card)[e] = x[i++];
  });
}

FIELD_INSTRUCTION(eq, "out") {
  View out = op["out"], point = op["r"];
  i64 n = op.num("n");
  for (int card = 0; card < cards_for(out, {point}); card++) {
    F* r = point.field<F>(card, log2_up(n));
    vector<F> table = {1};
    for (i64 half = 1; half < n; half *= 2, r++) {
      table.resize(2 * half);
      parallel(half, 1, [&](i64 i) {
        table[half + i] = table[i] * *r;
        table[i] = table[i] - table[half + i];
      });
    }
    table.resize(n);
    out.put(card, table);
  }
}

INSTRUCTION(bitweights) {
  View out = op["out"], matrix = op["bits"], weights = op["w"];
  i64 n = op.num("n"), period = op.num("period", n);
  for (int card = 0; card < cards_for(out, {matrix, weights}) && n; card++) {
    F *y = out.field(card, n), *w = weights.field(card, 128 * ((n - 1) / period + 1));
    Bits bits = matrix.bits(card, period);
    parallel(n, 128, [&](i64 j) {
      y[j] = 0;
      for (int k = 0; k < 128; k++) y[j] += if_set(bits(k, j % period), w[j / period * 128 + k]);
    });
  }
}

INSTRUCTION(powers) {
  View out = op["out"], weights = op["w"], points = op[op.find("pos") ? "pos" : "x"];
  i64 len = op.num("len"), t = op.num("t"), step = op.flag("woven") ? cards : 1;
  for (int card = 0; card < cards_for(out, {weights, points}); card++) {
    F *y = out.field(card, len), *w = weights.field(card, t);
    vector<F> x(t);
    for (i64 q = 0; q < t; q++)
      if (op.find("pos")) {
        i64 n = op.num("n"), pos = points.run<u32>("list", card, t)[q], reversed = 0;
        for (int b = 0; b < log2_up(n); b++) reversed = 2 * reversed + (pos >> b & 1);
        x[q] = power(root_of_unity(n), reversed);
      } else {
        x[q] = points.field(card, t)[q];
      }
    if (!op.flag("add")) std::fill_n(y, len, 0);
    in_pieces(len, 2048, [&](i64 from, i64 to) {
      for (i64 q = 0; q < t; q++) {
        F term = w[q] * power(x[q], step * from + card % step), ratio = power(x[q], step);
        for (i64 i = from; i < to; i++, term *= ratio) y[i] += term;
      }
    });
  }
}

FIELD_INSTRUCTION(spread, "out") {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n");
  for (int card = 0; card < cards; card++) {
    vector<F> total(n);
    for (int other = 0; other < cards; other++) {
      F* x = in.field<F>(other, cards * n) + card * n;
      for (i64 i = 0; i < n; i++) total[i] += x[i];
    }
    out.put(card, total);
  }
}

INSTRUCTION(work) { transcript.work(op.num("bits")); }

FIELD_INSTRUCTION(coins, "out") {
  if (buffer(op["out"]).kind == "ext") return binary_coins(op["out"], op.num("first"));
  View out = op["out"];
  for (int card = 0; card < out.b->copies(); card++) out.put(card, transcript.coins<F>(out.b->n, op.num("first") + card * out.b->n));
}

INSTRUCTION(coinbits) {
  Buffer& out = buffer(op["out"]);
  const i64 count = out.kind == "list" ? (out.n + 255) / 256 : out.n / 2;
  for (int card = 0; card < out.copies(); card++) {
    string bytes = transcript.strings(op.num("first") + card * count, count);
    if (out.kind != "list") bytes.copy(out.on<char>(card), out.size());
    else
      for (i64 i = 0; i < out.n; i++) out.on<u32>(card)[i] = bytes[i / 8] >> i % 8 & 1;
  }
}

INSTRUCTION(random) {
  View out = op["out"];
  const string& key = secret_keys.at(op["key"].text);
  i64 n = out.b->n, label = op.num("label");
  if (out.b->kind != "field") {
    for (i64 card = 0; card < out.b->copies(); card++)
      for (i64 i = 0; i < out.b->size(); i += 64) secret_block(key, label, card, i / 64).copy(out.b->on<char>(card) + i, out.b->size() - i);
#ifdef CHAIN
    for (i64 i = 0; out.b->kind == "g127" && i < n * out.b->copies(); i++) out.b->on<G>(0)[i] = G::reduce(out.b->on<G>(0)[i].v);
#endif
    return;
  }
  for (i64 card = 0; card < out.b->copies(); card++)
    parallel((n + 3) / 4, 50, [&](u64 j) {
      const auto x = four_elements(key, label, card, j);
      for (i64 i = 4 * j; i < 4 * j + 4 && i < n; i++) out.field(card, n)[i].v = x[i % 4];
    });
}

FIELD_INSTRUCTION(send, "in") {
  View in = op["in"];
  i64 n = op.num("n");
  string bytes;
  for (int card = 0; card < in.b->copies(); card++) bytes += bytes_of(in.field<F>(card, n), n);
  transcript.send(bytes);
}

// Runs only under --check.
FIELD_INSTRUCTION(check, "in") {
  View in = op["in"];
  i64 n = op.num("n");
  for (int card = 0; card < cards; card++)
    for (i64 i = 0; i < n; i++)
      if (in.field<F>(card, n)[i].v) fail("entry " + to_string(i) + " on card " + to_string(card) + " is not 0");
}
