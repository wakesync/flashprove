// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The drawn prime: MACHINE.md, section 14.
#include "machine.h"

// The strong test, with the bases that follow this string.
static bool passes(u128 c, u64 first) {
  work_modulo(c);
  int s = 1;
  while ((c - 1) % (u128(2) << s) == 0) s++;
  for (int b = 1; b <= 208; b++) {
    F x = power(1 + modulo(transcript.strings(first + b), c - 1), c >> s);
    bool passed = x.v == 1;
    for (int j = 0; j < s; j++, x *= x) passed |= x.v == c - 1;
    if (!passed) return false;
  }
  return true;
}

static u128 search(u64 first) {
  const u128 least = (u128(1) << 125) + 1;
  for (int i = 0; i < 16384; i++, first += 209) {
    const u128 c = least + 2 * modulo(transcript.strings(first), u128(7) << 121);
    if (c != least && passes(c, first)) return c;
  }
  return least + 26;
}

INSTRUCTION(prime) {
  const View out = op["out"];
  const u128 q = search(op.num("first"));
  work_modulo(q);
  vector<F> all = {power(q / 2 + 1, 2048)};
  while (all.size() < 4096) all.push_back(2 * all.back());
  drawn_prime = {out.b->name, q, all};
  all.push_back(q);
  out.put(all);
}

INSTRUCTION(spell) {
  const View out = op["out"], in = op["in"], weights = op["w"];
  const i64 n = op.num("n"), width = op.num("width");
  const i128 base = i128(1) << width, half = op.flag("signed") * base / 2;
  for (int card = 0; card < cards_for(out, {in, weights}); card++) {
    F *y = out.field(card, n), *x = in.field(card, n), *w = weights.field(card, 128 / width);
    parallel(n, 16, [&](i64 i) {
      i128 rest = x[i].v;
      if (rest >> 126) fail("entry " + to_string(i) + " isn't under 2^126");
      y[i] = 0;
      for (int j = 0; j < 128 / width; j++, rest = (rest + half) >> width) y[i] += w[j] * (((rest + half) & (base - 1)) - half);
    });
  }
}

FIELD_INSTRUCTION(tobits, "in") {
  const View out = op["out"], in = op["in"];
  const i64 n = op.num("n");
  out.b->expect("bits"), out.b->check(0, n);
  std::ranges::fill(out.b->data, 0);
  for (int card = 0; card < cards_for(out, {in}); card++) {
    const F* x = in.field<F>(card, n);
    for (i64 j = 0; j < n; j++)
      for (int k = 0; k < 128; k++) out.b->on<u32>(card)[j / 32 * 128 + k] |= u32(x[j].v >> k & 1) << j % 32;
  }
}

INSTRUCTION(divide) {
  const i64 count = op.num("count"), n = op.num("n"), width = op.num("width");
  F *out = View(op["out"]).shared(count * width), *rests = View(op["rest"]).shared(count), *in = View(op["in"]).shared(count * n);
  const u128 by = View(op["by"]).shared(1)->v;
  if (n > 160 || width > 8 * n || !by || by >> 126) fail("a size or the divisor is out of range");
  for (i64 i = 0; i < count; i++, in += n, out += width) {
    vector<u8> bytes(n + 17);
    i128 carry = 0;
    for (i64 j = 0; j < bytes.size(); j++) {
      const i128 x = j >= n ? 0 : in[j].v > P / 2 ? in[j].v - P : in[j].v;
      bytes[j] = carry += x & 255;
      carry = (carry >> 8) + (x >> 8);
    }
    u128 rest = carry < 0 ? by - 1 : 0;
    for (i64 b = 8 * bytes.size(); b--;) {
      rest = 2 * rest + (bytes[b / 8] >> b % 8 & 1);
      if (b < width) out[b] = rest / by;
      rest %= by;
    }
    rests[i].v = rest;
  }
}
