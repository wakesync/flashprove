// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// MACHINE.md, section 12: coins that are bytes, and the prover's sums under them.
#include "machine.h"

static bool bit(const u8* bytes, i64 i) { return bytes[i / 8] >> i % 8 & 1; }

static vector<F> eq_of(const F* r, int k) {
  vector<F> out = {1};
  for (int a = 0; a < k; a++)
    for (i64 i = 0, n = out.size(); i < n; i++) out.push_back(out[i] * r[a]), out[i] = out[i] - out.back();
  return out;
}

INSTRUCTION(bytes) {
  Buffer& out = buffer(op["out"]);
  out.expect("raw");
  if (!op.flag("packed")) return (void)transcript.strings(op.num("first"), (out.n + 31) / 32).copy(out.on<char>(0), out.n);
  auto all = transcript.strings(op.num("first"), (out.n + 127) / 128 * 3);
  for (i64 i = 0; i < out.n; i++) {
    auto x = [&](int k) { return (u8)all[i / 128 * 96 + 32 * k + i % 32]; };
    out.on<u8>(0)[i] = i % 128 < 96 ? x(i / 32 % 4) % 64 : x(0) / 64 + x(1) / 64 * 4 + x(2) / 64 * 16;
  }
}

INSTRUCTION(unroll) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n"), width = op.num("width");
  for (int card = 0; card < cards_for(out, {in}); card++) {
    const u8* bytes = in.run<u8>("raw", card, n * width / 8);
    for (i64 i = 0, at = out.start(card, n); i < n; i++)
      if (width == 8) out.run<u32>("list", card, n)[i] = bytes[i];
      else out.b->set_integer(card, at + i, bit(bytes, i));
  }
}

INSTRUCTION(weigh) {
  i64 n = op.num("n"), len = op.num("len");
  const u8* bytes = View(op["in"]).run<u8>("raw", 0, n * len);
  F *out = View(op["out"]).shared(n), *w = View(op["w"]).shared(8 * len);
  parallel(n, 8 * len, [&](i64 j) {
    out[j] = 0;
    for (i64 b = 0; b < 8 * len; b++) out[j] += bit(bytes + j * len, b) ? w[b] : F(0);
  });
}

INSTRUCTION(clear) {
  F* r = View(op["r"]).shared(op.num("rounds"));
  vector<F> on_digit = eq_of(View(op["y"]).shared(op.num("bits")), op.num("bits")), out;
  for (auto& name : op["in"]) {
    Buffer& in = buffer(name.find("b") ? name["b"] : name);
    const i64 first = name.num("o", 0), n = name.find("n") ? name.num("n") : in.n;
    if (first + n > in.n) fail("a part passes its bytes");
    vector<F> near = eq_of(r, log2_up(n));
    F& total = out.emplace_back();
    for (i64 i = 0; i < n; i++) total += near[i] * on_digit[in.on<u8>(0)[first + i] % on_digit.size()];
  }
  View(op["out"]).put(out);
}

INSTRUCTION(windows) {
  Buffer& out = buffer(op["out"]);
  i64 n = out.n / 192, len = out.digits ? (n * out.copies() + 511) / 512 : out.n / 1024, ternary[128] = {};
  const u8* bytes = View(op["in"]).run<u8>("raw", 0, 2187 * len);
  for (int k = 1; k < 128; k++) ternary[k] = 3 * ternary[k / 2] + k % 2;
  for (i64 c = 0; c < n * out.copies() && out.digits; c++)
    for (int k = 0; k < 192; k++)
      out.set_integer(c % out.copies(), out.each ? c / cards * 192 + k : k * n + c,
                      bit(bytes + (k % 12 / 4 * 729 + ternary[k / 12 * 4 + k % 4] + ternary[c % 64]) * len, c / 64));
  if (out.digits) return;
  std::ranges::fill(out.data, 0);
  for (i64 j = 0; j < out.n; j++)
    for (int k = 0; k < 128; k++) out.on<u32>(0)[j / 32 * 128 + k] |= u32(bit(bytes + (ternary[k] + ternary[j % 128]) * len, j / 128)) << j % 32;
}

INSTRUCTION(raise) {
  View out = op["out"], in = op["in"], mix = op["mix"];
  i64 chunks = op.num("chunks"), R = op.num("R"), pitch = op.num("pitch"), own = (R + 15) / 16 * 16;
  for (int card = 0; card < cards; card++)
    parallel(192 * chunks, 10 * R, [&, from = in.start(card, 160 * chunks * own), bits = mix.run<int8_t>("int", 0, 1920 * pitch)](i64 i) {
      i128 total = 0;
      for (i64 j = 0; j < 10 * R; j++) total += bits[(i % 192 * 10 + j / R) * pitch + j % R] * in.b->integer(card, from + (i / 12 * 10 + j / R) * own + j % R);
      out.field(card, 192 * chunks)[i] = total;
    });
}

INSTRUCTION(ring) {
  View out = op["out"], in = op["in"];
  i64 rows = op.num("rows"), len = op.num("len"), run = op.num("run"), runs = (rows + run - 1) / run, inner = op.num("inner", 1);
  const u8 *b1 = View(op["b1"]).run<u8>("raw", 0, 16 * len), *b2 = View(op["b2"]).run<u8>("raw", 0, 31 * run),
           *b3 = View(op["b3"]).run<u8>("raw", 0, 61 * runs);
  for (int card = 0; card < cards; card++)
    parallel(runs, 128 * run * len, [&, from = in.start(card, rows * len)](i64 i) {
      i128 second[376] = {};
      for (i64 row = i * run; row < std::min(rows, (i + 1) * run); row++) {
        i128 first[128] = {};
        for (i64 j = 0; j < len; j++)
          for (i128 k = 0, x = in.b->integer(card, from + ((i / inner * run + row % run) * inner + i % inner) * len + j); k < 128; k++)
            first[k] += bit(b1 + 16 * j, k) * x;
        for (int m = 0; m < 248; m++)
          for (int k = 0; k < 128 && bit(b2 + 31 * (row % run), m); k++) second[k + m] += first[k];
      }
#pragma omp critical
      for (int m = 0; m < 488; m++)
        for (int k = 0; k < 376 && bit(b3 + 61 * i, m); k++) out.field(card, 864)[k + m] += second[k];
    });
}
