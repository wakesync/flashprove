// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Limbs: MACHINE.md, section 14.
#include "machine.h"

static int digit(F a, int d) { return int((a + F::reduce(~u128(0) / 255 * 128)).v >> 8 * d & 255) - 128; }

static const uint16_t* matrix_of(const Json& op, int card) {
  View in = op["in"];
  if (!in.b->exact()) fail(in.b->name + " is no bf16 buffer");
  return in.b->on<uint16_t>(card) + in.start(card, op.num("rows") * op.num("len"));
}

INSTRUCTION(digitfold) {
  i64 rows = op.num("rows"), len = op.num("len");
  for (int card = 0; card < cards_for(op["out"], {op["in"], op["a"], op["b"]}); card++) {
    const uint16_t* x = matrix_of(op, card);
    F *a = View(op["a"]).field(card, rows), *b = View(op["b"]).field(card, len), *out = View(op["out"]).field(card, 64);
    vector<i128> sums(64 * len), coefs(64);
    parallel(16, rows * len, [&](i64 d) {
      for (i64 i = 0; i < rows; i++)
        for (i64 j = 0, factor = digit(a[i], d); j < len; j++) {
          Limb limb(x[i * len + j]);
          sums[(16 * limb.number + d) * len + j] += factor * limb.value;
        }
    });
    for (int k = 0; k < 64; k++)
      for (i64 j = 0; j < len; j++)
        for (int e = 0; e < 16; e++) coefs[k / 16 * 8 + k % 16 + e] += sums[k * len + j] * digit(b[j], e);
    if (op.find("sums")) View(op["sums"]).put(card, vector<F>(sums.begin(), sums.end()));
    for (int k = 0; k < 63 && !op.find("sums"); k++) coefs[k + 1] += coefs[k] >> 8, coefs[k] &= 255;
    for (int k = 0; k < 64; k++) out[k] += F(coefs[k]);
  }
}

INSTRUCTION(limbsums) {
  i64 rows = op.num("rows"), len = op.num("len"), down = op.flag("down");
  for (int card = 0; card < cards_for(op["out"], {op["in"], op["w"]}); card++) {
    const uint16_t* x = matrix_of(op, card);
    F* w = View(op["w"]).field(card, down ? rows : 4 * len);
    vector<F> out(down ? 4 * len : rows);
    for (i64 i = 0; i < rows; i++)
      for (i64 j = 0; j < len; j++) {
        Limb limb(x[i * len + j]);
        i64 k = limb.number * len + j;
        out[down ? k : i] += w[down ? i : k] * F(limb.value);
      }
    View(op["out"]).put(card, out);
  }
}

// On (card, fold, limb, column).
static vector<F>& rest_of(const Json& op) {
  Buffer& b = *View(op["rest"]).b;
  if (!b.object.has_value()) b.object = vector<F>(cards * 16 * b.n);
  return std::any_cast<vector<F>&>(b.object);
}

// This prover defers nothing, so it only folds.
INSTRUCTION(early) {
  if (!op.find("rest")) return;
  vector<F>& rest = rest_of(op);
  i64 quarter = rest.size() / cards / 8, rows = 0;
  for (auto& part : op["parts"]) rows += part.num("rows");
  for (int card = 0; card < cards; card++) {
    F *out = View(op["out"]).field(card, 2 * quarter), *w = View(op["w"]).field(card, 2 * rows);
    for (auto& part : op["parts"]) {
      View x = part;
      for (i64 i = 0, len = part.num("len"); i < part.num("rows"); i++, w++, x.o += part.num("stride"))
        for (i64 j = 0, first = x.start(card, len); j < len; j++)
          for (auto [limb, f] = std::pair{Limb(x.b->on<uint16_t>(card)[first + j]), 0}; f < 2; f++)
            (limb.number == 1 ? out[f * quarter + j] : rest[(4 * (2 * card + f) + limb.number) * quarter + j]) += w[f * rows] * F(limb.value);
    }
  }
}

INSTRUCTION(restsums) {
  const vector<F>& rest = rest_of(op);
  const i64 n = rest.size() / cards, width = op.num("width"), places = n / 8 / width, by_word = op["by"].text == "word";
  for (int card = 0; card < cards; card++) {
    F* w = op.find("w") ? View(op["w"]).field(card, by_word ? 2 * places : 4 * width) : nullptr;
    vector<F> out(!w ? n : by_word ? 4 * width : 2 * places);
    for (i64 i = 0; i < n; i++) {
      i64 word = i / (n / 8) % 4 * width + i % width, place = i / (n / 2) * places + i / width % places;
      if (w) out[by_word ? word : place] += w[by_word ? place : word] * rest[card * n + i];
      else out[i] = rest[card * n + i];
    }
    View(op["out"]).put(card, out);
  }
}
