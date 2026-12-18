// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Advice: MACHINE.md, section 14.
#include "machine.h"

static const u128 HALF = u128(1) << 125, SIGNED = (u128(1) << 120) / 255 * 128;

INSTRUCTION(advice) {
  const View out = op["out"];
  const u128 q = View(op["q"]).shared(1)->v;
  std::ranges::fill(out.b->data, 0);
  for (int card = 0; card < cards; card++) {
    i64 first = 0;
    for (const Json& section : op["sections"].items) {
      const View in = section["in"];
      const F* numbers = in.field(card, in.b->n);
      const u128 offset = section.flag("signed") * SIGNED;
      u32* planes = out.planes(card, 8 * (first + in.b->n)) + 8 * first;
      parallel(in.b->n / 32, 8192, [&](i64 place) {
        for (int lane = 0; lane < 32; lane++) {
          const u128 x = numbers[32 * place + lane].v, forms[] = {x + offset, x < HALF ? x : x < q ? x - q + 2 * HALF : 0};
          for (int row = 0; row < 256; row++) planes[256 * place + row] |= u32(forms[row / 128] >> row % 128 & 1) << lane;
        }
      });
      first += in.b->n;
    }
  }
}

// out += in x the digits of w.
template <class T> static void add_product(T* out, const u64* in, int n, F w) {
  for (int i = 0; i < n; i++)
    for (int d = 0; d < 8; d++) out[i + d] += T(in[i]) * u64(w.v >> 16 * d & 65535);
}

INSTRUCTION(digitsum) {
  const i64 chunks = op.num("chunks"), A = op.num("A");
  const u128 offset = op.flag("signed") * SIGNED;
  const F *wa = View(op["wa"]).shared(A), *wl = View(op["wl"]).shared(32);
  for (int card = 0; card < cards; card++) {
    F *out = View(op["out"]).field(card, 22 * chunks), *in = View(op["in"]).field(card, 32 * A * chunks);
    parallel(chunks, 2048 * A, [&](i64 k) {
      u128 total[22] = {};
      for (i64 a = 0; a < A; a++) {
        u64 place[15] = {}, digits[8];
        for (int lane = 0; lane < 32; lane++) {
          for (int d = 0; d < 8; d++) digits[d] = (in[32 * (k * A + a) + lane].v + offset) >> 16 * d & 65535;
          add_product(place, digits, 8, wl[lane]);
        }
        add_product(total, place, 15, wa[a]);
      }
      for (int j = 0; j < 22; j++) out[22 * k + j].v = total[j];
    });
  }
}
