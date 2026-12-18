// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Tables of bits: MACHINE.md, section 7, but for calls and check sums.
#include "machine.h"

vector<i64> numbers_of(const Json& op, const Json& table) {
  vector<i64> numbers;
  const i64 J1 = table.num("J1"), A = table.num("A"), J2 = table.num("J2"), first = table.num("first"), block = op.num("block");
  const i64 pitch = table.num("pitch", (A + block - 1) / block * block);
  if (first + J1 * J2 * pitch > op.num("numbers")) fail("a table passes the tick's numbers");
  for (i64 place = 0; place < J1 * A * J2; place++) numbers.push_back(first + (place / J2 / A * J2 + place % J2) * pitch + place / J2 % A);
  return numbers;
}

void put_blocks(const View& out, const vector<F>& numbered, i64 block) {
  if (block % cards || numbered.size() % block) fail("the blocks don't divide");
  vector<vector<F>> own(cards);
  for (i64 x = 0; x < numbered.size(); x++) own[x % block * cards / block].push_back(numbered[x]);
  for (int card = 0; card < cards; card++) out.put(card, own[card]);
}

void put_places(const Json& op, const View& out, const vector<vector<F>>& tables) {
  const i64 count = op.num("numbers"), sides = op.num("sides", 1);
  vector<F> numbered(sides * count);
  for (i64 side = 0, t = 0; side < sides; side++)
    for (auto& table : op["tables"]) {
      const F* value = tables[t++].data();
      for (i64 x : numbers_of(op, table)) numbered[side * count + x] = *value++;
    }
  put_blocks(out, numbered, op.num("block"));
}

// The sum of x[lane] over the lanes that are set in a word.
template <class T>
static T lane_sum(u32 word, const T* x) {
  T total = 0;
  for (; word; word &= word - 1) total += x[std::countr_zero(word)];
  return total;
}

INSTRUCTION(formula) {
  View out = op["out"], in = op["planes"];
  i64 places = op.num("places"), R = op.num("R"), slots = op.num("slots"), width = op.num("width"), factors = op.num("factors"), shift = op.num("shift");
  vector<vector<u64>> forms;
  for (auto& form : op["forms"]) {
    forms.push_back({(u64)form.num<i128>("c0", 0)});
    for (auto& c : form["coefs"]) forms.back().push_back(c.as<i128>());
  }
  for (int card = 0; card < cards_for(out, {in}); card++) {
    u32* planes = in.planes(card, (places - 1) * R + slots * width);
    i64 first = out.start(card, places * slots * 32);
    parallel(places * slots * 32, width, [&](i64 i) {
      u32* rows = planes + i / 32 / slots * R + i / 32 % slots * width;
      u64 total = 1;
      for (int f = 0; f < forms.size(); f++) {
        u64 x = forms[f][0];
        for (int b = 1; b < forms[f].size(); b++) x += forms[f][b] * (rows[b - 1] >> i % 32 & 1);
        total = f < factors ? total * x : total + x;
      }
      if (!out.b->set_integer(card, first + i, (i64)total >> shift)) fail("a value doesn't fit the digits of " + out.b->name);
    });
  }
}

INSTRUCTION(values) {
  View out = op["out"], in = op["planes"];
  i64 places = op.num("places"), R = op.num("R"), slots = op.num("slots"), width = op.num("width");
  i128 c0 = op.num<i128>("c0", 0);
  vector<i128> coefs;
  for (auto& c : op["coefs"]) coefs.push_back(c.as<i128>());
  out.b->expect("int");
  if (coefs.size() > width || slots * width > R) fail("width doesn't match coefs or R");
  for (int card = 0; card < cards_for(out, {in}); card++) {
    u32* planes = in.planes(card, (places - 1) * R + slots * width);
    i64 first = out.start(card, places * slots * 32), from = op.num("from", width), on = op.num("on", 0);
    u32* gate = from < width ? View(op["gate"]).planes(card, places * slots) : nullptr;
    parallel(places * slots * 32, width, [&](i64 i) {
      u32* rows = planes + i / 32 / slots * R + i / 32 % slots * width;
      i128 x = c0;
      for (int b = 0; b < coefs.size(); b++) x += coefs[b] * (rows[b] >> i % 32 & (b < from || (gate[i / 32] >> i % 32 & 1) == on));
      if (!out.b->set_integer(card, first + i, x)) fail("a value doesn't fit the digits of " + out.b->name);
    });
  }
}

INSTRUCTION(lanefolds) {
  View out = op["out"], in = op["planes"], weights = op["w"];
  i64 A = op.num("A"), J2 = op.num("J2"), chunks = op.num("J1") * J2, R = op.num("R"), slots = op.num("slots"), c0 = op.num("c0");
  vector<i64> coefs;
  for (auto& c : op["coefs"]) coefs.push_back(c.as<i64>());
  for (int turn = 0, folds = op.num("folds", 1); turn < folds * cards_for(out, {in, weights}); turn++) {
    const int card = turn / folds, f = turn % folds;
    u32* planes = in.planes(card, chunks * A * R);
    F *y = out.field(card, folds * 32 * A) + f * 32 * A, *w = weights.field(card, folds * chunks * slots) + f * chunks * slots;
    parallel(32 * A, chunks * R, [&](i64 i) {
      y[i] = 0;
      for (i64 k = 0; k < chunks * slots; k++) {
        i64 chunk = k / slots, x = c0;
        u32* rows = planes + ((chunk / J2 * A + i / 32) * J2 + chunk % J2) * R + k % slots * coefs.size();
        for (i64 coef : coefs) x += coef * (*rows++ >> i % 32 & 1);
        if (x != (int)x) fail("a value doesn't fit 32 bits");
        y[i] += w[k] * x;
      }
    });
  }
}

INSTRUCTION(binary) {
  View out = op["out"], in = op["in"];
  i64 n = op.num("n"), width = op.num("width");
  F offset = op.num<F>("offset", 0);
  in.expect_numbers();
  for (int card = 0; card < cards_for(out, {in}); card++) {
    F* y = out.field(card, n * width);
    for (i64 i = 0, first = in.start(card, n); i < n; i++) {
      u128 x = (in.b->value(card, first + i) + offset).v;
      for (int b = 0; b < width; b++, x /= 2) y[i * width + b] = x % 2;
      if (x && offset.v && options.count("--check")) fail("entry " + to_string(i) + " of " + in.b->name + " doesn't fit the width");
    }
  }
}

// out[128 k' + k] += the sum over i < rows of bits(k', i) x in[128 i + k].
static void add_rows(F* out, const F* in, i64 rows, Bits bits) {
  parallel(128, 16 * rows, [&](int k1) {
    for (i64 i = 0; i < rows; i++)
      if (bits(k1, i))
        for (int k = 0; k < 128; k++) out[128 * k1 + k] += in[128 * i + k];
  });
}

INSTRUCTION(subsets) {
  View out = op["out"], in = op["in"], left = op["left"], matrix = op["bits"];
  i64 rows = op.num("rows"), len = op.num("len");
  in.b->expect("int");
  for (int card = 0; card < cards_for(out, {in, left, matrix}); card++) {
    std::vector<F> y(128 * rows, 0);
    Bits bits = matrix.bits(card, len);
    i64 first = in.start(card, rows * len);
    parallel(rows, 16 * len, [&](i64 i) {
      for (i64 j = 0; j < len; j += 32) {
        i128 x[32] = {};
        for (int l = 0; l < 32 && j + l < len; l++) x[l] = in.b->integer(card, first + i * len + j + l);
        for (int k = 0; k < 128; k++) y[128 * i + k] += lane_sum(bits.word(k, j / 32), x);
      }
    });
    add_rows(out.field(card, 128 * 128), y.data(), rows, left.bits(card, rows));
  }
}

INSTRUCTION(bitsum) {
  View out = op["out"], in = op["in"], matrix = op["bits"];
  i64 rows = op.num("rows");
  for (int card = 0; card < cards_for(out, {in, matrix}); card++) {
    vector<F> x(128 * rows);
    for (i64 i = 0, from = in.start(card, 128 * rows); i < 128 * rows; i++) x[i] = in.b->value(card, from + i);
    add_rows(out.field(card, 128 * 128), x.data(), rows, matrix.bits(card, rows));
  }
}

INSTRUCTION(gram) {
  View in = op["planes"];
  i64 J1 = op.num("J1"), A = op.num("A"), J2 = op.num("J2"), R = op.num("R"), places = J1 * A * J2, n = J1 * J2 * R;
  for (int card = 0; card < cards; card++) {
    u32* planes = in.planes(card, places * R);
    // The words of i = chunk x R + row start at first(i) and lie a step apart.
    i64 step = J2 * R;
    auto first = [&](i64 i) { return planes + i / step * A * step + i % step; };
    for (auto& claim : op["claims"]) {
      F *wa = View(claim["wa"]).field(card, A), *wl = View(claim["wl"]).field(card, 32), *z = View(claim["z"]).field(card, n);
      parallel(n, 8 * A, [&](i64 i) {
        u32* words = first(i);
        F total;
        for (i64 a = 0; a < A; a++) total += wa[a] * lane_sum(words[a * step], wl);
        z[i] = total;
      });
    }
    if (!op.find("psi")) continue;

    View L = op["L"];
    if (i64 period = op.num("period", 0)) {
      Bits psi = View(op["psi"]).bits(card, 32 * period);
      const int8_t* mix = View(op["mix"]).run<int8_t>("int", 0, 1280 * ((A - 1) / period + 1));
      i64 pitch = (R + 15) / 16 * 16, from = L.start(card, 160 * J1 * J2 * pitch);
      for (i64 i = 0; i < 160 * J1 * J2 * pitch; i++) L.b->set_integer(card, from + i, 0);
      parallel(n, 16 * A, [&](i64 i) {
        i64 total[160] = {}, count[128];
        for (i64 a = 0; a < A; a++) {
          for (int k = 0; k < 128; k++) count[k] = std::popcount(first(i)[a * step] & psi.word(k, a % period)) + (a % period ? count[k] : 0);
          for (int k = 0; k < 1280 && ((a + 1) % period == 0 || a + 1 == A); k++) total[k / 8] += mix[a / period * 1280 + k] * count[k / 80 * 8 + k % 8];
        }
        for (int k = 0; k < 160; k++)
          if (!L.b->set_integer(card, from + (i / R * 160 + k) * pitch + i % R, total[k])) fail(L.b->name + " has too few digits");
      });
      continue;
    }
    i64 from = L.start(card, 128 * n);
    Bits psi = View(op["psi"]).bits(card, 32 * A);
    parallel(n, 16 * A, [&](i64 i) {
      i64 count[128] = {};
      u32* words = first(i);
      for (i64 a = 0; a < A; a++)
        for (int k = 0; k < 128; k++) count[k] += std::popcount(words[a * step] & psi.word(k, a));
      for (int k = 0; k < 128; k++)
        if (!L.b->set_integer(card, from + 128 * i + k, count[k])) fail(L.b->name + " has too few digits");
    });
  }
}
