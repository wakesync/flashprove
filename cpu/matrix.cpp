// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The check matrix and its sums (MATRIX.md), and the index (MACHINE.md, section 13).
#include <array>
#include <numeric>

#include "machine.h"

struct Dealing {
  int k;
  i64 block;
  vector<i64> place;  // of each slot
  vector<bool> flip;  // of each place
  vector<i64> f;      // the first sums, in the order of the mix
  vector<int> a;      // a(i, l) is entry 16 i + l

  i64 checks() const { return f.size() / block * 16; }
  // Calls visit with the number of each first sum that holds this slot.
  void halves(i64 slot, auto visit) const {
    for (int q = 0; q <= k; q++)
      if (q < k ? slot >> q & 1 : slot % 2 == 0) visit((slot >> k) * (k + 1) + q);
  }
  // What a first sum starts from.
  int offset(i64 sum) const { return sum < (place.size() >> k) * (k + 1) ? -(1 << k) / 4 : 0; }
};

struct Matrix {
  i64 slots, width;
  vector<Dealing> dealings;
  vector<bool> signs;  // secret, and part of the flips
};

static const Matrix& matrix_of(const Json& op, const char* role = "matrix") {
  Matrix* K = std::any_cast<Matrix>(&buffer(op[role]).object);
  if (!K) fail("the matrix was not drawn");
  return *K;
}

// The indices below n, sorted by the keys that start at word "first".
static vector<i64> sorted(const string& bytes, i64 first, i64 n) {
  vector<i64> order(n);
  std::iota(order.begin(), order.end(), 0);
  std::ranges::stable_sort(order, {}, [&](i64 i) { return item<u64>(bytes, first + i); });
  return order;
}

// One try, from the strings that begin at "next".
static Matrix draw(const Json& op, u64& next, const Transcript& transcript) {
  i64 S = op.num("slots"), A = op.num("range");
  Matrix K = {S, op.num("width")};
  for (auto& sizes : op["dealings"]) {
    Dealing d = {sizes["k"].as<int>(), sizes.num("block")};
    if (S % (1 << d.k)) fail("the slots are no whole number of cubes");
    i64 sums = ((S >> d.k) * (d.k + 1) + d.block - 1) / d.block * d.block;
    string bytes = transcript.strings(next, (S + 5 * sums) / 4);
    next += bytes.size() / 32;
    d.place = sorted(bytes, 0, S);
    if (K.dealings.empty()) std::iota(d.place.begin(), d.place.end(), 0);
    for (i64 x = 0; x < S; x++) d.flip.push_back(item<u64>(bytes, x) & 1);
    d.f = sorted(bytes, S, sums);
    for (i64 i = 0; i < 16 * sums; i++) d.a.push_back(item<uint16_t>(bytes, 4 * (S + sums) + i) % A - A / 2);
    K.dealings.push_back(d);
  }
  return K;
}

// Whether four places share their cube in all dealings.
static bool crowded(const Matrix& K) {
  vector<u64> cubes(K.slots);
  for (auto& d : K.dealings)
    for (i64 slot = 0; slot < K.slots; slot++) cubes[d.place[slot]] = cubes[d.place[slot]] << 21 | slot >> d.k;
  std::ranges::sort(cubes);
  for (i64 i = 3; i < K.slots; i++)
    if (cubes[i] == cubes[i - 3]) return true;
  return false;
}

INSTRUCTION(matrix) {
  u64 next = 0;
  Transcript from;
  from.seed = little(4, op.num("slots")) + little(4, op.num("range")), from.tag = MATRIX;
  for (auto& d : op["dealings"]) {
    i64 S = op.num("slots"), k = d.num("k"), c = d.num("block");
    from.seed += little(4, k) + little(4, c);
    next += op.num("fixed") * 2 * (S + 5 * (((S >> k) * (k + 1) + c - 1) / c * c));
  }
  Matrix K = draw(op, next, from);
  for (int attempt = 1; attempt < 8 && crowded(K); attempt++) K = draw(op, next, from);
  K.signs.resize(K.slots);
  if (op.find("signs")) {
    const i64 period = op.num("period");
    if (period < 1 || K.slots % period) fail("the period doesn't divide the places");
    string bits;
    for (i64 first = 0; first < period; first += 512) bits += secret_block(secret_keys.at(op["key"].text), op.num("signs"), 0, first / 512);
    for (i64 x = 0; x < K.slots; x++) {
      K.signs[x] = bits[x % period / 8] >> x % period % 8 & 1;
      for (auto& d : K.dealings) d.flip[x] = d.flip[x] != K.signs[x];
    }
  }
  buffer(op["out"]).object = K;
}

// The check sums of one row, all 32 lanes at once. The row has a word for each place.
using Lanes = std::array<int, 32>;
static vector<Lanes> check_sums(const Matrix& K, const vector<u32>& row) {
  vector<Lanes> Y;
  for (auto& d : K.dealings) {
    vector<Lanes> Z(d.f.size()), mixed(d.checks());
    for (i64 f = 0; f < Z.size(); f++) Z[f].fill(d.offset(f));
    for (i64 slot = 0; slot < K.slots; slot++) {
      Lanes bits;
      u32 word = row[d.place[slot]] ^ -u32(d.flip[d.place[slot]]);
      for (int lane = 0; lane < 32; lane++) bits[lane] = word >> lane & 1;
      d.halves(slot, [&](i64 f) {
        for (int lane = 0; lane < 32; lane++) Z[f][lane] += bits[lane];
      });
    }
    for (Lanes& y : mixed) y.fill(1 << (K.width - 1));
    for (i64 i = 0; i < d.f.size(); i++) {
      Lanes z = Z[d.f[i]];
      for (int l = 0; l < 16; l++) {
        Lanes& y = mixed[i / d.block * 16 + l];
        for (int lane = 0, a = d.a[16 * i + l]; lane < 32; lane++) y[lane] += a * z[lane];
      }
    }
    Y.insert(Y.end(), mixed.begin(), mixed.end());
  }
  return Y;
}

// Row r of a card's tables, with a word for each slot.
static vector<u32> row_of(const Json& op, int card, i64 r, i64 slots) {
  vector<u32> row(slots);
  for (auto& table : op["tables"]) {
    i64 places = table.num("places"), R = table.num("R");
    u32* planes = View(table["planes"]).planes(card, places * R);
    vector<i64> x = numbers_of(op, table);
    if (places && x.back() >= slots) fail("more places than slots");
    for (i64 place = 0; place < places; place++) row[x[place]] = r < R ? planes[place * R + r] : 0;
  }
  return row;
}

static void gram_matrix(const Json& table, int card) {
  i64 places = table.num("places"), R = table.num("R");
  u32* planes = View(table["planes"]).planes(card, places * R);
  F* G = View(table["G"]).field(card, R * R);
  parallel(R, places * R / 8, [&](i64 r) {
    vector<i64> count(R);
    for (i64 place = 0; place < places; place++)
      for (int r1 = 0; r1 < R; r1++) count[r1] += std::popcount(planes[place * R + r] & planes[place * R + r1]);
    std::ranges::copy(count, G + r * R);
  });
}

INSTRUCTION(sums) {
  for (auto& table : op["tables"])
    for (int card = 0; card < cards && table.find("G"); card++) gram_matrix(table, card);
  vector<const Matrix*> stack;  // one for each side
  for (auto key : {"matrix", "upper"})
    if (op.find(key)) stack.push_back(&matrix_of(op, key));
  const Matrix& K = *stack.at(0);
  i64 rows = op.num("rows"), W = K.width, sides = stack.size();
  vector<i64> kept[4];  // by side, hashed and then held
  for (i64 o = 0; auto& d : K.dealings)
    for (i64 i = 0; i < d.checks(); i++) kept[i * sides / d.checks() + 2 * (i % 16 >= op.num("hashed", 16))].push_back(o++);
  vector<View> in;
  for (auto& table : op["tables"]) in.push_back(table["planes"]);
  int lower = cards_for(op["out"], in) / sides;
  if (op.find("held")) cards_for(op["held"], in);  // makes the buffer before the threads start
  if (lower == 0) fail("two sides need two cards");
  for (int card = 0; card < lower; card++)
    parallel(rows, 100 * K.slots, [&](i64 r) {
      vector<vector<Lanes>> Y;
      for (i64 i = 0; i < stack.size(); i++) Y.push_back(check_sums(*stack[i], row_of(op, card + i * lower, r, K.slots)));
      for (i64 side = 0; side < 4; side++) {
        if (kept[side].empty()) continue;
        u32* out = View(op[side < 2 ? "out" : "held"]).planes(card + side % 2 * lower, kept[side].size() * rows * W);
        for (i64 i = 0; i64 o : kept[side]) {
          u32* words = out + (i++ * rows + r) * W;
          std::fill_n(words, W, 0);
          for (int lane = 0; lane < 32; lane++) {
            i64 y = 1ll << (W - 1);
            for (auto& part : Y) y += part[o][lane] - (1ll << (W - 1));
            if (y >> W) fail("a check sum doesn't fit", 3);
            for (int b = 0; b < W; b++) words[b] |= u32(y >> b & 1) << lane;
          }
        }
      }
    });
}

INSTRUCTION(transpose) {
  const Matrix& K = matrix_of(op);
  View part = op["zeta"];
  vector<F> product(K.slots);
  F constant;
  for (auto& d : K.dealings) {
    F* zeta = part.shared(d.checks());
    part.o += d.checks();
    for (i64 o = 0; o < d.checks(); o++) constant += zeta[o] * (1 << (K.width - 1));
    vector<F> t(d.f.size());
    for (i64 i = 0; i < t.size(); i++)
      for (int l = 0; l < 16; l++) t[d.f[i]] += d.a[16 * i + l] * zeta[i / d.block * 16 + l];
    for (i64 f = 0; f < t.size(); f++) constant += t[f] * d.offset(f);
    for (i64 slot = 0; slot < K.slots; slot++) {
      i64 x = d.place[slot];
      F held;
      d.halves(slot, [&](i64 f) { held += t[f]; });
      product[x] += d.flip[x] ? 0 - held : held;
      constant += if_set(d.flip[x], held);
    }
  }
  if (op.nums("places").at(0) > K.slots) fail("more places than slots");
  product.resize(op.nums("places")[0]);
  put_blocks(op["out"], product, op.num("block"));
  View(op["constant"]).put({constant});
}

// Sets one plane for each digit of a cell's number in its part, and one for the part.
static void spell(int8_t* at, i64 pitch, i64 number, i64 part, const Json& bits, int parts) {
  for (auto& n : bits) {
    if (parts > 1 && &n == &bits.items.back()) number = part;
    at[number % (1 << n.as<int>()) * pitch] = 1;
    number >>= n.as<int>(), at += pitch << n.as<int>();
  }
}

INSTRUCTION(planes) {
  const Matrix& K = matrix_of(op);
  const i64 n = K.slots / cards, block = op.num("block"), run = block / cards;
  for (auto& name : op["out"]) std::ranges::fill(buffer(name).data, 0);
  for (i64 j = 0, row = 1; j < 3; j++) {
    const Dealing& d = K.dealings[j];
    const Json& bits = op["bits"].items[j];
    const i64 sums = 16 * (n >> d.k);
    for (i64 slot = 0; slot < K.slots; slot++) {
      const i64 x = d.place[slot];
      int8_t *at = buffer(op["out"].items[0]).on<int8_t>(x % block / run) + x / block * run + x % run, sign = d.flip[x] != K.signs[x] ? -1 : 1;
      if (j)
        d.halves(slot, [&](i64 f) { at[(row + f % (d.k + 1)) * n] = sign; }),
            spell(at + (row + d.k + 1) * n, n, (slot >> d.k) / cards, (slot >> d.k) % cards, bits.items[0], cards);
      else at[0] = K.signs[x] ? -1 : 1, at[n] = sign;
    }
    row += j ? d.k + 1 : 1;
    for (auto& digit : bits.items[0]) row += j ? 1 << digit.as<int>() : 0;
    for (i64 i = 0; i < d.f.size(); i++) {
      const i64 cube = d.f[i] / (d.k + 1);
      if (cube >= K.slots >> d.k) continue;
      int8_t* at = buffer(op["out"].items[1 + j]).on<int8_t>(cube % cards) + cube / cards * 16 + d.f[i] % (d.k + 1);
      for (int l = 0; l < 16; l++) at[l * sums] = d.a[16 * i + l];
      spell(at + 16 * sums, sums, i / d.block % (d.checks() / 32), i / d.block / (d.checks() / 32), bits.items[1], 2);
    }
  }
}

INSTRUCTION(forward) {
  const Matrix& K = matrix_of(op);
  const i64 count = op.num("count"), grain = op.num("grain");
  const F *high = View(op["high"]).shared(K.slots / grain * count), *low = View(op["low"]).shared(grain * count);
  for (auto& name : op["out"]) std::ranges::fill(buffer(name).data, 0);
  Buffer& mixed = buffer(op["out"].items[3]);
  for (auto& d : K.dealings)
    if (d.checks() % 32 || d.checks() / 2 > mixed.n / 6 / count) fail("the blocks don't fit two halves");
  parallel(3 * count, 20 * K.slots, [&](i64 task) {
    const i64 j = task % 3, t = task / 3;
    const Dealing& d = K.dealings[j];
    auto Z = [&](i64 f) -> F& { return buffer(op["out"].items[j]).on<F>(f / (d.k + 1) % cards)[(f / (d.k + 1) / cards * 16 + f % (d.k + 1)) * count + t]; };
    for (i64 slot = 0; slot < K.slots; slot++) {
      const i64 x = d.place[slot];
      const F a = high[x / grain * count + t] * low[x % grain * count + t];
      d.halves(slot, [&](i64 f) { Z(f) += d.flip[x] ? 0 - a : a; });
    }
    for (i64 i = 0, half = d.checks() / 2; i < 16 * d.f.size(); i++) {
      const i64 f = d.f[i / 16], sum = i / 16 / d.block * 16 + i % 16;
      if (d.offset(f)) mixed.on<F>(f / (d.k + 1) % cards)[(6 * t + 3 * (sum / half) + j) * (mixed.n / 6 / count) + sum % half] += d.a[i] * Z(f);
    }
  });
}

INSTRUCTION(tapes) {
  const F* in = View(op["in"]).shared(op["files"].items.size());
  View(op["out"]).put(vector<F>(in, in + op["files"].items.size()));
}
