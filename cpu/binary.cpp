// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Binary roots and their equation: MACHINE.md, section 11. Under --check, phi is kept as the verifier keeps it.
#include <ranges>
#include <immintrin.h>

#include <numeric>

#include "machine.h"

namespace {

u64 times(u64 a, u64 b) {
  const __m128i low = _mm_cvtsi64_si128(27), product = _mm_clmulepi64_si128(_mm_cvtsi64_si128(a), _mm_cvtsi64_si128(b), 0);
  const __m128i carry = _mm_clmulepi64_si128(product, low, 1);
  return _mm_cvtsi128_si64(product ^ carry ^ _mm_clmulepi64_si128(carry, low, 1));
}

struct E {
  u64 word[2];

  E(u64 a = 0, u64 b = 0) : word{a, b} {}
  E operator+(E b) const { return {word[0] ^ b.word[0], word[1] ^ b.word[1]}; }
  void operator+=(E b) { *this = *this + b; }
  E times_y() const { return {times(word[1], 1ull << 61), word[0] ^ word[1]}; }
  E operator*(u64 b) const { return {times(word[0], b), times(word[1], b)}; }
  E operator*(E b) const { return *this * b.word[0] + (*this * b.word[1]).times_y(); }
};

E inverse(E x) {
  E out = 1;
  for (int i = 1; i < 128; i++) x = x * x, out = out * x;
  return out;
}

u64 point(u64 i) {
  static const vector<u64> basis = [] {
    std::pair<u64, u64> known[65] = {};  // v^2 + v and v, by the length of the first
    auto reduce = [&](u64 image, u64 v) {
      for (int n; known[n = std::bit_width(image)].first;) image ^= known[n].first, v ^= known[n].second;
      return std::pair{image, v};
    };
    for (u64 v = 2; v; v *= 2) {
      const auto pair = reduce(times(v, v) ^ v, v);
      known[std::bit_width(pair.first)] = pair;
    }
    vector<u64> all = {1};
    while (all.size() < 32) all.push_back(reduce(all.back(), 0).second);
    return all;
  }();
  u64 sum = 0;
  for (; i; i &= i - 1) sum ^= basis[std::countr_zero(i)];
  return sum;
}

// Calls f(j, scale X_j(v)) for j < n, on all cores.
void for_basis(E v, E scale, i64 n, auto f) {
  vector<E> low = {scale}, high = {1};
  for (; 64 * high.size() < n || low.size() < 64; v = v * v + v) {
    auto& list = low.size() < 64 ? low : high;
    for (i64 j = 0, size = list.size(); j < size; j++) list.push_back(list[j] * v);
  }
  parallel(n, 4, [&](i64 j) { f(j, low[j % 64] * high[j / 64]); });
}

E coin(u64 i = 0) {
  E x = item<E>(transcript.strings(i), 0);
  return x.word[1] |= 1ull << 63, x;
}

E send(E x) { return transcript.send(bytes_of(&x)), x; }

E get(const View& v, i64 i = 0, int card = 0) {
  const u64* at = v.run<u64>("ext", card, i + 1) + i;
  return {at[0], at[v.b->n]};
}

void put(const View& v, E x, i64 i = 0, int card = 0) {
  for (int h = 0; h < 2; h++) v.run<u64>("ext", card, i + 1)[h * v.b->n + i] = x.word[h];
}

bool checking() { return options.count("--check"); }

vector<E> polynomials(const View& v, int card) {
  const Bits bits = v.bits(card, v.b->n);
  vector<E> out(v.b->n);
  parallel(out.size(), 30, [&](i64 j) {
    for (int k = 0; k < 128; k++) out[j].word[k / 64] |= u64(bits(k, j)) << k % 64;
  });
  return out;
}

// B[a] for a < A.
vector<E> on_a(const Json& op, i64 A) {
  const vector<E> b = polynomials(op["b"], 0), b2 = polynomials(op["b2"], 0);
  vector<E> out(A);
  for (i64 a = 0, run = op.num("run"); a < A; a++) out[a] = b.at(a % run) * b2.at(a / run);
  return out;
}

E on_card(const Json& op, int card) { return polynomials(op["c1"], 0).at(card); }

// Where a card's word lies among those of all cards, which are in the order coefficient, row.
i64 woven(int card, i64 word) { return (word / 64 * cards + card) * 64 + word % 64; }

// Where a word of the stream of tails and tables lies, which flows round the islands.
auto past_islands(const Json& op) {
  std::map<i64, i64> rooms;
  for (auto& island : op["islands"])
    for (i64 at : island.nums("at")) rooms[64 * at] = 64 * island.num("room");
  return [rooms](i64 word) {
    for (auto [first, size] : rooms) word += word >= first ? size : 0;
    return word;
  };
}

// Some words of a table's long places, in slices.
struct Cut {
  i64 A, first, end, bits;
  vector<i64> at;

  i64 slices() const { return (end - first + (1 << bits) - 1) >> bits; }
  // Where word first + w of the long place number "line" lies in the stream.
  i64 word(i64 line, i64 w) const {
    const i64 most = at.size() - 1, a = line % A, i = std::min<i64>(most, std::bit_width<u64>(a ^ A) - 1);
    return at[i] + ((((line / A * slices() + (w >> bits)) * (i == most ? A >> i : 1) << i) + (i == most ? a : a % (1 << i))) << bits) + w % (1 << bits);
  }
};

vector<u64> message(const Json& op) {
  vector<u64> words(64 * cards * op.num("len"));
  const auto place = past_islands(op);
  for (int card = 0; card < cards; card++) {
    string bytes;
    for (i64 i = 0; i < 8 * op.num("tails"); i++) bytes += secret_block(secret_keys["proof"], op.num("label"), card, i);
    for (i64 i = 0; i < bytes.size() / 8; i++) words[woven(card, i)] = item<u64>(bytes, i);
    for (auto& sizes : op["cuts"]) {
      vector<i64> x;
      for (auto& size : sizes) x.push_back(size.as<i64>());
      Buffer& b = buffer(op["pieces"].items.at(x[0]));
      const Cut cut{x[2], x[3], x[4], x[5], {x.begin() + 6, x.end()}};
      for (i64 line = 0, S = x[1]; line < b.size() / 8 / S; line++)
        for (i64 w = 0; w < cut.slices() << cut.bits && line * S + cut.first + w < b.size() / 8; w++) words.at(woven(card, place(cut.word(line, w)))) = b.on<u64>(card)[line * S + cut.first + w];
    }
    auto piece = op["pieces"].items.end() - op["islands"].items.size();
    for (auto& island : op["islands"])
      for (Buffer &b = buffer(*piece++); i64 i : std::views::iota(0l, 2 * b.n))
        words.at(woven(card, 64 * island.nums("at")[i / b.n] + i % b.n)) = b.on<u64>(card)[i];
  }
  return words;
}

// Calls f(i, the rows' values at point i) for i < n, on all cores.
void encode(const vector<u64>& words, i64 n, auto f) {
  const i64 size = std::bit_ceil(words.size() / 64);
  for (i64 first = 0; first < n; first += size) {
    vector<u64> x = words;
    x.resize(64 * size);
    for (i64 half = size / 2; half; half /= 2)
      parallel(size / 2, 40, [&](i64 pair) {
        const i64 j = pair / half * 2 * half + pair % half;
        const u64 w = point((first + j) / half);
        for (i64 i = 64 * j; i < 64 * j + 64; i++) x[i] ^= times(w, x[i + 64 * half]), x[i + 64 * half] ^= x[i];
      });
    parallel(std::min(size, n - first), 200, [&](i64 i) { f(first + i, bytes_of(&x[64 * i], 64)); });
  }
}

struct Tree {
  vector<u64> words;
  Levels levels;  // from the nodes over four leaves
  vector<E> z, answers, m;
};

Tree& tree_of(const Json& op) { return std::any_cast<Tree&>(buffer(op["tree"]).object); }

// t positions in different cells.
vector<i64> in_cells(i64 n, i64 t, i64 cell, u64 first) {
  if (cell < 1 || cell & (cell - 1) || n % cell || t * cell > n) fail("no such cells");
  vector<i64> cells(n / cell), positions;
  std::iota(cells.begin(), cells.end(), 0);
  for (i64 q = 0; q < t; q++) {
    const i64 v = modulo(transcript.strings(first + q), n - q * cell);
    std::swap(cells[q], cells[q + v / cell]);
    positions.push_back(cells[q] * cell + v % cell);
  }
  return positions;
}

}  // namespace

#ifdef CHAIN
#include "chain/folded.h"
#endif

namespace {

void add_weights(E* W, const Json& root, const Json& term, int card) {
  const auto place = past_islands(root);
  if (term.find("w")) {
    const View w = term["w"];
    for (i64 j = 0, n = w.b->n; j < 2 * n; j++) W[woven(card, 64 * term.nums("at")[j / n] + j % n)] += get(w, j % n, card) * E(j < n, j >= n);
    return;
  }
  const auto shape = term.nums("shape"), ends = term.nums("words");
  const i64 S = shape.at(1) * term.num("R") / 2;
  Cut cut{shape[0], ends.empty() ? 0 : ends[0], ends.empty() ? S : ends[1], term.num("bits", 6), term.nums("at")};
  for (i64& x : cut.at) x *= ends.empty() ? 64 : 1;
  auto add = [&](i64 word, E w) {
    word += 64 * term.num("start", 0);
    if (word % S < cut.first || word % S >= cut.end) return;
    word = place(cut.word(word / S, word % S - cut.first));
    if (word >= 64 * root.num("len")) fail("a term reaches past its message");
    W[woven(card, word)] += w;
  };
#ifdef CHAIN
  if (term.find("folds")) return add_folds(term, card, add);
  if (term.find("eta")) return add_switched(term, card, add);
#endif
  const i64 words = term.num("R") / 2, A = term.num("A"), J2 = term.num("J2"), from = term.num("from"), count = term.num("count");
  const vector<E> b = on_a(term, A), c = polynomials(term["c"], 0), d = polynomials(term["d"], card);
  const u32* places = term.find("places") ? View(term["places"]).run<u32>("list", card, count) : nullptr;
  const E scale = get(term["scale"]) * on_card(term, card);
  for (i64 q = 0, c0 = term.num("c0"); q < count; q++) {
    const E on_place = scale * b.at((from + q) / J2 % A) * c.at(c0 + (from + q) / J2 / A * J2 + (from + q) % J2);
    for (i64 j = 0; j < words; j++) add((places ? places[q] : q) * words + j, on_place * d.at(j));
  }
}

// A polynomial in x and y over the integers; x^i y^h is entry 384 h + i.
using Polynomial = std::array<i64, 6 * 384>;

void add_product(Polynomial& out, const Polynomial& in, E factor, int shift = 0) {
  for (int k = 0; k < 128; k++)
    if (factor.word[k / 64] >> k % 64 & 1)
      for (int by = k / 64 * 384 + k % 64 + shift, i = by; i < out.size(); i++) out[i] += in[i - by];
}

}  // namespace

INSTRUCTION(bitcommit) {
  const vector<u64> words = message(op);
  const i64 n = op.num("n"), k = words.size() / 64;
  if (n % 256 || n <= k) fail("no such code");
  vector<string> leaves(n), nodes(n / 4);
  encode(words, n, [&](i64 i, const string& column) { leaves[i] = H(column); });
  parallel(n / 4, 50, [&](i64 i) { nodes[i] = H(leaves[4 * i] + leaves[4 * i + 1] + leaves[4 * i + 2] + leaves[4 * i + 3]); });
  Tree tree = {.words = words, .levels = levels_over(nodes), .answers = vector<E>(64 * op.num("points"))};
  transcript.proof += tree.levels.back()[0];
  transcript.root(tree.levels.back()[0]);
  transcript.work(0);

  vector<E> X(k);
  for (int s = 0; s < op.num("points"); s++) {
    for_basis(tree.z.emplace_back(coin(s)), 1, k, [&](i64 j, E x) { X[j] = x; });
    for (i64 i = 0; i < 64 * k; i++) tree.answers[64 * s + i % 64] += X[i / 64] * words[i];
  }
  for (E answer : tree.answers) send(answer);
  buffer(op["tree"]).object = std::move(tree);
}

INSTRUCTION(parities) {
  const i64 places = op.num("places"), R = op.num("R"), rows = op["rows"].items.size();
  for (int card = 0; card < cards; card++) {
    const u32* in = View(op["planes"]).planes(card, places * R);
    u32* out = View(op["out"]).planes(card, places * rows);
    std::fill_n(out, places * rows, 0);
    for (i64 i = 0; i < rows; i++)
      for (auto& row : op["rows"].items[i])
        for (i64 s = 0, r = row.as<int>(); s < places; s++) out[s * rows + i] ^= in[s * R + r];
  }
}

INSTRUCTION(bitproduct) {
  const vector<E> b = polynomials(op["b"], 0), b2 = polynomials(op["b2"], 0), d = polynomials(op["d"], 0);
  for (int card = 0; card < cards; card++) {
    Polynomial total = {};
    for (auto& table : op["tables"]) {
      const i64 A = table.num("A"), J2 = table.num("J2"), R = table.num("R"), chunks = table.num("J1") * J2, c0 = table.num("c0");
      const u32* planes = View(table["planes"]).planes(card, chunks * A * R);
      const vector<E> c = polynomials(table["c"], 0);
      Buffer& L = buffer(table["L"]);
      const bool whole = A > op.num("run");
      const int xs = 96 + 64 * whole, k = (2 + whole) * xs;
      L.expect("int"), L.check(0, chunks * R * k);
      vector<Polynomial> rows(R);
      parallel(R, chunks * (5000 + 50 * A), [&](i64 r) {
        for (i64 chunk = 0; chunk < chunks; chunk++) {
          Polynomial sum = {}, of_run;
          for (i64 first = 0, run = op.num("run"); first < A; first += run) {
            of_run = {};
            for (i64 a = first; a < std::min(A, first + run); a++) {
              u32 word = planes[((chunk / J2 * A + a) * J2 + chunk % J2) * R + r], reversed = 0;
              for (int lane = 0; lane < 32; lane++) reversed |= (word >> lane & 1) << (31 - lane);
              for (int i = 0; i < 192; i++) of_run[i / 96 * 384 + i % 96] += std::popcount(reversed & u32((u128)b.at(a - first).word[i / 96] << 31 >> i % 96));
            }
            add_product(sum, of_run, b2.at(first / run));
          }
          for (int i = 0; i < k; i++)
            if (!L.set_integer(card, (chunk * R + r) * k + i, (whole ? sum : of_run)[i / xs * 384 + i % xs])) fail(L.name + " has too few digits");
          add_product(rows[r], sum, c.at(c0 + chunk));
        }
      });
      if (table.find("forms")) {
        vector<Polynomial> committed;
        for (i64 slot = 0; slot < table.num("slots"); slot++)
          for (auto& form : table["forms"]) {
            Polynomial& sum = committed.emplace_back();
            for (i64 r = slot * form.items.size(); auto& factor : form)
              for (int i = 0; auto coefficient : rows.at(r++)) sum[i++] += factor.as<i64>() * coefficient;
          }
        rows = committed;
      }
      for (size_t r = 0; r < rows.size(); r++) add_product(total, rows[r], d.at(r / 2), 32 * (r % 2));
    }
    Polynomial N = {};
    add_product(N, total, on_card(op, card));
    vector<F> out;
    for (i64 x : N) out.push_back(x);
    View(op["out"]).put(card, out);
  }
}

void binary_coins(const View& out, u64 first) {
  for (i64 i = 0; i < out.b->n; i++) put(out, coin(first + i), i);
}

// A sum-check on the sum of M W, three variables a round. It binds both, sets m to eq(its coins) and returns 1 / their product.
static E block_rounds(const Json& op, int blocks, vector<E>& M, vector<E>& W, vector<E>& m) {
  // A block's polynomial has the coefficient e0 + 3 e1 + 9 e2 for X^e0 Y^e1 Z^e2. That of X Y Z, number 13, is never sent.
  const View masks = op["masks"];
  auto full = [](int e) { return e % 3 && e / 3 % 3 && e / 9; };
  auto toss = [&] { transcript.work(op.num("work")); };
  E mu, pi = 1;
  vector<std::array<E, 27>> monomials(blocks);
  auto over_cube = [&](int a) {
    E sum;
    for (int e = 0; e < 27 && a < blocks; e++) sum += full(e) ? get(masks, 27 * a + e) : 0;
    return sum;
  };
  mu = send(over_cube(0)), toss();
  const E eps = coin();
  E T = checking() ? mu + eps * get(op["phi"]) : 0;
  for (i64 a = 0, n = M.size() / 8; a < blocks; a++, n /= 8) {
    E h[27];
    in_pieces(n, 1024, [&](i64 from, i64 to) {
      E own[27];
      for (i64 j = from; j < to; j++) {
        E x[8], w[8];
        for (int i = 0; i < 8; i++) x[i] = M[8 * j + i], w[i] = W[8 * j + i];
        for (int s = 1; s < 8; s *= 2)
          for (int i = 0; i < 8; i++)
            if (i & s) x[i] += x[i - s], w[i] += w[i - s];
        auto place = [](int i) { return i % 2 + i / 2 % 2 * 3 + i / 4 * 9; };
        for (int i = 0; i < 64; i++) own[place(i / 8) + place(i % 8)] += x[i / 8] * w[i % 8];
      }
#pragma omp critical
      for (int e = 0; e < 27; e++) h[e] += own[e];
    });
    for (int e = 0; e < 27; e++)
      if (e != 13) h[e] = send(eps * h[e] + get(masks, 27 * a + e) + (e ? 0 : over_cube(a + 1)));
    toss();
    const E r[] = {coin(0), coin(1), coin(2)};
    h[13] = T;
    for (int e = 0; e < 27; e++) h[13] += e != 13 && full(e) ? h[e] : 0;
    T = 0;
    for (int e = 0; e < 27; e++) {
      E& x = monomials[a][e] = 1;
      for (int i = 0, rest = e; i < 3; i++, rest /= 3) x = x * (rest % 3 ? r[i] : 1) * (rest % 3 > 1 ? r[i] : 1);
      T += h[e] * x;
    }
    pi = pi * monomials[a][13];
    for (i64 i = 0, left = 4 * n; i < 3; i++, left /= 2) {
      for (auto* v : {&M, &W})
        for (i64 j = 0; j < left; j++) (*v)[j] = (*v)[2 * j] + ((*v)[2 * j] + (*v)[2 * j + 1]) * r[i];
      for (int j = 0, size = m.size(); j < size; j++) m.push_back(m[j] * r[i]), m[j] += m.back();
    }
  }

  const E scale = inverse(eps * pi);
  if (checking()) put(op["phi"], T * scale);
  for (auto [a, later] = std::pair{blocks, scale}; a--; later = later * monomials[a][13])
    for (int e = 0; e < 27; e++) put(op["maskw"], monomials[a][e] * later, 27 * a + e);
  return eps * scale;
}

INSTRUCTION(bitfold) {
  vector<E> M, W, m = {1};
  for (auto& root : op["roots"]) {
    const vector<u64>& words = tree_of(root).words;
    M.insert(M.end(), words.begin(), words.end());
    W.resize(M.size());
    for (auto& term : root["terms"])
      for (int card = 0; card < cards; card++) add_weights(&W[M.size() - words.size()], root, term, card);
  }

  const E over_pi = block_rounds(op, 2, M, W, m);
  for (i64 j = 0; auto& root : op["roots"]) {
    const View out = root["out"], weights = root["weights"];
    tree_of(root).m = m;
    for (i64 i = 0, len = root.num("len"); i < len; i++)
      for (int card = 0; card < cards; card++, j++) put(out, M[j], i, card), put(weights, W[j] * over_pi, i, card);
  }
}

INSTRUCTION(bitend) {
  const i64 len = op.num("len"), step = std::bit_ceil<u64>(len), blocks = op.num("blocks");
  const View out = op["out"], weights = op["weights"];
  vector<E> M(1l << 3 * blocks), W = M, m = {1};
  if (step * cards > M.size()) fail("the last sum-check is too short");
  for (i64 i = 0; i < len * cards; i++) M[i / len * step + i % len] = get(out, i % len, i / len), W[i / len * step + i % len] = get(weights, i % len, i / len);
  const E over_pi = block_rounds(op, blocks, M, W, m);
  for (i64 i = 0; i < len * cards; i++) put(weights, W[0] * over_pi * m[i / len * step + i % len], i % len, i / len);
}

INSTRUCTION(bitweigh) {}

INSTRUCTION(bitopen) {
  const Tree& tree = tree_of(op);
  const i64 n = op.num("n"), t = op.num("t"), cell = op.num("cell"), first = op.num("first");
  if (cell < 4) fail("no such cells");
  if (cards * op.num("tails") < t + 2 * tree.z.size() + 1) fail("the tails are too short");
  const vector<i64> positions = in_cells(n, t, cell, first);
  vector<i64> nodes;
  std::map<i64, std::array<string, 4>> columns;  // by node
  for (i64 i : positions) columns[nodes.emplace_back(i / 4)];
  encode(tree.words, n, [&](i64 i, const string& column) {
    if (columns.count(i / 4)) columns.at(i / 4)[i % 4] = column;
  });
  for (i64 i : positions) transcript.proof += columns[i / 4][i % 4];
  for (i64 i : positions)
    for (int other = 0; other < 4; other++)
      if (other != i % 4) transcript.proof += H(columns[i / 4][other]);
  for (auto [level, i] : siblings(nodes, n / 4)) transcript.proof += tree.levels[level][i];

  transcript.work(op.num("work"));
  vector<E> gain(cards * op.num("len"));
  E shown;
  for (i64 q = 0; q < t + tree.z.size(); q++) {
    const E eta = coin(q);
    for_basis(q < t ? point(positions[q]) : tree.z[q - t], eta, gain.size(), [&](i64 j, E x) { gain[j] += x; });
    for (int r = 0; r < 64; r++) shown += eta * tree.m.at(r) * (q < t ? item<u64>(columns[nodes[q]][positions[q] % 4], r) : tree.answers[64 * (q - t) + r]);
  }
  const View weights = op["weights"];
  for (i64 j = 0; j < gain.size(); j++) put(weights, get(weights, j / cards, j % cards) + gain[j], j / cards, j % cards);
  if (checking()) put(op["phi"], get(op["phi"]) + shown);
}

INSTRUCTION(lift) {
  const View in = op["in"], out = op["out"];
  const i64 n = op.num("n");
  const F* w = View(op["w"]).field(0, 128);
  for (int card = 0; card < cards_for(out, {in}); card++)
    for (i64 i = 0; i < n; i++) {
      F sum;
      for (int j = 0; j < 128; j++) sum += get(in, i, card).word[j / 64] >> j % 64 & 1 ? w[j] : F();
      out.field(card, n)[i] = sum;
    }
}

INSTRUCTION(unpack) {
  const View out = op["out"], in = op["in"];
  const i64 n = op.num("n");
  for (int card = 0; card < cards_for(out, {in}); card++) {
    F* bits = out.field(card, 128 * n);
    for (i64 i = 0; i < n; i++) {
      const E x = get(in, i, card);
      for (int j = 0; j < 128; j++) bits[128 * i + j] = x.word[j / 64] >> j % 64 & 1;
    }
  }
}
