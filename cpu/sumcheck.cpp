// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Sum-checks: MACHINE.md, section 6. Operands are full tables, and polynomials are multiplied out coefficient by coefficient.
#include <immintrin.h>

#include "machine.h"

template <class F>
struct Operand {
  u64 has;          // bit a is set if it has round a's variable. Variables past the last round stay summed.
  vector<F> table;  // over the variables that are not yet bound, the earliest in the lowest bit
  int pow = 1;
  bool secret = false, masked = false;
  F xi = 0;
};

using Poly = vector<F>;

static Poly times(const Poly& f, const Poly& g) {
  Poly h(f.size() + g.size() - 1);
  for (int i = 0; i < f.size(); i++)
    for (int j = 0; j < g.size(); j++) h[i + j] += f[i] * g[j];
  return h;
}

// A lane's weight in a summand with slopes, as a polynomial in variable a.
static Poly lane_weight(int lane, vector<F> x, int a) {
  static const int NODES[2][8][3] = {{{1, 1, 3}, {3, 2, 6}, {4, 1, 3}, {3, 1, 3}, {1, 0, 2}, {2, 1, 2}, {0, 1, 12}, {-1, 1, 3}},
                                     {{0, 1, 1}, {1, 0, 1}, {1, 1, 1}, {-1, 1, 2}}};
  Poly B = {1};
  for (int first : {0, 3}) {
    int bits = first ? 2 : 3, n = 1 << bits, j = (lane >> first) % n;
    auto* node = NODES[first / 3];
    auto d = [&](int i, int l) { return node[i][0] * node[l][1] - node[l][0] * node[i][1]; };
    for (int l = 0; l < n; l++) {
      F ends[2];
      for (int i = 0; i < n; i++) {
        F corner = l == j ? node[i][2] : d(i, l);
        for (int m = 0; l == j && m < n; m++) corner *= m == i ? 1 : d(i, m);
        if (l == j) corner = inverse(corner) * node[j][2];
        for (int end : {0, 1}) {
          F term = (x[a] = end, corner);
          for (int b = 0; b < bits; b++) term *= i >> b & 1 ? x[first + b] : 1 - x[first + b];
          ends[end] += term;
        }
      }
      B = times(B, {ends[0], ends[1] - ends[0]});
    }
  }
  return B;
}

template <class F>
struct Summand {
  vector<Operand<F>> operands;
  F missing = 1;  // the product of the bound variables that no operand has
  vector<int> sloped;  // These two operands keep their lanes for five rounds,
  vector<F> coins;     // which have given these coins.

  u64 has() const {
    u64 all = 0;
    for (auto& x : operands) all |= x.has;
    return all;
  }

  // Adds eps x this summand's polynomial of round a to h.
  void add_round(int a, bool last, F eps, vector<F>& h) const {
    if constexpr (!in_g<F>)
      if (sloped.size() && a < 5) return add_steep_round(a, eps, h);
    u64 later = has() >> a >> 1;
    int shift = !(has() >> a & 1);
    in_pieces(1ll << std::popcount(later), 2048, [&](i64 from, i64 to) {
      vector<F> total(h.size()), product(h.size());
      for (i64 point = from; point < to; point++) {
        int degree = 0;
        std::ranges::fill(product, 0);
        product[0] = 1;
        for (auto& x : operands) {
          int varies = x.has >> a & 1, rise = last && x.masked ? 2 : varies;
          const F* pair = &x.table[_pext_u64(_pdep_u64(point, later), x.has >> a >> 1) << varies];
          F factor[3] = {pair[0], pair[varies] - pair[0], x.xi};
          if (rise == 2) factor[1] = factor[1] - x.xi;
          for (int i = 0; i < x.pow; i++, degree += rise)
            for (int e = degree; e >= 0; e--) {
              for (int j = 1; j <= rise; j++) product[e + j] += product[e] * factor[j];
              product[e] *= factor[0];
            }
        }
        for (int e = 0; e <= degree; e++)
          if (e + shift < h.size()) total[e + shift] += product[e];
          else if (product[e].v) fail("a round has a higher degree than its line");  // A blank summand has zeros there.
      }
#pragma omp critical
      for (int e = 0; e < h.size(); e++) h[e] += eps * missing * total[e];
    });
  }

  void add_steep_round(int a, F eps, vector<F>& h) const {
    parallel(16 >> a, 1 << 20, [&](i64 corner) {
      vector<F> at = coins;
      for (int b = a; b < 5; b++) at.push_back(2 * corner >> (b - a) & 1);
      Poly B[32], total(h.size());
      for (int lane = 0; lane < 32; lane++) B[lane] = lane_weight(lane, at, a);
      for (u64 slot = 0; 32 * slot < operands[sloped[0]].table.size(); slot++) {
        Poly product = {eps};
        for (int u = 0; auto& x : operands) {
          Poly f(9);
          if (std::ranges::count(sloped, u++)) {
            for (int i = 0; i < 32 * 9; i++) f[i % 9] += B[i / 9][i % 9] * x.table[32 * slot + i / 9];
          } else {
            const F* pair = &x.table[_pext_u64(_pdep_u64(32 * slot, has()) >> a | 2 * corner, x.has >> a)];
            f = x.has >> a & 1 ? Poly{pair[0], pair[1] - pair[0]} : Poly{pair[0]};
          }
          for (int i = 0; i < x.pow; i++) product = times(product, f);
        }
        for (int e = 0; e < product.size(); e++) total.at(e) += product[e];
      }
#pragma omp critical
      for (int e = 0; e < h.size(); e++) h[e] += total[e];
    });
  }

  void bind(int a, F r) {
    if (!(has() >> a & 1)) missing *= r;
    coins.push_back(r);
    for (int u = 0; auto& x : operands)
      if (a < 5 && std::ranges::count(sloped, u++)) {
        if (a < 4) continue;
        vector<F> slots(x.table.size() / 32);
        for (int lane = 0; lane < 32; lane++) {
          F weight;
          if constexpr (!in_g<F>)
            for (int e = 0; F c : lane_weight(lane, coins, a)) weight += c * power(r, e++);
          parallel(slots.size(), 1, [&](i64 i) { slots[i] += weight * x.table[32 * i + lane]; });
        }
        x.table = std::move(slots);
      } else if (x.has >> a & 1) {
        vector<F> half(x.table.size() / 2);
        parallel(half.size(), 1, [&](i64 i) { half[i] = x.table[2 * i] + r * (x.table[2 * i + 1] - x.table[2 * i]); });
        x.table = std::move(half);
      }
  }
};

// A monomial of the mask polynomial: masks[mask] x X_first ... X_(k-1) x X_a^e.
template <class F>
struct Monomial {
  int mask, first, a, e;
  F bound = 1;  // the product of its bound variables

  int exponent(int b) const { return (b >= first) + (b == a ? e : 0); }
  // Its sum over the variables from b on.
  F sum_from(int b) const { return bound * (i128(1) << (std::max(0, first - b) - (e && b <= a && a < first))); }
};

// What round a sends for sample j.
static F slope(const Json& op, const vector<F>& r, int a, int j) {
  const int k = r.size(), n = op.num("along");
  F *values = View(op["values"]).shared(n << k) + (j << k), *at = View(op["at"]).shared(n * k) + j * k;
  F total = View(op["pads"]).shared(n * k)[a * n + j];
  for (int x = 0; x < 1 << k; x++) {
    F term = x >> a & 1 ? values[x] : 0 - values[x];
    for (int b = 0; b < k; b++)
      if (F y = b < a ? r[b] : at[b]; b != a) term *= x >> b & 1 ? y : 1 - y;
    total += term;
  }
  return total;
}

// Steps 1 to 4, with k rounds of degree D.
template <class F>
static void prove(const Json& op, vector<Summand<F>>& summands, int k, int D, bool evaluate) {
  int sigmas = 0, E = op.num("steep", D);
  vector<Monomial<F>> U;
  for (int i = 0; i <= k; i++)
    for (int e = 0; e < (i <= 5 ? E : D); e++, sigmas++)
      for (int a = 0; a < (e >= D ? 5 : e ? k : 1); a++) U.push_back({sigmas, i, a, e});
  for (int e = D; e < op.num("last", D); e++) U.push_back({sigmas++, k - 1, k - 1, e});
  vector<Operand<F>*> masked;
  for (auto& S : summands)
    for (auto& x : S.operands)
      if (x.masked) masked.push_back(&x);
  const bool bare = !op.find("masks");
  if (bare && (op["op"].text != "sumcheck" || op.find("maskw") || op.find("prime") || !std::is_same_v<F, ::F>)) fail("the line lacks masks");
  if (bare) U.clear();
  F* masks = bare ? nullptr : View(op["masks"]).shared<F>(sigmas + masked.size());
  for (int u = 0; u < masked.size(); u++) masked[u]->xi = bare ? 0 : masks[sigmas + u];

  // T and phi are the verifier's; they matter only under --check.
  F unused, &phi = options.count("--check") ? *View(op["phi"]).shared<F>(1) : unused;
  vector<F> mu(1);
  for (auto& m : U) mu[0] += masks[m.mask] * m.sum_from(0);
  if (!bare) take_turns(op, mu);
  F eps = bare ? 1 : transcript.coins<F>(1)[0], T = mu[0] + eps * phi, pi = 1;

  vector<F> r(k), told;
  const int along = op.num("along", 0);
  if (along && op["op"].text != "lanes") fail("only lanes have samples");
  for (int a = 0; a < k; a++) {
    vector<F> h((a == k - 1 ? op.num("last", D) : a < 5 ? E : D) + 1);
    for (auto& m : U) h[m.exponent(a)] += masks[m.mask] * m.sum_from(a + 1);
    for (auto& S : summands) S.add_round(a, a == k - 1 && !bare, eps, h);
    h.erase(h.begin() + 1);
    if constexpr (!in_g<F>)
      for (int j = 0; j < along; j++) h.push_back(slope(op, r, a, j));
    take_turns(op, h, 1 + a);
    told.insert(told.end(), h.end() - along, h.end());
    h.resize(h.size() - along);
    pi *= r[a] = transcript.coins<F>(1)[0];
    for (auto& m : U) m.bound *= power(r[a], m.exponent(a));
    for (auto& S : summands) S.bind(a, r[a]);
    T = h[0] + (T - 2 * h[0]) * r[a];
    for (int e = 2; e <= h.size(); e++) T += h[e - 1] * (power(r[a], e) - r[a]);
  }

  F scale = late() ? 1 : inverse(eps * pi), over_pi = eps * scale, bend = r[k - 1] * (r[k - 1] - 1);
  vector<F> v, eta, coef, maskw(sigmas);
  for (auto x : masked) v.push_back(x->table[0] + x->xi * bend);
  if (v.size()) {
    take_turns(op, v, 1 + r.size());
    eta = transcript.coins<F>(v.size());
  }
  for (auto& m : U) maskw[m.mask] += m.bound * scale;
  for (F e : eta) maskw.push_back(e * bend);
  phi = T * scale;
  if (!evaluate) coef = {over_pi};
  else
    for (int u = 0; auto& S : summands) {
      F c = S.missing * over_pi;
      bool linear = false;
      for (auto& x : S.operands)
        if (x.masked) {
          c *= power(v[u], x.pow);
          phi += eta[u] * v[u];
          coef.push_back(eta[u++]);
        } else if (x.secret) linear = true;
        else c *= power(x.table[0], x.pow);
      if (linear) coef.push_back(c);
      else phi = phi - c;
    }
  View(op["r"]).put(r);
  if (along) View(op["told"]).put(told);
  if (late()) coef.push_back(eps * pi);
  View(op["coef"]).put(coef);
  if (!bare) View(op["maskw"]).put(maskw);
}

static u64 variables(int at, i64 n) { return ((1ull << log2_up(n)) - 1) << at; }

static i64 room_of(const Json& dim) { return dim.find("bits") ? 1ll << dim.num("bits") : dim.num("n"); }

template <class F>
static Operand<F> read_operand(const Json& j, const Json& dims, int k) {
  struct Dim {
    i64 n, at, stride, room;
  };
  View v = j;
  v.expect_numbers<F>();
  if (v.list.size()) fail("an operand has a list");
  int card_at = k - log2_up(cards);
  if (v.depends_on_card() && card_at < 0) fail("too few rounds for the card's bits");
  Operand<F> x = {v.depends_on_card() ? variables(card_at, cards) : 0, {}, j.num<int>("pow", 1), j.flag("secret")};
  if (v.b->digits && !x.secret) fail("a public operand is not of kind field");
  vector<Dim> own;
  for (int d = 0; auto& dim : dims)
    if (i64 stride = v.stride(d++)) own.push_back({dim.num("n"), dim.num("at"), stride, room_of(dim)});
  for (auto& d : own) x.has |= variables(d.at, d.room);
  x.table.resize(1ll << std::popcount(x.has));
  parallel(x.table.size(), 1, [&](i64 i) {
    i64 point = _pdep_u64(i, x.has), card = v.depends_on_card() ? point >> card_at : 0, entry = v.o + v.c * card;
    for (auto& d : own) {
      i64 index = (point & variables(d.at, d.room)) >> d.at;
      if (index >= d.n) return;
      entry += index * d.stride;
    }
    v.b->check(entry, 1);
    x.table[i] = v.b->value<F>(card, entry);
  });
  return x;
}

INSTRUCTION(at) {
  int k = op.num("rounds");
  const Json& j = op["summands"].items[0];
  Summand<F> S = {{read_operand<F>(j["in"].items[0], j["dims"], k)}};
  for (int a = 0; a < k; a++) S.bind(a, View(op["r"]).shared(k)[a]);
  View(op["out"]).put({S.operands[0].table[0]});
}

template <class F>
static Summand<F> read_summand(const Json& j, int k) {
  Summand<F> S;
  int secrets = 0, end = k;
  for (auto& view : j["in"]) {
    if (j.flag("slopes") && View(view).b->digits) S.sloped.push_back(S.operands.size());
    auto& x = S.operands.emplace_back(read_operand<F>(view, j["dims"], k));
    secrets += x.secret * x.pow;
    if (View(view).depends_on_card()) end = k - log2_up(cards);
  }
  if (!secrets) fail("a summand has no secret");
  for (auto& x : S.operands) x.masked = x.secret && secrets > 1;
  for (auto& dim : j["dims"])
    if (u64 bits = variables(dim.num("at"), room_of(dim))) {
      if (bits >> end) fail("dims share rounds or are out of order");
      if (bits & ~S.has()) fail("no operand has one of the dims");
      end = dim.num("at");
    }
  return S;
}

FIELD_INSTRUCTION(sumcheck, "r") {
  int k = op.num("rounds");
  if (k < 1 || k > 62) fail("rounds out of range");
  vector<Summand<F>> summands;
  for (auto& j : op["summands"]) summands.push_back(read_summand<F>(j, k));
  int D = op.num("degree", 1);
  for (int a = 0; a < k - bool(op.find("last")); a++)
    for (auto& S : summands) {
      bool last = a == k - 1;
      int degree = last && !(S.has() >> a & 1);
      for (auto& x : S.operands) degree += x.pow * (last && x.masked && op.find("masks") ? 2 : x.has >> a & 1);
      D = std::max(D, degree);
    }
  prove(op, summands, k, D, true);
}

// A table is the summand f (k[0] f + w), whose places are variables past the last round.
INSTRUCTION(lanes) {
  int sides = op.num("sides", 1), rounds = 5 + log2_up(cards / sides);
  F* cardw = View(op["cardw"]).shared(cards);
  vector<Summand<F>> summands;
  vector<vector<F>> out;
  for (auto& table : op["tables"]) {
    i64 J1 = table.num("J1"), A = table.num("A"), J2 = table.num("J2"), R = table.num("R"), places = J1 * A * J2;
    F *k = View(table["k"]).shared(2), *omega = View(table["omega"]).shared(J1 * J2);
    F *given = View(table["v"]).shared(32 * A), *lambda = View(op["lambda"]).shared(R);
    vector<F> v(given, given + 32 * A);
    if (table.find("mix")) {
      F* mix = View(table["mix"]).shared(1 + table["claims"].items.size());
      for (F& x : v) x = x * *mix;
      for (auto& claim : table["claims"]) {
        F *wa = View(claim["wa"]).shared(A), *wl = View(claim["wl"]).shared(32), scale = *++mix;
        for (i64 i = 0; i < 32 * A; i++) v[i] += scale * wa[i / 32] * wl[i % 32];
      }
    }
    u64 all = variables(0, sides * places << rounds);
    vector<F> f(all + 1), w(all + 1);
    for (int card = 0; card < cards; card++) {
      u32* planes = View(table["planes"]).planes(card, table.num("J1") * table.num("A") * table.num("J2") * table.num("R"));
      parallel(places, 8 * R, [&](i64 place) {
        i64 a = place / J2 % A, chunk = place / J2 / A * J2 + place % J2;
        for (int lane = 0; lane < 32; lane++) {
          i64 i = (place * cards + card) * 32 + lane % 8 * 4 + lane / 8;
          F total;
          for (i64 row = 0; row < R; row++) total += if_set(planes[place * R + row] >> lane & 1, lambda[row]);
          f[i] = total;
          w[i] = k[0] * total + k[1] + cardw[card] * omega[chunk] * v[32 * a + lane];
        }
      });
    }
    out.emplace_back(places);
    auto& operands = summands.emplace_back().operands;
    operands.push_back({all, std::move(f)}), operands.push_back({all, std::move(w)});
  }
  prove(op, summands, rounds, 2, false);
  vector<vector<F>> by_side;
  for (int side = 0; side < sides; side++)
    for (int t = 0; t < out.size(); t++) {
      for (i64 place = 0; place < out[t].size(); place++) out[t][place] = summands[t].operands[0].table[place * sides + side];
      by_side.push_back(out[t]);
    }
  put_places(op, op["out"], by_side);
}
