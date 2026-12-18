// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Folded trees and the switch from G (LONG.md section 1). A part of binary.cpp.

namespace {

constexpr int FOLD = 16, SKIP = 352, TAIL = 384, OUTSIDE = 7;

vector<u64> coefficients(const Json& op) {
  const i64 count = op.num("count"), skip = SKIP / cards, pad = (TAIL - SKIP) / cards;
  vector<u64> c(TAIL + 2 * cards * count);
  for (int card = 0; card < cards; card++) {
    const u32* tail = View(op["tail"]).planes(card, 2 * (skip + pad));
    memcpy(&c[card * skip], tail, 8 * skip), memcpy(&c[SKIP + card * pad], tail + 2 * skip, 8 * pad);
    memcpy(&c[TAIL + 2 * card * count], View(op["in"]).field<G>(card, count), 16 * count);
  }
  return c;
}

// From powers of the variable to the basis X_j, along these bits of an entry's number.
void change_basis(vector<u64>& x, int low, int bits) {
  if (bits < 2) return;
  const int t = std::bit_floor(bits - 1u);
  for (int l = bits; l-- > t;)  // divides by s_t^(2^(l - t))
    for (i64 i = x.size(), step = ((1l << l) - (1l << (l - t))) << low; i--;)
      if (i >> (low + l) & 1) x[i - step] ^= x[i];
  change_basis(x, low, t), change_basis(x, low + t, bits - t);
}

u64 folded_point(i64 leaf, int j) { return times(1ull << j, point((1l << 31) + leaf)); }

vector<string> folded_leaves(const vector<u64>& c, i64 n) {
  const i64 size = std::bit_ceil(c.size());
  vector<string> leaves(n, string(8 * FOLD, 0));
  parallel(FOLD, n, [&](i64 j) {
    vector<u64> row(size);
    for (u64 i = 0, power = 1; i < c.size(); i++, power = times(power, 1ull << j)) row[i] = times(c[i], power);
    change_basis(row, 0, std::countr_zero(u64(size)));
    for (i64 first = 0; first < n; first += size) {
      vector<u64> x = row;
      // Cf. the transform of Lin, Chung and Han, on Cantor's points (spec/MACHINE.md).
      for (i64 half = size / 2; half; half /= 2)
        for (i64 start = 0; start < size; start += 2 * half)
          for (u64 i = start, w = point(((1l << 31) + first + start) / half); i < start + half; i++) x[i] ^= times(w, x[i + half]), x[i + half] ^= x[i];
      for (i64 i = 0; i < size && first + i < n; i++) memcpy(&leaves[first + i][8 * j], &x[i], 8);
    }
  });
  return leaves;
}

Levels folded_levels(vector<string> leaves) {
  parallel(leaves.size(), 50, [&](i64 i) { leaves[i] = H(leaves[i]); });
  return levels_over(std::move(leaves));
}

struct Folded {
  vector<E> points, answers, weights;  // until the opening, only the outside points
};

Folded& folded(const Json& name) { return std::any_cast<Folded&>(buffer(name).object); }

// The weights in G of the columns of a term of LONG.md that isn't dense.
vector<G> on_columns(const Json& term, int card) {
  const i64 count = term.num("count"), len = term.num("len", count);
  const G *right = View(term["right"]).field<G>(card, len), *pages = term.find("pages") ? View(term["pages"]).field<G>(card, count / len) : nullptr;
  vector<G> out(count);
  for (i64 i = 0; i < count; i++) out[i] = right[i % len] * (pages ? pages[i / len] : 1);
  return out;
}

// Calls f(i, s, the weight of pair s of column i).
void for_pairs(const Json& term, int card, auto f) {
  const i64 count = term.num("count");
  const G* dense = term.find("dense") ? View(term["dense"]).field<G>(card, 32 * count) : nullptr;
  const G* left = dense ? nullptr : View(term["left"]).field<G>(card, 32);
  const vector<G> right = dense ? vector<G>() : on_columns(term, card);
  for (i64 i = 0; i < count; i++)
    for (int s = 0; s < 32; s++) f(i, s, dense ? dense[32 * i + s].v : (left[s] * right[i]).v);
}

void add_switched(const Json& term, int card, auto add) {
  E eta[127];
  for (int n = 0; n < 127; n++) eta[n] = get(term["eta"], n);
  for_pairs(term, card, [&](i64 i, int s, u128 w) {
    E psi;
    for (int n = 0; n < 127; n++)
      if (w >> n & 1) psi += eta[n];
    add(64 * i + 2 * s, psi), add(64 * i + 2 * s + 1, psi.times_y());
  });
}

void add_folds(const Json& term, int card, auto add) {
  const i64 count = term.num("count"), first = term.num("from") + 2 * card * count;
  parallel(term["folds"].items.size(), count, [&](i64 s) {
    const Folded& tree = folded(term["folds"].items.at(s));
    for (size_t p = 0; p + (term.num("from") < SKIP ? OUTSIDE : 0) < tree.weights.size(); p++) {
      E w = tree.weights[p], square = tree.points[p];
      for (i64 e = first; e; e /= 2, square = square * square) w = e % 2 ? w * square : w;
      for (i64 i = 0; i < 2 * count; i++, w = w * tree.points[p]) add(i / 2 * 64 + 2 * s + i % 2, w);
    }
  });
}

}  // namespace

INSTRUCTION(exponents) {
  const i64 n = op.num("n");
  F* out = View(op["out"]).shared(2 * n);
  for (i64 i = 0; i < n; i++) {
    const u128 t = 1 + modulo(transcript.strings(op.num("first") + i), (u128(1) << 127) - 2);
    out[2 * i].v = u64(t), out[2 * i + 1].v = t >> 64;
  }
}

INSTRUCTION(foldcommit) {
  const vector<u64> c = coefficients(op);
  const i64 n = op.num("n");
  if (n < 256 || n & (n - 1) || n > 1 << 29) fail("no such code");
  const string root = folded_levels(folded_leaves(c, n)).back()[0];
  Folded tree;
  transcript.proof += root;
  transcript.root(root);
  transcript.work(0);
  for (int i = 0; i < OUTSIDE; i++) {
    E value;
    tree.points.push_back(coin(i));
    for (i64 k = c.size(); k--;) value = value * tree.points[i] + (k < SKIP ? 0 : c[k]);
    tree.answers.push_back(value);
  }
  for (E answer : tree.answers) send(answer);
  buffer(op["tree"]).object = std::move(tree);
}

INSTRUCTION(foldopen) {
  const i64 n = op.num("n"), t = op.num("t"), first = op.num("first");
  const vector<i64> positions = in_cells(n, t, op.num("cell"), first);
  for (auto& entry : op["trees"]) {
    Folded& tree = folded(entry["tree"]);
    const vector<string> leaves = folded_leaves(coefficients(entry), n);
    vector<E> points, values;
    for (i64 i : positions) {
      transcript.proof += leaves[i];
      for (int j = 0; j < FOLD; j++) points.push_back(folded_point(i, j)), values.push_back(item<u64>(leaves[i], j));
    }
    const Levels levels = folded_levels(leaves);
    for (auto [level, i] : siblings(positions, n)) transcript.proof += levels[level][i];
    tree.points.insert(tree.points.begin(), points.begin(), points.end());
    values.insert(values.end(), tree.answers.begin(), tree.answers.end());
    tree.answers = values;
  }
}

INSTRUCTION(foldweigh) {
  E shown;
  for (i64 number = 0, first = op.num("first"); auto& name : op["trees"]) {
    Folded& tree = folded(name);
    const E alpha = coin(first + tree.points.size() + number++);
    for (size_t p = 0; p < tree.points.size(); p++) shown += tree.weights.emplace_back(alpha * coin(first + p)) * tree.answers[p];
  }
  if (checking()) put(op["phi"], get(op["phi"]) + shown);
}

INSTRUCTION(gather) {
  E M[127];
  for (auto& term : op["terms"])
    for (int card = 0; card < cards; card++) {
      Buffer& in = buffer(term["in"]);
      if (512 * (term.num("from") + term.num("count")) > in.size()) fail("a term reaches past " + in.name);
      const u64* words = in.on<u64>(card) + 64 * term.num("from");
      u64* sums = term.find("sums") ? (u64*)View(term["sums"]).planes(card, 128 * 128) : nullptr;
      const vector<G> right = sums ? on_columns(term, card) : vector<G>();
      if (sums) std::fill_n(sums, 64 * 128, 0);
      for_pairs(term, card, [&](i64 i, int s, u128 w) {
        const u64* pair = words + 64 * i + 2 * s;
        for (int n = 0; n < 127; n++) {
          if (w >> n & 1) M[n] += E(pair[0], pair[1]);
          if (sums && right[i].v >> n & 1) sums[64 * n + 2 * s] ^= pair[0], sums[64 * n + 2 * s + 1] ^= pair[1];
        }
      });
    }
  for (int n = 0; n < 127; n++) put(op["out"], M[n], n);
}
