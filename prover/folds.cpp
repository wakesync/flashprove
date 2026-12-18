// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Finds the cheapest way to run a sum as a fold. What the fold can't do is left to a small sum over its result.
#include "folds.h"

#include <cmath>
#include <optional>

#include "padding.h"

namespace {

struct Route {
  Fold fold;
  bool outer;
  std::optional<Sum> rest;  // its last operand is the fold's result
  double cost = INFINITY;
};

// Cuts a dim in two. It keeps the fast part, of size n.
void split(Sum &f, int dim, i64 n, std::vector<View *> views = {}) {
  f.dims.push_back(f.dims[dim] / n), f.dims[dim] = n;
  views.push_back(&f.out);
  for (View &v : f.in) views.push_back(&v);
  for (View *v : views)
    for (; v; v = v->l.get()) {
      if (v->l) v->l = std::make_shared<View>(*v->l);
      v->s.resize(f.dims.size());
      v->s.back() = v->s[dim] * n;
    }
}

// Whether the rows of out are surely equal or disjoint.
bool apart(const Fold &f) {
  const View &out = f.out;
  if (out.c < 0 || out.ls < 0 || std::ranges::any_of(out.s, [](i64 s) { return s < 0; })) return false;
  if (out.l && !out.b->n) return false;  // nothing bounds the list
  std::vector<std::pair<i64, i64>> columns, all;  // strides and sizes
  i64 last = out.o;
  for (size_t d = 0; d < f.dims.size(); d++) {
    if (f.inRun(d) && out.stride(d)) columns.push_back({out.stride(d), f.dims[d]});
    if (out.stride(d)) all.push_back({out.stride(d), f.dims[d]}), last += out.stride(d) * (f.dims[d] - 1);
  }
  // The entries that they cover, or 0 if a stride doesn't clear the smaller ones.
  auto span = [](auto steps) {
    std::ranges::sort(steps);
    i64 covered = 1;
    for (auto [stride, n] : steps) covered = covered && (n == 1 || stride >= covered) ? covered + stride * (n - 1) : 0;
    return covered;
  };
  if (out.l && span(columns) && span(columns) <= rowSpacing(f)) return true;
  if (out.l && out.ls) all.push_back({out.ls, (out.b->n - 1 - last) / out.ls + 1});
  return span(all);
}

// The route that writes straight to out, or the one that goes through scratch memory.
Route route(const Fold &whole, bool outer, bool straight) {
  Route r{whole, outer};
  Fold &f = r.fold;
  auto onRun = [&](const View &v) { return std::ranges::any_of(f.run, [&](int d) { return has(v, d); }); };
  if (!outer && onRun(f.out)) return r;
  Fold later = whole;
  auto waits = [&](const View &v) { return onRun(v) == outer && extent(f.dims, v) > 1; };
  std::erase_if(f.in, waits);
  std::erase_if(later.in, std::not_fn(waits));
  f.sparse &= !f.in.empty();

  double more = 0;
  if (straight) {
    if (!later.in.empty() || !apart(f) || (f.out.l && (!outer || onRun(*f.out.l)))) return r;
    for (size_t d = 0; d < f.dims.size(); d++)
      if (f.inRun(d) == outer && !f.out.stride(d)) return r;
  } else {
    f.out = fieldView(nullptr, Dims(f.dims.size())), f.add = later.sparse = false, later.scale = Fe{1};
    i64 size = 1;
    for (int d : memoryOrder(f.dims, f.x)) {
      bool kept = outer ? f.inRun(d) || has(whole.out, d) || later.weighted(d) : !f.inRun(d);
      if (!has(f.x, d) && !f.weighted(d)) f.dims[d] = 1;
      else if (kept) f.out.s[d] = size, size *= f.dims[d];
      else later.dims[d] = 1;
    }
    more = LAUNCH_COST + (later.out.l ? 20. : 6. + 4 * later.in.size()) * volume(later.dims);
    later.in.push_back(f.out);
    r.rest = later;
  }
  r.cost = more + (outer ? outerCost(f) : innerCost(f));
  return r;
}

// Bounds on the entries that x names on any card, modulo "room". They say nothing if the last isn't under it.
std::pair<i64, i64> reach(const Card &c, const Dims &dims, const View &x, i64 room) {
  i64 first = room, last = x.l && x.ls % room ? room : 0;
  for (int card = 0; card < c.cards; card++) {
    i64 start = (x.o + x.c * card) % room;
    first = std::min(first, start), last = std::max(last, start);
  }
  for (size_t d = 0; d < dims.size(); d++) last += x.stride(d) % room * (dims[d] - 1);
  return {first, last};
}

// Of every "room" entries of x's buffer only the first "own" may be other than 0. Returns the least dims that reach
// all of those on any card, after splitting a dim that runs through several rooms.
Dims liveDims(const Card &c, Sum &s, const View &x, i64 own, i64 room) {
  for (size_t d = 0; d < s.dims.size(); d++)
    if (i64 stride = x.stride(d) % room; stride && room % stride == 0 && s.dims[d] % (room / stride) == 0) split(s, d, room / stride);
  auto [first, last] = reach(c, s.dims, x, room);
  Dims dims = s.dims;
  for (size_t d = 0; d < dims.size() && last < room; d++)
    if (i64 stride = x.stride(d) % room) dims[d] = std::clamp<i64>(ceilDiv(own - first, stride), 1, dims[d]);
  return dims;
}

#ifdef LONG
// Weighted rows of elements, which a list sends to their rows of out.
Step scattered(Card &c, const Sum &s) {
  if (DRAWN_PRIME || !s.out.l || s.sparse || volume(s.dims) < (c.toy() ? 1 << 10 : 1 << 20)) return {};
  for (size_t d = 0; d < s.dims.size(); d++) {
    auto has = [&](const View &v) { return ::has(v, d); };
    if (s.out.stride(d) != 1 || s.dims[d] < 64 || listHas(s.out, d) || std::ranges::count_if(s.in, has) != 1) continue;
    auto x = std::ranges::find_if(s.in, has);
    Fold f{s, *x, {}, {(int)d}};
    f.in.erase(f.in.begin() + (x - s.in.begin()));
    auto plain = [](const View &v) { return v.b->kind == Buffer::Field && !v.form; };
    if (std::ranges::all_of(s.in, plain) && x->stride(d) == 1 && !listHas(*x, d) && apart(f) && outerCost(f) < INFINITY) return prepareOuter(c, f);
  }
  return {};
}

#endif
}  // namespace

Step skipPadding(Card &c, Sum &s) {
  std::vector<Step> zeros;
  for (const View &x : s.in) {
    if (x.b->kind != Buffer::Int || std::ranges::any_of(x.s, [](i64 stride) { return stride < 0; })) continue;
    Windows windows = nonzeroWindows(c, *x.b);
    for (auto [own, room] : windows) {
      Dims dims = liveDims(c, s, x, own, room);
      for (size_t d = 0; d < dims.size(); d++) {
        if (dims[d] == s.dims[d] || listHas(s.out, d)) continue;
        Sum rest{s.dims, s.out, {}, Fe{}};
        i64 skipped = dims[d] * s.out.stride(d);
        rest.dims[d] -= dims[d], rest.out.o += skipped, rest.out.p = (Fe *)rest.out.p + skipped;
        if (skipped && !s.add) zeros.push_back(prepareGeneralSum(c, rest));
        s.dims[d] = dims[d];
      }
    }
    if (x.b->bf16.is && c.slot<Live>(x.b).known && x.b->bytes < 2 * x.b->n) REQUIRE(2 * reach(c, s.dims, x, x.b->n).second < x.b->bytes);  // absent experts
    for (auto &[own, room] : windows) own = reach(c, s.dims, x, room).second + 1;
    if (std::ranges::count(s.in, x.b, &View::b) == 1) readsOnly(c, *x.b, windows);
  }
  return zeros.empty() ? Step() : sequence(zeros);
}

Step prepareFold(Card &c, const Sum &s) {
  auto bytes = [&](const View &v) { return v.b->kind == Buffer::Int ? extent(s.dims, v) * v.b->digits : 0; };
  auto x = std::ranges::max_element(s.in, {}, bytes);
#ifdef LONG
  if (x != s.in.end() && !bytes(*x)) return scattered(c, s);
#endif
  if (x == s.in.end() || !bytes(*x)) return {};
  if (std::ranges::any_of(s.in, [](const View &v) { return v.form && v.b->kind == Buffer::Field; })) return {};
  Route best;
  best.cost = LAUNCH_COST + volume(s.dims) * (x->b->digits + 2. * s.in.size()) + 15. * extent(s.dims, s.out);  // the general path
  if (best.cost < 3 * LAUNCH_COST) return {};

  Fold f{s, *x};
  f.in.erase(f.in.begin() + (x - s.in.begin()));
  auto lazy = [](const View &v) { return v.form; };
  if (auto y = std::ranges::find_if(f.in, lazy); y != f.in.end()) {
    if (!(f.pair = Pair::of(c, *x, *y)) && !(f.pair = Pair::of(c, *y, *x))) return {};
    if (f.pair->cross) return {};
    f.in.erase(y);
  }
  if (auto coded = Coded::of(c, *x); coded && coded->part >= Coded::PRODUCT) f.coded = coded;
  if ((x->form && !f.pair && !f.coded) || std::ranges::any_of(f.in, lazy)) return {};
  auto consider = [&](Fold g, bool outer) {
    i64 places = g.size(g.run) | g.x.o | g.x.c | g.x.ls | (g.x.b->digits > 1 ? g.x.b->n : 0);
    for (int d : g.others(g.x, [](int) { return true; })) places |= g.x.stride(d);
    if (g.x.form ? places % 32 || !(outer || g.pair) : places % 16) return;
    auto offer = [&] {
      for (bool straight : {true, false})
        if (Route r = route(g, outer, straight); r.cost < best.cost) best = r;
    };
    offer();
    if (g.coded && g.coded->codes->sloped) return;  // Its rows stay whole, so that their grids can be kept.
    // A run that is kept takes in the other dims that are just kept. A very short summed run takes in summed dims.
    for (int d : g.others(g.x, [&](int d) { return g.x.stride(d) && !listHas(g.x, d) && !listHas(g.out, d); }))
      if (outer ? has(g.out, d) && !g.weighted(d) : !has(g.out, d) && g.size(g.run) * g.dims[d] <= (g.size(g.run) == 128 && g.x.b->digits == 1 ? 1024 : 160)) g.run.push_back(d), offer();
  };
  for (int d : memoryOrder(f.dims, f.x)) {
    i64 before = f.size(f.run);
    if (f.x.stride(d) != before || listHas(f.x, d)) break;
    f.run.push_back(d);
    consider(f, true);
    // An inner fold's rows are short, or else so many that they fill the card.
    for (i64 most : {(i64)1024, std::clamp<i64>(extent(f.dims, f.x) >> 15, 2048, (1 << 16) / f.x.b->digits)}) {
      i64 n = std::min(f.dims[d], most / before);
      while (n > 1 && (f.dims[d] % n || before * n % 16)) n--;
      if (n <= 1) continue;
      Fold g = f;
      if (n < f.dims[d]) split(g, d, n, {&g.x});
      consider(g, false);
    }
  }
  if (best.fold.run.empty()) return {};

  Step rest;
  if (best.rest) {
    best.fold.out.p = best.rest->in.back().p = c.scratch<Fe>(extent(best.fold.dims, best.fold.out));
    rest = prepareGeneralSum(c, *best.rest);
  }
  if ((best.fold.piece = x->b->bf16) && !DRAWN_PRIME) best.fold.scale *= power(inverse(Fe{2}), 134 - Bf16::POWER);
  return sequence({best.outer ? prepareOuter(c, best.fold) : prepareInner(c, best.fold), rest});
}
