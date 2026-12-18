// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Makes the paths of views.h.
#include "views.h"

#include <numeric>

i64 volume(const Dims &dims) { return std::reduce(dims.begin(), dims.end(), (i64)1, std::multiplies()); }

i64 extent(const Dims &dims, const View &v) {
  i64 n = 1;
  for (size_t d = 0; d < dims.size(); d++)
    if (has(v, d)) n *= dims[d];
  return n;
}

std::vector<int> memoryOrder(const Dims &dims, const View &v) {
  auto rank = [&](int d) {
    int depth = 0;
    const View *level = &v;
    for (; level && !level->stride(d); level = level->l.get()) depth++;
    return std::pair(depth, level ? std::abs(level->stride(d)) : 0);
  };
  std::vector<int> order(dims.size());
  std::iota(order.rbegin(), order.rend(), 0);
  std::ranges::stable_sort(order, {}, rank);
  return order;
}

void simplify(Dims &dims, const std::vector<View *> &views) {
  std::vector<Dims *> strides;
  for (View *v : views)
    for (; v; v = v->l.get()) {
      if (v->l) v->l = std::make_shared<View>(*v->l);  // other copies of the view keep their list
      v->s.resize(dims.size());
      strides.push_back(&v->s);
    }
  for (int slow = dims.size(); slow--;) {
    for (int fast = dims.size(); fast-- && dims[slow] != 1;) {
      auto follows = [&](Dims *s) { return (*s)[slow] == (*s)[fast] * dims[fast]; };
      if (fast == slow || dims[fast] == 1 || !std::ranges::all_of(strides, follows)) continue;
      dims[fast] *= dims[slow];
      dims[slow] = 1;
    }
    if (dims[slow] != 1) continue;
    dims.erase(dims.begin() + slow);
    for (Dims *s : strides) s->erase(s->begin() + slow);
  }
}

View fieldView(const Fe *p, Dims strides) {
  static const Buffer scratch{Buffer::Field, "scratch"};
  return {&scratch, 0, 0, 0, strides, nullptr, (void *)p};
}

View listView(const u32 *p, Dims strides) {
  static const Buffer scratch{Buffer::List, "scratch"};
  return {&scratch, 0, 0, 0, strides, nullptr, (void *)p};
}

Path Paths::add(const Walk &walk, const View &v) {
  Path first = used;
  auto push = [&](Term t) {
    if (used == CAPACITY) fail("the views have too many strides");
    terms[used++] = t;
  };
  if (v.l) {
    add(walk, *v.l);
    terms[used - 1].weight = (i64)v.l->p;
    push({0, 0, v.ls});
  }
  i64 period = 1, rewind = 0;
  for (int d : walk.order) {
    if (walk.dims[d] == 1) continue;
    // Division by a multiplication, exact below 2^31 (Granlund and Montgomery, 1994).
    u32 shift = ceilLog2(period), reciprocal = ceilDiv(1ll << (31 + shift), period);
    if (v.stride(d) != rewind) push({reciprocal, shift, v.stride(d) - rewind});
    period *= walk.dims[d];
    REQUIRE(period <= 1ll << 31);
    rewind = v.stride(d) * walk.dims[d];
  }
  push({});
  return first;
}

Path Paths::add(const Walk &walk, int dim) {
  Dims strides(walk.dims.size());
  if (dim >= 0) strides[dim] = 1;
  return add(walk, listView(nullptr, strides));
}
