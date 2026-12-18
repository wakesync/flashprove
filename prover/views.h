// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// How kernels follow views (MACHINE.md section 2). A thread names an index by one number, and a path turns that
// number into the entry of a view.
#pragma once
#include "tasks.h"

using Dims = std::vector<i64>;

i64 volume(const Dims &dims);
inline bool has(const View &v, int dim) { return v.stride(dim) || (v.l && has(*v.l, dim)); }
inline bool listHas(const View &v, int dim) { return v.l && has(*v.l, dim); }
// The number of entries that a view names, with repeats from its lists.
i64 extent(const Dims &dims, const View &v);
// The dims from the fastest in a view's memory to the slowest, then those of its lists, then those that it lacks.
std::vector<int> memoryOrder(const Dims &dims, const View &v);
// Drops dims of size 1, and joins those that follow one another in all the views.
void simplify(Dims &dims, const std::vector<View *> &views);

// Views of scratch or constant memory.
View fieldView(const Fe *p, Dims strides);
View listView(const u32 *p, Dims strides);

// With toAll, every card writes its entries to all cards' copies of the output.
PER_FIELD Step prepareCopy(Card &c, Dims dims, View out, View in, bool toAll = false, i64 bound = -1);

// An order of counting through indices.
struct Walk {
  Dims dims;
  std::vector<int> order;  // the fastest dim first
};

using Path = int;  // its first term

// With P the number of indices before a dim first moves, the entry at index number x is a weighted sum of the
// quotients x / P. A walk has at most 2^31 indices.
struct Paths {
  static constexpr int CAPACITY = 96;
  struct Term {
    u32 reciprocal, shift;  // of P
    i64 weight;
  };
  i64 used = 1;  // path 0 leads to 0
  // A term without a reciprocal ends a sum. If it has a weight, that is a list in which to look the sum up;
  // the list's stride and another sum then follow.
  Term terms[CAPACITY] = {};

  Path add(const Walk &walk, const View &v);  // leads to the entry's distance from v.p
  Path add(const Walk &walk, int dim);        // leads to the index in that dim; -1 is a dim of size 1

#ifdef __CUDACC__
  __device__ __forceinline__ i64 follow(Path path, u32 x) const {
    i64 entry = 0;
    for (int k = path;; k += 2) {
      for (; terms[k].reciprocal; k++) entry += (__umulhi(2 * x, terms[k].reciprocal) >> terms[k].shift) * terms[k].weight;
      if (!terms[k].weight) return entry;
      entry = __ldg((const u32 *)terms[k].weight + entry) * terms[k + 1].weight;
    }
  }
#endif
};

// A field or int buffer, read as elements.
struct Numbers {
  const void *p;
  i64 n;
  int digits;  // 0 for a field buffer
  Bf16 bf16;

  static Numbers of(const View &v) {
    REQUIRE(v.b->kind == Buffer::Field || v.b->kind == Buffer::G127 || (v.b->kind == Buffer::Int && v.b->digits <= 16));
    return {v.p, v.b->n, v.b->kind == Buffer::Int ? v.b->digits : 0, v.b->bf16};
  }

#ifdef __CUDACC__
  __device__ __forceinline__ Fe operator[](i64 i) const {
    if (!digits) return ((const Fe *)p)[i];
    if (bf16) return bf16.element(((const u16 *)p)[i]);
    u128 x = 0;
#pragma unroll 1
    for (int d = digits; d--;) x = x * 256 + ((const i8 *)p)[d * n + i];
    return fromSigned(x);
  }
#endif
};
