// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Folds: sums with one large int operand x. They work on a run of x's entries, in one piece or in several.
// An outer fold keeps the run, and so adds up weighted rows. An inner fold sums over it.
#pragma once
#include <utility>

#include "sum.h"

// "in" holds the other operands, the weights. In an outer fold none of them has a dim of the run.
// The run's pieces start and end on multiples of 16. The strides of out aren't negative, and its rows are
// equal or disjoint (equal only in an outer fold, through a list).
struct PER_FIELD Fold : Sum {
  View x;
  Bf16 piece;            // whether it holds bfloat16 numbers
  std::vector<int> run;  // its dims, the fastest first
  std::optional<Pair> pair;  // in an outer fold, x may stand for its product
  std::optional<Coded> coded;  // or be coded

  i64 size(const std::vector<int> &some) const {
    i64 n = 1;
    for (int d : some) n *= dims[d];
    return n;
  }
  bool inRun(int d) const { return std::ranges::count(run, d); }
  // Whether the run is in one piece in a view's memory.
  bool unbroken(const View &v) const {
    i64 next = 1;
    return std::ranges::all_of(run, [&](int d) { return v.stride(d) == std::exchange(next, next * dims[d]); });
  }
  // The distance between the run's pieces of 128 entries in x, or 0 if they don't lie at equal distances.
  i64 apart() const {
    i64 n = 1, distance = 128;
    for (int d : run) {
      if (n == 128) distance = x.stride(d);
      if (x.stride(d) != (n < 128 ? n : n / 128 * distance) || (n < 128 && n * dims[d] > 128 && n * dims[d] % 128)) return 0;
      n *= dims[d];
    }
    return n % 128 ? 0 : distance;
  }
  bool weighted(int d) const {
    return std::ranges::any_of(in, [&](const View &v) { return has(v, d); });
  }
  // The dims outside the run that pass a test, in the order of a view's memory.
  template <class Test> std::vector<int> others(const View &v, Test test) const {
    std::vector<int> order = memoryOrder(dims, v);
    std::erase_if(order, [&](int d) { return inRun(d) || dims[d] == 1 || !test(d); });
    return order;
  }
};

// Prices, to choose by.
constexpr double LAUNCH_COST = 3e6;
double outerCost(const Fold &f), innerCost(const Fold &f);
Step prepareOuter(Card &c, const Fold &f), prepareInner(Card &c, const Fold &f);
// The greatest common divisor of the distances between rows of out.
i64 rowSpacing(const Fold &f);

inline std::vector<int> operator+(std::vector<int> a, const std::vector<int> &b) {
  a.insert(a.end(), b.begin(), b.end());
  return a;
}

#ifdef __CUDACC__
// The product of a fold's weights and its scale.
struct Weights {
  Numbers factor[5];
  Path path[5];
  int count;
  Fe scale;
  int shift;  // modulo q, the scale lacks this power of two

  static Weights along(const Walk &walk, const Fold &f, Paths &paths) {
    Weights w{.scale = f.scale, .shift = f.piece.is ? -134 : 0};
    for (const View &v : f.in) w.factor[w.count] = Numbers::of(v), w.path[w.count++] = paths.add(walk, v);
    return w;
  }

  __device__ __forceinline__ Fe at(const Paths &paths, i64 i) const {
    Fe w = signedScale(scale);
#pragma unroll 1
    for (int k = 0; k < count; k++) {
      Fe next = factor[k][paths.follow(path[k], i)];
      if (k == 0 && scale == Fe{1}) w = next;
      else w *= next;
    }
#ifdef MOD_Q
    if (shift) w *= twoTo(shift);
#endif
    return w;
  }
};

__device__ __forceinline__ Fe times256(Fe a) { return reduceShort(wide(a) << 8, a.hi >> 56); }

// Joins the sums under four bytes of a weight.
__device__ __forceinline__ i64 ofBytes(i32 a, i32 b, i32 c, i32 d) { return a + b * 0x100ll + c * 0x10000ll + d * 0x1000000ll; }

// Transposes the (a, b) of two lanes that differ in this bit.
__device__ __forceinline__ void trade(i64 &a, i64 &b, int bit) {
  const bool upper = threadIdx.x & bit;
  const i64 theirs = __shfl_xor_sync(~0u, upper ? a : b, bit);
  a = upper ? theirs : a, b = upper ? b : theirs;
}

// Interleaves the 16-bit limbs of two neighbouring lanes' elements. The even lane gets the lower four pairs.
__device__ __forceinline__ uint4 paired(Fe w) {
  bool odd = threadIdx.x & 1;
  u64 theirs = __shfl_xor_sync(~0u, odd ? w.lo : w.hi, 1), a = odd ? theirs : w.lo, b = odd ? w.hi : theirs;
  return {__byte_perm(a, b, 0x5410), __byte_perm(a, b, 0x7632), __byte_perm(a >> 32, b >> 32, 0x5410),
          __byte_perm(a >> 32, b >> 32, 0x7632)};
}

// A sum of under 2^23 products of an element and a signed byte. It needs a carry after every 256.
struct Limbs {
  i32 limb[9] = {};  // limb[l] counts 2^(16 l)

  // Adds two products: a pair of weights times the lower or the upper two of four bytes.
  __device__ __forceinline__ void add(uint4 low, uint4 high, u32 bytes, bool upper) {
    u32 w[8] = {low.x, low.y, low.z, low.w, high.x, high.y, high.z, high.w};
#pragma unroll
    for (int l = 0; l < 8; l++) {
      if (upper) asm("dp2a.hi.u32.s32 %0, %1, %2, %0;" : "+r"(limb[l]) : "r"(w[l]), "r"(bytes));
      else asm("dp2a.lo.u32.s32 %0, %1, %2, %0;" : "+r"(limb[l]) : "r"(w[l]), "r"(bytes));
    }
  }

  __device__ __forceinline__ void carry() {
#pragma unroll
    for (int l = 0; l < 8; l++) limb[l + 1] += limb[l] >> 16, limb[l] &= 0xffff;
  }

  __device__ __forceinline__ Fe value() {
    // Adding 2^30 p makes the sum positive.
    constexpr i32 BIAS[9] = {0, 0x4000, 0, 0xc000, 0xfffd, 0xffff, 0xffff, 0xffff, (1 << 30) - 1};
#pragma unroll
    for (int l = 0; l < 9; l++) limb[l] += DRAWN_PRIME ? 0 : BIAS[l];
    carry();
    auto word = [&](int i) { return (u64)__byte_perm(limb[2 * i], limb[2 * i + 1], 0x5410); };
    const u128 low = wide({word(0) | word(1) << 32, word(2) | word(3) << 32});
    return DRAWN_PRIME ? reduceSigned(low, limb[8]) : reduceShort(low, (u32)limb[8] & 0x7fffffff);
  }
};
#endif
