// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products of bf16 matrices, for any finite values.
//
// Each row of inputs and each output's weights get a *unit* from their length, so a sum counts less than 1.64 of the two
// units' product. It is found down to 2^-POINT of that. Products of bytes give it modulo a few odd numbers, under which
// every power of two has a residue. Its LOW lowest bits come from the few terms that reach them. An input that has a
// still deeper term is left out of both and *listed*, and the reader adds its terms. So are a few inputs that *tower* over
// their row, as in a first token's neurons. The unit then comes from the others.
//
//   Product<NORMED> product(c, rows, inputs, outputs);     // room for the largest product
//   Weights w(c, {Matrix(c, name, inputs, outputs)});      // while loading
//   product.prepare(w), product.multiply(w, x, gain, m);   // in a step; a kernel then reads product.sums(w, 0, x, gain)
#pragma once
#include <optional>

#include "../shared/odd_product.cuh"
#include "../shared/routing.cuh"
#include "cells.cuh"

namespace exact {

using floats::Routing, floats::Visit;

// The moduli for bf16 inputs, for bf16 inputs times bf16 gains, and for the values of squares. Of those, x is the array of
// cells, and that of keys takes the gain's place.
constexpr int PLAIN = 6, NORMED = 7, SQUARED = 8;
template <int MODULI> constexpr int LOW = MODULI == SQUARED ? 32 : 16;  // Faint neurons lie deep.
template <int MODULI> constexpr int POINT = 8 * MODULI - 2 + LOW<MODULI>;
template <int MODULI> constexpr int BYTES = MODULI + LOW<MODULI> / 8;

// A dense matrix as (output, input), or this card's experts as (expert, input, output). The last size is a multiple of 8.
struct Matrix {
  const u16 *p;
  int inputs, outputs, experts;  // no experts if it is dense
  int k, n;                      // all further inputs and outputs are padding
  int first;                     // its first column among the Weights
  int present = 1;               // further experts are padding, and aren't read
  bool lone = false;             // the model has one expert here, and each card a copy

  Matrix() = default;
  Matrix(const u16 *p, int inputs, int outputs, int experts = 0) : p(p), inputs(inputs), outputs(outputs), experts(experts), k(inputs), n(outputs) {}
  Matrix(Card &c, const Json &name, int inputs, int outputs, bool routed = false);
  Matrix lines(int from, int count) const;  // of a dense one
};

// Up to three matrices with the same inputs, side by side. Their units are kept, so they must not change between batches.
struct Weights {
  static constexpr int ALIGN = 64;
  Matrix parts[3];
  int count, k, n, shallow;
  u16 *units;
  bool *measured;

  Weights(Card &c, const std::vector<Matrix> &matrices);
  void measure(Card &c) const;
  DEVICE Matrix at(int column) const { return column >= parts[2].first ? parts[2] : column >= parts[1].first ? parts[1] : parts[0]; }
};

// A row's notes are the count of its listed inputs; twice its unit, plus 1 if some tower; and their numbers.
constexpr int NOTES = 2;

// The sums of one matrix. Padding reads 0.
template <int MODULI> struct Sums {
  static constexpr int WORDS = MODULI == PLAIN ? 2 : 3;
  using Sum = Number<WORDS>;  // under 1.64 x 2^POINT in size

  const u8 *residues;  // a row has "pitch" bytes for each modulus, and then the low bits
  const u16 *notes, *units, *x, *gain, *turned;
  const u32 *choice;  // null if the matrix is dense or lone
  const u16 *const *experts;
  Matrix w;
  u32 pitch;
  IF_HYBRID(u32 noted, picks;)  // So many rows share a row of x.

  // Columns j to j + 3, with j a multiple of 4. Bit v of the result says that sum v is wrong, and needs addWhole.
  DEVICE u32 load(u32 row, int j, Sum (&out)[4]) const {
    const int count = unlisted(row, j, out);
    if (!count || count > FEW) return count ? 15 : 0;
    const u16 *list = notesOf(row) + NOTES, *column = weightsOf(row) + j;
    auto weights = [&](int i) { return __ldg((const uint2 *)(column + list[min(i, count - 1)] * stride())); };
    u32 lacking = 0;
    uint2 next = weights(0);
#pragma unroll 1
    for (int i = 0; i < count; i++) {
      const uint2 four = next;
      next = weights(i + 1);
      const Number<1> a = input(row, list[i]);
      UNROLL for (int v = 0; v < 4; v++) {
        const auto term = termOf(a, half(four, v));
        const auto m = wholeOf(term);
        const int up = term.e - out[v].e, down = min(max(-up, 0), 8 * int(sizeof m) - 1);
        out[v].m = out[v].m + (wordsOf<WORDS>(m >> down) << max(up, 0));
        lacking |= (m >> down << down != m) << v;
      }
    }
    return lacking;
  }

  // What a warp will load, if it has 128 neighbouring columns.
  DEVICE void prefetch(u32 row, int j) const {
    const u32 lane = j / 4 % 32, column = w.first + (j & -128), at = lane < MODULI ? lane * pitch + column : MODULI * pitch + LOW<MODULI> / 8 * column + (lane - MODULI) * 128;
    if (lane < BYTES<MODULI> && (j | 127) < w.n) asm("prefetch.global.L2 [%0];" ::"l"(residues + u64(row * BYTES<MODULI>) * pitch + at));
  }

  // Adds any one sum times a factor, slowly. Limb l counts 2^(LEAST + BITS l).
  __device__ __noinline__ void addWhole(Long &total, u32 row, int j, Number<1> factor = {{{1}}, 0}) const {
    constexpr int LEAST = -133 * WORDS, BITS = MODULI == SQUARED ? 16 : 24, LIMBS = 254 * WORDS / BITS + 1, AHEAD = 8;
    Sum four[4];
    const int count = (u16)unlisted(row, j & -4, four), m = factor.m.w[0];
    total.add(Sum{four[j % 4].m, four[j % 4].e + factor.e}, m);
    if (!count) return;
    const u16 *list = notesOf(row) + NOTES, *column = weightsOf(row) + j;
    i64 limbs[LIMBS] = {};
    for (int first = 0; first < count; first += AHEAD) {
      Term terms[AHEAD];
      UNROLL for (int i = 0; i < AHEAD; i++) {
        const u32 k = __ldg(list + min(first + i, count - 1));
        terms[i] = termOf(input(row, k), __ldg(column + k * stride()));
      }
      UNROLL for (int i = 0; i < AHEAD; i++) {
        if (const u32 place = terms[i].e - LEAST; first + i < count) limbs[place / BITS] += (i64)wholeOf(terms[i]) * (1 << place % BITS);
      }
    }
#pragma unroll 1
    for (int l = 0; l < LIMBS; l++) total.add(numberOf<2>(limbs[l], LEAST + BITS * l + factor.e), m);
  }

  static DEVICE Number<1> times(Number<1> a, u32 bits) { return {{{a.m.w[0] * fromBf16(bits).m.w[0]}}, a.e + fromBf16(bits).e}; }

 private:
  static constexpr int FEW = 24;
  using Term = Number<1 + (MODULI == SQUARED)>;

  static DEVICE Term termOf(Number<1> a, u32 bits) {
    if constexpr (MODULI == SQUARED) {
      return numberOf<2>(i64(wholeOf(a)) * wholeOf(fromBf16(bits)), a.e + fromBf16(bits).e);
    } else {
      return times(a, bits);
    }
  }
  static DEVICE i32 wholeOf(Number<1> x) { return x.m.w[0]; }
  static DEVICE i64 wholeOf(Number<2> x) { return (u64)x.m.w[1] << 32 | x.m.w[0]; }

  static DEVICE u32 half(uint2 four, int v) { return u16((v < 2 ? four.x : four.y) >> v % 2 * 16); }
#ifdef HYBRID
  DEVICE const u16 *notesOf(u32 row) const { return notes + (u64)row * noted; }
#else
  DEVICE const u16 *notesOf(u32 row) const { return notes + (u64)row * u32(NOTES + w.inputs); }
#endif
  DEVICE Number<1> input(u32 row, int k) const {
    const i64 at = i64(row IF_HYBRID(/ picks)) * w.inputs + k;
    if (MODULI == SQUARED) return squareOf({__ldg((const u8 *)gain + at), __ldg(x + at)});
    const Number<1> a = fromBf16(__ldg(x + at));
    return MODULI == NORMED ? times(a, __ldg(gain + k)) : a;
  }
  DEVICE u32 stride() const { return w.experts ? w.outputs : pitch; }
  DEVICE const u16 *weightsOf(u32 row) const { return choice ? experts[choice[row]] : turned; }

  // Four sums without the listed inputs, and the count of those, plus 2^16 if some tower.
  DEVICE int unlisted(u32 row, int j, Sum (&out)[4]) const {
    UNROLL for (int v = 0; v < 4; v++) out[v] = numberOf<WORDS>(0, -400);
    if (j >= w.n) return 0;
    const u8 *in = residues + u64(row * BYTES<MODULI>) * pitch + u32(w.first + j);
    u32 r[8] = {};
    UNROLL for (int i = 0; i < MODULI; i++) r[i] = __ldcs((const u32 *)(in + i * pitch));
    const auto low = __ldcs((const std::conditional_t<MODULI == SQUARED, uint4, uint2> *)(in + (MODULI * pitch + (LOW<MODULI> / 8 - 1) * (w.first + j))));
    const uint2 unit = __ldg((const uint2 *)(units + ((choice ? __ldg(choice + row) * pitch : 0) + w.first + j)));
    const u32 head = __ldg((const u32 *)notesOf(row));
    UNROLL for (int v = 0; v < 4; v++) out[v] = {join(r, v, half(low, v)), ((i32)head >> 17) + int(half(unit, v)) - 134 - POINT<MODULI>};
    return head & 0x1ffff;
  }

  static DEVICE u32 half(uint4 four, int v) { return v & 2 ? (v & 1 ? four.w : four.z) : v & 1 ? four.y : four.x; }

  static DEVICE Words<WORDS> join(const u32 (&r)[8], int v, u32 low) {
    constexpr u64 ALL = bf16::moduliProduct(MODULI);
    constexpr u32 ODD = u32(ALL), STEP = 1 - ODD * ODD, FOURTH = STEP * STEP * STEP * STEP, INVERSE = ODD * (1 + STEP) * (1 + STEP * STEP) * (1 + FOURTH) * (1 + FOURTH * FOURTH);
    std::conditional_t<MODULI == SQUARED, u128, u64> sum = 0;
    floats::unrolled<(MODULI + 1) / 2>([&](auto pair) {
      constexpr u32 I = 2 * decltype(pair)::value, p = bf16::modulus(I), q = I + 1 < MODULI ? bf16::modulus(I + 1) : 1;
      const u32 both = __byte_perm(r[I], r[I + 1], v < 2 ? 0x5140 : 0x7362);
      sum += decltype(sum)(ALL / (p * q)) * (v % 2 ? __dp2a_hi(q | p << 16, both, 0u) : __dp2a_lo(q | p << 16, both, 0u));
    });
    const int multiple = int((low - (u32)sum) * (INVERSE << (32 - LOW<MODULI>))) >> (32 - LOW<MODULI>);
    if (MODULI == SQUARED) return wordsOf<WORDS>(sum + i128(multiple) * ALL);
    const i64 lower = sum + (i64)multiple * (i32)ALL, upper = (lower >> 32) + (i64)multiple * i32((ALL + 0x80000000) >> 32);
    return Words<3>{{u32(lower), u32(upper), u32(upper >> 32)}}.resized<WORDS>();
  }
};

// For each input, its deepest weights in order.
struct Index {
  u8 *deepest;
  u16 *counts;
  i32 *items;
};

// Memory follows these sizes and not the live ones. "outputs" counts each matrix rounded up to ALIGN, and is at most 49,152.
template <int MODULI> class Product {
  Card &c;
  i64 rows, inputs, outputs;
  const uint4 *table;
  u8 *residues;
  u16 *notes, *allUnits = nullptr;
  struct Desk {
    u8 *left, *right, **places;
    u16 *turned;
    Index index;
  } desk;
  std::optional<Routing> routing;
  const u32 *choice = nullptr;
  int picks = 1;

  void prepare(const Desk &d, Weights w, bool copied) const;
  template <class Rows> void take(const Desk &d, const Weights &w, Rows rows, const u16 *gain, int m) const;

 public:
  Product(Card &c, int rows, int inputs, int outputs, bool onlyRouted = false);
  void prepare(const Weights &w) const;
  void multiply(const Weights &w, const u16 *x, const u16 *gain, int rows) const;  // PLAIN ignores the gain
  Sums<MODULI> sums(const Weights &w, int part, const u16 *x, const u16 *gain, i64 first = 0) const;
  void keepApart();  // gives a copy its own room for sums

  // Every token through its expert. The first is for loading, and the second is a step of all cards. Readers of these
  // sums reach the other cards' weights, so a barrier must follow them.
  void routeBy(const Json &choice);
  void route(const Weights &w, const u16 *x, const u16 *gain, i64 first = 0) const;
  // With a row for each of a token's picks, from the list's entry "first" on. They may share their token's row of x.
  void routeBy(const Json &choice, int experts, int picks, int live, bool shared);
};

}  // namespace exact
