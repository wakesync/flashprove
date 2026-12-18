// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The number-theoretic transform, from coefficients to values in bit-reversed order.
//
// It works through the bits of the index from the highest down, up to three in a round. Before the round on bits
// b + 2 to b, each run of 2^(b+3) entries holds the polynomial modulo X^(2^(b+3)) - w^8, for a w that depends only on
// the run's number. The round multiplies the run's k-th eighth by w^k and does transforms of length 8 across the
// eighths. A kernel does several rounds, on tiles in shared memory.
#pragma once
#include "machine.h"

struct Twiddles {
  const Fe *table;  // w^k 2^128; a run's w is the product, over the bits i of its number, of the root of order 2^(i+4)
  const Fe *late[3];  // the same for a later pass's rounds at b = 0, 3 and 6, perhaps with only one block's runs

  HD static u32 index(u32 run, int k) { return run + run / 8 * 48 + 8 * (k - 1); }
};

// Called while loading; the table serves lengths up to n.
Twiddles twiddles(Card &c, i64 n);

// Called while loading, for code words of "all" positions in blocks of n. The step writes that block for rows first to
// end - 1, n entries apart. Every block begins with first = 0.
using Encode = std::function<void(int block, int first, int end, Fe *code, cudaStream_t)>;
Encode prepareEncode(Card &c, const std::vector<struct Row> &rows, i64 n, i64 all);
// The same on a coset (cosets.cu), always into this code and for at most so many rows at a time.
Encode prepareOnCoset(Card &c, const std::vector<struct Row> &rows, i64 n, i64 all, int coset, Fe *code, int few);

namespace ntt {

// Small tiles spread a small job over the whole card.
constexpr int SMALL = 9, LARGE = 12;

// A tile is padded by one entry in eight, which keeps every stride clear of bank conflicts.
HD constexpr u32 padded(u32 i) { return i + i / 8; }
HD constexpr int tileBytes(int bits) { return padded(1 << bits) * sizeof(Fe); }
HD constexpr int tileThreads(int bits) { return bits == SMALL ? 64 : 256; }

// In a tile a value is any 128-bit number of the right residue.
__device__ __forceinline__ Fe canonical(Fe a) {
  return a.hi == ~0ull && a.lo >= -WRAP ? Fe{a.lo + WRAP, 0} : a;
}

// Within a round a value is low + top x 2^128 with a small top, so that sums need no reduction.
struct Long {
  Fe low;
  i32 top;
};

__device__ __forceinline__ Long operator+(Long a, Long b) {
  asm("add.cc.u64 %0, %0, %3; addc.cc.u64 %1, %1, %4; addc.s32 %2, %2, %5;"
      : "+l"(a.low.lo), "+l"(a.low.hi), "+r"(a.top) : "l"(b.low.lo), "l"(b.low.hi), "r"(b.top));
  return a;
}
__device__ __forceinline__ Long operator-(Long a, Long b) {
  asm("sub.cc.u64 %0, %0, %3; subc.cc.u64 %1, %1, %4; subc.s32 %2, %2, %5;"
      : "+l"(a.low.lo), "+l"(a.low.hi), "+r"(a.top) : "l"(b.low.lo), "l"(b.low.hi), "r"(b.top));
  return a;
}

// Adds top x (9 x 2^32 - 1) to the two lowest words, without carries. The sign of "changed" is set if a word's
// highest bit changes, as it does whenever a carry is lost.
__device__ __forceinline__ void nudge(Fe &out, Fe x, i32 top, i32 &changed) {
  uint4 w;
  asm("{.reg .u32 a, b; mov.b64 {a,b}, %5; mov.b64 {%2,%3}, %6; sub.u32 %0, a, %7; mad.lo.u32 %1, %7, 9, b;"
      "lop3.b32 %4, %4, a, %0, 0xf6; lop3.b32 %4, %4, b, %1, 0xf6;}"
      : "=r"(w.x), "=r"(w.y), "=r"(w.z), "=r"(w.w), "+r"(changed) : "l"(x.lo), "l"(x.hi), "r"(top));
  memcpy(&out, &w, sizeof w);  // stored whole
}

// Brings x[k] back to 128 bits in out(k), in a whole warp. For random values the quick way fails once in some 2^27.
template <int N, class Out> __device__ __forceinline__ void shorten(const Long *x, Out out) {
  i32 changed = 0;
#pragma unroll
  for (int k = 0; k < N; k++) nudge(out(k), x[k].low, x[k].top, changed);
  if (__all_sync(~0u, changed >= 0)) [[likely]] return;
#pragma unroll
  for (int k = 0; k < N; k++) nudge(out(k), out(k), -x[k].top, changed), out(k) -= fromSigned(x[k].top * -(i64)WRAP);
}

// A zero that is known only at run time, to which carries are added.
static __constant__ u32 hiddenZero;

// Pieces of PTX on 32-bit words. A pair of words is set to a product, adds one, adds one and a carry, or is set
// to one plus a carry and two small words.
#define SET(lo, hi, x, y) "mul.wide.u32 pair," #x "," #y "; mov.b64 {" #lo "," #hi "}, pair;"
#define ADD(lo, hi, x, y) "mad.lo.cc.u32 " #lo "," #x "," #y "," #lo "; madc.hi.cc.u32 " #hi "," #x "," #y "," #hi ";"
#define ADC(lo, hi, x, y) "madc.lo.cc.u32 " #lo "," #x "," #y "," #lo "; madc.hi.cc.u32 " #hi "," #x "," #y "," #hi ";"
#define END(lo, hi, x, y, a, b) "madc.lo.cc.u32 " #lo "," #x "," #y "," #a "; madc.hi.u32 " #hi "," #x "," #y "," #b ";"

// Montgomery's product a w / 2^128, for w below p. As p = 1 mod 2^32, the multiple m p that clears the low half
// is found word by word, and its term 9 m 2^32 is just a fifth row of the long multiplication.
// e and o add up the products that start at even and at odd words; k catches carries.
__device__ __forceinline__ Long montgomery(Fe a, Fe w) {
  Long r;
  asm("{.reg .u32 a<4>, w<4>, e<8>, o<7>, m<4>, k<8>, r<4>, zero; .reg .u64 pair;"
      "mov.b64 {a0,a1}, %3; mov.b64 {a2,a3}, %4; mov.b64 {w0,w1}, %5; mov.b64 {w2,w3}, %6; mov.u32 zero, %7;"
      SET(m0, e1, a0, w0) SET(o1, o2, a0, w1) SET(e2, e3, a0, w2)
      ADD(o1, o2, a1, w0) END(o3, o4, a0, w3, 0, 0)
      ADD(e2, e3, a1, w1) END(e4, e5, a1, w3, 0, 0)
      ADD(o1, o2, m0, 9) ADC(o3, o4, a1, w2) "addc.u32 k5, zero, 0;"
      ADD(o3, o4, a2, w1) "addc.u32 k5, k5, 0;"
      ADD(e2, e3, a2, w0) ADC(e4, e5, a2, w2) "addc.u32 k6, zero, 0;"
      ADD(o3, o4, a3, w0) END(o5, o6, a2, w3, k5, k6)
      "add.cc.u32 m1, e1, o1;" ADC(e2, e3, m1, 9) ADC(e4, e5, a3, w1) "addc.u32 k6, zero, 0;"
      "add.cc.u32 m2, e2, o2;" ADC(o3, o4, m2, 9) ADC(o5, o6, a3, w2) "addc.u32 k7, zero, 0;"
      "add.cc.u32 m3, e3, o3;" ADC(e4, e5, m3, 9) END(e6, e7, a3, w3, k6, k7)
      "add.cc.u32 r0, e4, o4; addc.cc.u32 r1, e5, o5; addc.cc.u32 r2, e6, o6; addc.u32 r3, e7, 0;"
      "sub.cc.u32 r0, r0, m0; subc.cc.u32 r1, r1, m1; subc.cc.u32 r2, r2, m2; subc.cc.u32 r3, r3, m3; subc.u32 %2, 0, 0;"
      "mov.b64 %0, {r0,r1}; mov.b64 %1, {r2,r3};}"
      : "=l"(r.low.lo), "=l"(r.low.hi), "=r"(r.top) : "l"(a.lo), "l"(a.hi), "l"(w.lo), "l"(w.hi), "r"(hiddenZero));
  return r;
}

HD constexpr u128 shifted(u128 x, int bits) {
  for (const u128 p = -(u128)WRAP; bits--;) x += x - (x >= p - x ? p : 0);
  return x;
}

// u^2, (u + u^3) / 2 and (u - u^3) / 2, for the root u of order 8.
constexpr u128 FIXED[3] = {(u128)0xe11213c3b9d3bc32 << 64 | 0x31fe51a77f00740e,
                           (u128)0x7ea5997fc4064854 << 64 | 0x33c23ec04feb43ab,
                           (u128)0xa5e7f1a75aaf8c7f << 64 | 0x52e61643c3d350ff};

// a w for w = FIXED[K]. Word i of a meets w 2^(32 i + 32) mod p, so only one word is left to clear.
template <int K> __device__ __forceinline__ Long timesFixed(Fe a) {
  constexpr u128 w0 = shifted(FIXED[K], 32), w1 = shifted(w0, 32), w2 = shifted(w1, 32), w3 = shifted(w2, 32);
  Long r;
#define EVEN(a, x, y) ADD(e0, e1, a, x) ADC(e2, e3, a, y) "addc.u32 e4, e4, 0;"
#define ODD(a, x, y) ADD(o1, o2, a, x) ADC(o3, o4, a, y) "addc.u32 o5, o5, 0;"
  asm("{.reg .u32 a<4>, w<16>, e<5>, o<6>; .reg .u64 pair; mov.b64 {a0,a1}, %3; mov.b64 {a2,a3}, %4;"
      "mov.b64 {w0,w1}, %5; mov.b64 {w2,w3}, %6; mov.b64 {w4,w5}, %7; mov.b64 {w6,w7}, %8; mov.u32 e4, %13;"
      "mov.b64 {w8,w9}, %9; mov.b64 {w10,w11}, %10; mov.b64 {w12,w13}, %11; mov.b64 {w14,w15}, %12; mov.u32 o5, %13;"
      SET(e0, e1, a0, w0) SET(e2, e3, a0, w2) EVEN(a1, w4, w6) EVEN(a2, w8, w10) EVEN(a3, w12, w14)
      SET(o1, o2, e0, 9) ADD(o1, o2, a0, w1) END(o3, o4, a0, w3, 0, 0) ODD(a1, w5, w7) ODD(a2, w9, w11) ODD(a3, w13, w15)
      "add.cc.u32 o1, o1, e1; addc.cc.u32 o2, o2, e2; addc.cc.u32 o3, o3, e3; addc.cc.u32 o4, o4, e4; addc.u32 o5, o5, 0;"
      "sub.cc.u32 o4, o4, e0; subc.u32 %2, o5, 0; mov.b64 %0, {o1,o2}; mov.b64 %1, {o3,o4};}"
      : "=l"(r.low.lo), "=l"(r.low.hi), "=r"(r.top)
      : "l"(a.lo), "l"(a.hi), "l"((u64)w0), "l"(u64(w0 >> 64)), "l"((u64)w1), "l"(u64(w1 >> 64)),
        "l"((u64)w2), "l"(u64(w2 >> 64)), "l"((u64)w3), "l"(u64(w3 >> 64)), "r"(hiddenZero));
  return r;
}

#undef SET
#undef ADD
#undef ADC
#undef END
#undef EVEN
#undef ODD

// The transform of length 2, 4 or 8. Length 8 is Winograd's, with four products instead of five.
template <int N> __device__ __forceinline__ void shortTransform(Long *x) {
  auto butterfly = [&](int i, int k) {
    Long sum = x[i] + x[k];
    x[k] = x[i] - x[k], x[i] = sum;
  };
  Fe y[4];
  auto keep = [&](int k) -> Fe & { return y[k]; };
  if constexpr (N == 8) {
    butterfly(0, 4), butterfly(1, 5), butterfly(2, 6), butterfly(3, 7), butterfly(0, 2), butterfly(1, 3), butterfly(5, 7);
    const Long factors[4] = {x[3], x[6], x[5], x[7]};
    shorten<4>(factors, keep);
    x[6] = timesFixed<0>(y[1]), x[5] = timesFixed<1>(y[2]), x[7] = timesFixed<2>(y[3]);
    butterfly(5, 7), butterfly(4, 6), butterfly(4, 5), butterfly(6, 7);
  } else if constexpr (N == 4) {
    butterfly(0, 2), butterfly(1, 3);
    shorten<1>(x + 3, keep);
  }
  if constexpr (N >= 4) {
    x[3] = timesFixed<0>(y[0]);
    butterfly(2, 3);
  }
  butterfly(0, 1);
}

// Transforms the tile's bits from b to b + Levels - 1.
template <int Bits, int Levels, bool Early>
__device__ __forceinline__ void round(Fe *tile, int b, u32 above, const Twiddles &w, u32 wanted = 1 << Bits) {
  constexpr int N = 1 << Levels;
  const u32 lastGroup = (wanted - 1) / N | ((1 << b) - 1) | 31;
  auto offset = [&](int k) { return k % 2 * padded(1 << b) + k / 2 % 2 * padded(2 << b) + k / 4 * padded(4 << b); };
  auto table = [&](int b) { return Early || Bits == SMALL || b > 6 ? w.table : w.late[b / 3]; };
  __syncthreads();
#pragma unroll 1
  for (u32 group = threadIdx.x; group <= lastGroup; group += tileThreads(Bits)) {
    u32 run = (above << (Bits - Levels) | group) >> b;
    Fe *first = tile + padded(group + (N - 1) * (group >> b << b));
    Long x[N];
#pragma unroll
    for (int k = 0; k < N; k++) x[k] = {first[offset(k)], 0};
    if (!Early || __any_sync(~0u, run)) {
      auto *powers = (const ulonglong2 *)table(b) + Twiddles::index(run, 1);
#pragma unroll
      for (int k = 1; k < N; k++) {
        ulonglong2 power = __ldg(powers + Twiddles::index(0, k * 8 / N));
        x[k] = montgomery(x[k].low, {power.x, power.y});
      }
    }
    // Late twiddles are many, so ask for those of this thread's next group, in this round or the one after.
    auto prefetch = [&](u32 group, int b) {
      const Fe *powers = table(b) + Twiddles::index((above << (Bits - 3) | group) >> b, 1);
#pragma unroll
      for (int k = 1; k < 8; k++) asm volatile("prefetch.global.L1 [%0];" ::"l"(powers + Twiddles::index(0, k)));
    };
    if (!Early && N == 8) {
      if (group + tileThreads(Bits) <= lastGroup) prefetch(group + tileThreads(Bits), b);
      else if (b >= 3) prefetch(threadIdx.x, b - 3);
    }
    shortTransform<N>(x);
    shorten<N>(x, [&](int k) -> Fe & { return first[offset(k)]; });
  }
}

// The block transforms bits top - 1 down to bottom of its tile's index. "above" is what the index in the whole
// array has above the tile's highest bit. Early says that run 0, whose w is 1, is common enough to look out for.
// Only the tile's first entries may be wanted.
template <int Bits, bool Early>
__device__ __forceinline__ void transform(Fe *tile, int top, int bottom, u32 above, const Twiddles &w, u32 wanted = 1 << Bits) {
  if ((top - bottom) % 3 == 1) round<Bits, 1, Early>(tile, top -= 1, above, w, wanted);
  if ((top - bottom) % 3 == 2) round<Bits, 2, Early>(tile, top -= 2, above, w, wanted);
#pragma unroll 1
  while (top > bottom) round<Bits, 3, Early>(tile, top -= 3, above, w, wanted);
  __syncthreads();
}

}  // namespace ntt
