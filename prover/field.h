// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Arithmetic modulo p = 2^128 - 9 * 2^32 + 1, on the host and on the card.
//
// A source that defines MOD_Q before its includes gets the same names modulo the drawn prime (prime.h). Some sources
// are compiled both ways (TWICE in the Makefile), so the types and functions that they export are marked PER_FIELD.
#pragma once
#include <cstdint>

using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using i8 = int8_t;
using i16 = int16_t;
using i32 = int32_t;
using i64 = int64_t;
using u128 = unsigned __int128;
using i128 = __int128;

#ifdef __CUDACC__
#define HD __host__ __device__ __forceinline__
#else
#define HD inline
#endif

constexpr u64 WRAP = (9ull << 32) - 1;  // 2^128 mod p

// An element, always below p. Fe{} is 0 and Fe{5} is 5.
struct alignas(16) Fe {
  u64 lo, hi;

  Fe() = default;
  HD constexpr Fe(u64 lo, u64 hi = 0) : lo(lo), hi(hi) {}
};

HD u128 wide(Fe a) { return (u128)a.hi << 64 | a.lo; }
HD Fe narrow(u128 x) { return {(u64)x, (u64)(x >> 64)}; }  // x is below p
HD bool operator==(Fe a, Fe b) { return a.lo == b.lo && a.hi == b.hi; }
HD bool operator!=(Fe a, Fe b) { return !(a == b); }

#ifdef MOD_Q
#define FIELD modq
#define PER_FIELD __attribute__((abi_tag("modq")))
#elif defined MOD_G
// Or they are those of the field G.
#include "chain/g127.h"
#define FIELD modg
#define PER_FIELD __attribute__((abi_tag("modg")))
#else
#define FIELD modp
#define PER_FIELD
#endif

inline namespace FIELD {

#define HALVES(how, x) how((x).lo), how((x).hi)  // as operands of asm
#define THREE(how, x) how((x)[0]), how((x)[1]), how((x)[2])

#ifdef MOD_Q
constexpr bool DRAWN_PRIME = true;
#include "prime.h"
#elif defined MOD_G
constexpr bool DRAWN_PRIME = false;
#include "chain/g127_field.h"
#else
constexpr bool DRAWN_PRIME = false;
HD constexpr u128 fieldSize() { return -(u128)WRAP; }
HD Fe fromSigned(i128 x) { return narrow((u128)x - (WRAP & -(u64)(x < 0))); }
HD i128 toSigned(Fe a) { return (i128)(wide(a) + (WRAP & -(a.hi >> 63))); }  // for sizes under 2^126

HD Fe operator-(Fe a, Fe b) {
  Fe difference;
#ifndef __CUDA_ARCH__
  difference = narrow(wide(a) - wide(b) - (WRAP & -(u64)(wide(a) < wide(b))));
#else
  asm("{.reg .u64 l, h, m; sub.cc.u64 l, %2, %4; subc.cc.u64 h, %3, %5; subc.u64 m, 0, 0;"
      "and.b64 m, m, 0x8ffffffff; sub.cc.u64 %0, l, m; subc.u64 %1, h, 0;}"
      : HALVES("=l", difference) : HALVES("l", a), HALVES("l", b));
#endif
  return difference;
}
HD Fe operator+(Fe a, Fe b) { return a - narrow(-(u128)WRAP - wide(b)); }

// (low + top * 2^128) mod p, for top below 2^60. Adding (top + 1) * WRAP overflows just when p must come off.
HD Fe reduceShort(u128 low, u64 top) {
#ifdef __CUDA_ARCH__
  Fe r;
  asm("{.reg .u32 l<4>, t<2>, n<2>, m<2>;"
      "mov.b64 {l0,l1}, %2; mov.b64 {l2,l3}, %3; mov.b64 {t0,t1}, %4; mov.b64 {n0,n1}, %5;"
      "sub.cc.u32 t0, 0, t0; subc.cc.u32 n0, n0, t1; subc.u32 n1, n1, 0;"
      "add.cc.u32 l0, l0, t0; addc.cc.u32 l1, l1, n0; addc.cc.u32 l2, l2, n1; addc.cc.u32 l3, l3, 0;"
      "addc.u32 m0, -1, 0; and.b32 m1, m0, 8;"
      "sub.cc.u32 l0, l0, m0; subc.cc.u32 l1, l1, m1; subc.cc.u32 l2, l2, 0; subc.u32 l3, l3, 0;"
      "mov.b64 %0, {l0,l1}; mov.b64 %1, {l2,l3};}"
      : "=l"(r.lo), "=l"(r.hi) : "l"((u64)low), "l"((u64)(low >> 64)), "l"(top + 1), "l"(9 * (top + 1)));
  return r;
#else
  u128 more = (u128)(top + 1) * WRAP, sum = low + more;
  return narrow(sum - (WRAP & -(u64)(sum >= more)));
#endif
}

// The same for a top of either sign, under 2^58 in size.
HD Fe reduceSigned(u128 low, i64 top) { return reduceShort(low, 0) + fromSigned((i128)top * (i64)WRAP); }
HD Fe signedScale(Fe scale) { return scale; }

// (low + high * 2^128 + top * 2^256) mod p, for top up to 2^24.
HD Fe reduce(u128 low, u128 high, u32 top = 0) {
#ifdef __CUDA_ARCH__
  Fe r;
  u64 rest;
  asm("{.reg .u32 l<6>, h<4>, n<5>;"  // n = 9 h, then l += 2^32 n - h
      "mov.b64 {l0,l1}, %3; mov.b64 {l2,l3}, %4; mov.b64 {h0,h1}, %5; mov.b64 {h2,h3}, %6;"
      "shl.b32 n0, h0, 3; shf.l.wrap.b32 n1, h0, h1, 3; shf.l.wrap.b32 n2, h1, h2, 3;"
      "shf.l.wrap.b32 n3, h2, h3, 3; shf.l.wrap.b32 n4, h3, %7, 3;"
      "add.cc.u32 n0, n0, h0; addc.cc.u32 n1, n1, h1; addc.cc.u32 n2, n2, h2; addc.cc.u32 n3, n3, h3; addc.u32 n4, n4, %7;"
      "add.cc.u32 l1, l1, n0; addc.cc.u32 l2, l2, n1; addc.cc.u32 l3, l3, n2; addc.cc.u32 l4, n3, 0; addc.u32 l5, n4, 0;"
      "sub.cc.u32 l0, l0, h0; subc.cc.u32 l1, l1, h1; subc.cc.u32 l2, l2, h2; subc.cc.u32 l3, l3, h3;"
      "subc.cc.u32 l4, l4, %7; subc.u32 l5, l5, 0;"
      "mov.b64 %0, {l0,l1}; mov.b64 %1, {l2,l3}; mov.b64 %2, {l4,l5};}"
      : "=l"(r.lo), "=l"(r.hi), "=l"(rest)
      : "l"((u64)low), "l"((u64)(low >> 64)), "l"((u64)high), "l"((u64)(high >> 64)), "r"(top));
  return reduceShort(wide(r), rest);
#else
  u128 a = (u128)(u64)high * WRAP + (u64)low;
  u128 b = (u128)(u64)(high >> 64) * WRAP + (u64)(low >> 64) + (u64)(a >> 64);
  return reduceShort(b << 64 | (u64)a, (u64)(b >> 64) + top * WRAP);
#endif
}
#endif

// One wide multiply-add that sets the carry. With madc it also takes the carry in.
#define MAD(op, lo, hi, x, y) #op ".lo.cc.u32 " #lo "," #x "," #y "," #lo "; madc.hi.cc.u32 " #hi "," #x "," #y "," #hi ";"

// A sum of up to 2^28 products of a 128-bit number and a word. A product costs 4 wide multiply-adds.
struct WordAcc {  // Even and odd words add up apart, as in sppark's mont_t.cuh.
  u64 even[2] = {}, odd[2] = {};  // even[i] counts 2^(64 i), odd[i] counts 2^(64 i + 32)
  u32 carry[2] = {};              // carry[i] counts 2^(128 + 32 i)

#ifdef __CUDACC__
  __device__ __forceinline__ void add(Fe a, u32 b) {
    asm("{.reg .u32 a<4>, e<4>, o<4>; mov.b64 {a0,a1}, %6; mov.b64 {a2,a3}, %7;"
        "mov.b64 {e0,e1}, %0; mov.b64 {e2,e3}, %1; mov.b64 {o0,o1}, %2; mov.b64 {o2,o3}, %3; .reg .u32 b; mov.u32 b, %8;"
        MAD(mad, e0, e1, a0, b) MAD(madc, e2, e3, a2, b) "addc.u32 %4, %4, 0;"
        MAD(mad, o0, o1, a1, b) MAD(madc, o2, o3, a3, b) "addc.u32 %5, %5, 0;"
        "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {o0,o1}; mov.b64 %3, {o2,o3};}"
        : "+l"(even[0]), "+l"(even[1]), "+l"(odd[0]), "+l"(odd[1]), "+r"(carry[0]), "+r"(carry[1])
        : "l"(a.lo), "l"(a.hi), "r"(b));
  }

  __device__ __forceinline__ Fe value() const {
    Fe low;
    u64 top;
    asm("{.reg .u32 e<6>, o<4>; mov.b64 {e0,e1}, %3; mov.b64 {e2,e3}, %4; mov.b64 {o0,o1}, %5; mov.b64 {o2,o3}, %6;"
        "add.cc.u32 e1, e1, o0; addc.cc.u32 e2, e2, o1; addc.cc.u32 e3, e3, o2; addc.cc.u32 e4, %7, o3; addc.u32 e5, %8, 0;"
        "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {e4,e5};}"
        : "=l"(low.lo), "=l"(low.hi), "=l"(top)
        : "l"(even[0]), "l"(even[1]), "l"(odd[0]), "l"(odd[1]), "r"(carry[0]), "r"(carry[1]));
    return reduceShort(wide(low), top);
  }
#endif
};

#ifdef MOD_Q
// (low + high * 2^128 + top * 2^256) mod q. The top is one word, or left out.
template <class... Top> HD Fe reduce(u128 low, u128 high, Top... top) {
  const u32 words[] = {u32(high >> 32), u32(high >> 64), u32(high >> 96), u32(top)...};
#ifdef __CUDA_ARCH__
  WordAcc sum{{u64(low), u64(low >> 64)}, {0, u64(high) << 32}, {0, 0}};
#pragma unroll
  for (u32 i = 0; i < 3 + sizeof...(top); i++) sum.add(prime().words[i], words[i]);
  return sum.value();
#else
  u128 a = u64(low), b = (u128)u32(high) << 64 | low >> 64;
  for (u32 i = 0; i < 3 + sizeof...(top); i++) a += (u128)prime().words[i].lo * words[i], b += (u128)prime().words[i].hi * words[i];
  b += a >> 64;
  return reduceShort(b << 64 | (u64)a, b >> 64);
#endif
}
#endif

#ifndef MOD_G
// A sum of up to 2^24 products, reduced once at the end. A product costs 16 wide multiply-adds.
// The factors may be any 128-bit numbers.
struct Acc {
  u64 even[4] = {}, odd[3] = {};  // even[i] counts 2^(64 i), odd[i] counts 2^(64 i + 32)
  u32 carry[4] = {};              // carry[i] counts 2^(160 + 32 i)

  HD void add(Fe a, Fe b) {
#ifdef __CUDA_ARCH__
    asm("{.reg .u32 a<4>, b<4>, e<8>, o<6>;"
        "mov.b64 {a0,a1}, %11; mov.b64 {a2,a3}, %12; mov.b64 {b0,b1}, %13; mov.b64 {b2,b3}, %14;"
        "mov.b64 {e0,e1}, %0; mov.b64 {e2,e3}, %1; mov.b64 {e4,e5}, %2; mov.b64 {e6,e7}, %3;"
        "mov.b64 {o0,o1}, %4; mov.b64 {o2,o3}, %5; mov.b64 {o4,o5}, %6;"
        MAD(mad, e0, e1, a0, b0) MAD(madc, e2, e3, a0, b2) MAD(madc, e4, e5, a1, b3) MAD(madc, e6, e7, a3, b3) "addc.u32 %10, %10, 0;"
        MAD(mad, e2, e3, a1, b1) MAD(madc, e4, e5, a2, b2) "addc.u32 %8, %8, 0;"
        MAD(mad, e2, e3, a2, b0) MAD(madc, e4, e5, a3, b1) "addc.u32 %8, %8, 0;"
        MAD(mad, o0, o1, a0, b1) MAD(madc, o2, o3, a0, b3) MAD(madc, o4, o5, a2, b3) "addc.u32 %9, %9, 0;"
        MAD(mad, o0, o1, a1, b0) MAD(madc, o2, o3, a1, b2) MAD(madc, o4, o5, a3, b2) "addc.u32 %9, %9, 0;"
        MAD(mad, o2, o3, a2, b1) "addc.u32 %7, %7, 0;"
        MAD(mad, o2, o3, a3, b0) "addc.u32 %7, %7, 0;"
        "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {e4,e5}; mov.b64 %3, {e6,e7};"
        "mov.b64 %4, {o0,o1}; mov.b64 %5, {o2,o3}; mov.b64 %6, {o4,o5};}"
        : THREE("+l", even), "+l"(even[3]), THREE("+l", odd), THREE("+r", carry), "+r"(carry[3]) : HALVES("l", a), HALVES("l", b));
#else
    u128 ll = (u128)a.lo * b.lo, lh = (u128)a.lo * b.hi, hl = (u128)a.hi * b.lo, hh = (u128)a.hi * b.hi;
    u128 t = ll + even[0];
    even[0] = t, t = (t >> 64) + even[1] + (u64)lh + (u64)hl;
    even[1] = t, t = (t >> 64) + even[2] + (lh >> 64) + (hl >> 64) + (u64)hh;
    even[2] = t, t = (t >> 64) + even[3] + (hh >> 64);
    even[3] = t, carry[3] += t >> 64;
#endif
  }

  HD Fe value() const {
#ifdef __CUDA_ARCH__
    Fe low, high;
    u32 top;
    asm("{.reg .u32 e<9>, o<6>;"
        "mov.b64 {e0,e1}, %5; mov.b64 {e2,e3}, %6; mov.b64 {e4,e5}, %7; mov.b64 {e6,e7}, %8;"
        "mov.b64 {o0,o1}, %9; mov.b64 {o2,o3}, %10; mov.b64 {o4,o5}, %11;"
        "add.cc.u32 e1, e1, o0; addc.cc.u32 e2, e2, o1; addc.cc.u32 e3, e3, o2; addc.cc.u32 e4, e4, o3;"
        "addc.cc.u32 e5, e5, o4; addc.cc.u32 e6, e6, o5; addc.cc.u32 e7, e7, 0; addc.u32 e8, %15, 0;"
        "add.cc.u32 e5, e5, %12; addc.cc.u32 e6, e6, %13; addc.cc.u32 e7, e7, %14; addc.u32 %4, e8, 0;"
        "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {e4,e5}; mov.b64 %3, {e6,e7};}"
        : "=l"(low.lo), "=l"(low.hi), "=l"(high.lo), "=l"(high.hi), "=r"(top)
        : "l"(even[0]), "l"(even[1]), "l"(even[2]), "l"(even[3]), "l"(odd[0]), "l"(odd[1]), "l"(odd[2]),
          "r"(carry[0]), "r"(carry[1]), "r"(carry[2]), "r"(carry[3]));
    return reduce(wide(low), wide(high), top);
#else
    return reduce(wide({even[0], even[1]}), wide({even[2], even[3]}), carry[3]);
#endif
  }
};

// a * b + c, for the price of the product.
HD Fe mulAdd(Fe a, Fe b, Fe c) {
#ifdef __CUDA_ARCH__
  Fe low, high;
  asm("{.reg .u32 a<4>, b<4>, e<8>, o<7>;"
      "mov.b64 {a0,a1}, %4; mov.b64 {a2,a3}, %5; mov.b64 {b0,b1}, %6; mov.b64 {b2,b3}, %7;"
      "mov.b64 {e0,e1}, %8; mov.b64 {e2,e3}, %9; mov.u32 e5, 0; mov.u32 e7, 0; mov.u32 o5, 0;"
      "{.reg .u64 t; mul.wide.u32 t, a1, b0; mov.b64 {o0,o1}, t; mul.wide.u32 t, a3, b0; mov.b64 {o2,o3}, t;}"
      MAD(mad, e0, e1, a0, b0) MAD(madc, e2, e3, a2, b0) "addc.u32 e4, 0, 0;"
      MAD(mad, o0, o1, a0, b1) MAD(madc, o2, o3, a2, b1) "addc.u32 o4, 0, 0;"
      MAD(mad, e2, e3, a1, b1) MAD(madc, e4, e5, a3, b1)
      MAD(mad, e2, e3, a0, b2) MAD(madc, e4, e5, a2, b2) "addc.u32 e6, 0, 0;"
      MAD(mad, o2, o3, a1, b2) MAD(madc, o4, o5, a3, b2)
      MAD(mad, o2, o3, a0, b3) MAD(madc, o4, o5, a2, b3) "addc.u32 o6, 0, 0;"
      MAD(mad, e4, e5, a1, b3) MAD(madc, e6, e7, a3, b3)
      "add.cc.u32 e1, e1, o0; addc.cc.u32 e2, e2, o1; addc.cc.u32 e3, e3, o2; addc.cc.u32 e4, e4, o3;"
      "addc.cc.u32 e5, e5, o4; addc.cc.u32 e6, e6, o5; addc.u32 e7, e7, o6;"
      "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {e4,e5}; mov.b64 %3, {e6,e7};}"
      : HALVES("=l", low), HALVES("=l", high) : HALVES("l", a), HALVES("l", b), HALVES("l", c));
  return reduce(wide(low), wide(high));
#else
  Acc sum;
  sum.even[0] = c.lo, sum.even[1] = c.hi;
  sum.add(a, b);
  return sum.value();
#endif
}
#endif
#undef MAD

HD Fe operator-(Fe a) { return Fe{} - a; }
HD Fe operator*(Fe a, Fe b) { return mulAdd(a, b, Fe{}); }
HD Fe &operator+=(Fe &a, Fe b) { return a = a + b; }
HD Fe &operator-=(Fe &a, Fe b) { return a = a - b; }
HD Fe &operator*=(Fe &a, Fe b) { return a = a * b; }

HD Fe power(Fe a, u128 e) {
  Fe r{1, 0};
  for (; e; e >>= 1, a *= a)
    if (e & 1) r *= a;
  return r;
}
HD Fe inverse(Fe a) { return power(a, fieldSize() - 2); }
HD Fe rootOfUnity(u64 n) { return power(Fe{3, 0}, (fieldSize() - 1) / n); }

#ifdef __CUDACC__
__device__ __forceinline__ Fe shuffleXor(Fe a, int mask) {
  return {__shfl_xor_sync(~0u, a.lo, mask), __shfl_xor_sync(~0u, a.hi, mask)};
}

// The total over a full warp, in every lane.
__device__ __forceinline__ Fe warpSum(Fe a) {
  for (int mask = 16; mask; mask >>= 1) a += shuffleXor(a, mask);
  return a;
}

// The total over a one-dimensional block of full warps, in every thread.
__device__ __forceinline__ Fe blockSum(Fe a) {
  __shared__ Fe warps[32];
  a = warpSum(a);
  __syncthreads();
  if (threadIdx.x % 32 == 0) warps[threadIdx.x / 32] = a;
  __syncthreads();
  return warpSum(threadIdx.x % 32 < blockDim.x / 32 ? warps[threadIdx.x % 32] : Fe{});
}

// Written so, it stays one instruction.
__device__ __forceinline__ void addProduct(i64 &to, i32 a, i32 b) {
  asm("{.reg .s32 l, h; mov.b64 {l, h}, %0; mad.lo.cc.s32 l, %1, %2, l; madc.hi.s32 h, %1, %2, h; mov.b64 %0, {l, h};}"
      : "+l"(to) : "r"(a), "r"(b));
}
#endif

}  // namespace FIELD
