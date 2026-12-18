// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Unreduced sums of up to 2^24 terms. They need fewer registers than Acc.
#pragma once
#include "field.h"

namespace {

#define DEVICE __device__ __forceinline__
#define UNROLL _Pragma("unroll")

#define LIMBS(x, lo, hi) "mov.b64 {" #x "0," #x "1}," #lo "; mov.b64 {" #x "2," #x "3}," #hi ";"
#define MUL(lo, hi, x, y) "mul.wide.u32 w," #x "," #y "; mov.b64 {" #lo "," #hi "}, w;"
#define MAD(op, lo, hi, x, y) #op ".lo.cc.u32 " #lo "," #x "," #y "," #lo "; madc.hi.cc.u32 " #hi "," #x "," #y "," #hi ";"

struct Sum {
  Fe low{};
  u32 top = 0;

  DEVICE void add(Fe a) {
    asm("add.cc.u64 %0, %0, %3; addc.cc.u64 %1, %1, %4; addc.u32 %2, %2, 0;" : "+l"(low.lo), "+l"(low.hi), "+r"(top) : "l"(a.lo), "l"(a.hi));
  }
  DEVICE Fe value() const {
    Sum s{low, ~0u};
    s.add({(top + 1) * WRAP});  // overflows just when p must come off
    return narrow(wide(s.low) - ((u64)(s.top & WRAP >> 32) << 32 | s.top));
  }
};

// A factor times 1, 2^32, 2^64 and 2^96, which keeps its products short.
struct Shifted {
  Fe by[4];
};
HD Shifted shifted(Fe a) {
  Shifted s{{a}};
  for (int i = 1; i < 4; i++) s.by[i] = reduceShort(wide(s.by[i - 1]) << 32, s.by[i - 1].hi >> 32);
  return s;
}

struct ProductSum {
  Sum even, odd;  // odd counts 2^32

  DEVICE static void add(Sum &s, u32 x, u32 y0, u32 y1) {
    asm("{.reg .u32 s<4>;" LIMBS(s, %0, %1) MAD(mad, s0, s1, %3, %4) MAD(madc, s2, s3, %3, %5)
        "addc.u32 %2, %2, 0; mov.b64 %0, {s0,s1}; mov.b64 %1, {s2,s3};}"
        : "+l"(s.low.lo), "+l"(s.low.hi), "+r"(s.top) : "r"(x), "r"(y0), "r"(y1));
  }
  DEVICE void add(u32 x, Fe b) { add(even, x, b.lo, b.hi), add(odd, x, b.lo >> 32, b.hi >> 32); }
  DEVICE void add(Fe a, const Shifted &b) {
    UNROLL for (int i = 0; i < 4; i++) add(wide(a) >> 32 * i, b.by[i]);
  }
  DEVICE Fe value() const {
    Sum s = even;
    s.add(narrow(wide(odd.low) << 32));
    return reduceShort(wide(s.low), ((u64)odd.top << 32 | odd.low.hi >> 32) + s.top);
  }
};

struct SquareSum {
  Fe low{}, high{};
  u32 top = 0;

  DEVICE void add(Fe a) {
    asm("{.reg .u32 a<4>, e<6>, t<8>; .reg .u64 w;" LIMBS(a, %5, %6) "mov.u32 t0, 0; mov.u32 t5, 0; mov.u32 t6, 0;"
        // the products of two different limbs
        MUL(t1, t2, a0, a1) MUL(t3, t4, a0, a3) MAD(mad, t3, t4, a1, a2) MAD(madc, t5, t6, a2, a3) MUL(e2, e3, a0, a2) MUL(e4, e5, a1, a3)
        "add.cc.u32 t2, t2, e2; addc.cc.u32 t3, t3, e3; addc.cc.u32 t4, t4, e4; addc.cc.u32 t5, t5, e5; addc.u32 t6, t6, 0;"
        // doubled
        "shr.u32 t7, t6, 31; shf.l.wrap.b32 t6, t5, t6, 1; shf.l.wrap.b32 t5, t4, t5, 1; shf.l.wrap.b32 t4, t3, t4, 1;"
        "shf.l.wrap.b32 t3, t2, t3, 1; shf.l.wrap.b32 t2, t1, t2, 1; shl.b32 t1, t1, 1;"
        // with the limbs' squares
        MAD(mad, t0, t1, a0, a0) MAD(madc, t2, t3, a1, a1) MAD(madc, t4, t5, a2, a2) MAD(madc, t6, t7, a3, a3)
        "mov.b64 w, {t0,t1}; add.cc.u64 %0, %0, w; mov.b64 w, {t2,t3}; addc.cc.u64 %1, %1, w;"
        "mov.b64 w, {t4,t5}; addc.cc.u64 %2, %2, w; mov.b64 w, {t6,t7}; addc.cc.u64 %3, %3, w; addc.u32 %4, %4, 0;}"
        : HALVES("+l", low), HALVES("+l", high), "+r"(top) : HALVES("l", a));
  }
  DEVICE Fe value() const { return reduce(wide(low), wide(high), top); }
};

struct LongSum : SquareSum {
  DEVICE void add(Fe a, Fe b) {
    asm("{.reg .u32 a<4>, b<4>, e<8>, o<7>, c; .reg .u64 w;" LIMBS(a, %5, %6) LIMBS(b, %7, %8) LIMBS(e, %0, %1) "mov.b64 {e4,e5}, %2; mov.b64 {e6,e7}, %3;"
        MAD(mad, e2, e3, a1, b1) MAD(madc, e4, e5, a2, b2) "addc.u32 o5, 0, 0;" MAD(mad, e2, e3, a2, b0) MAD(madc, e4, e5, a3, b1) "addc.u32 o5, o5, 0;"
        MUL(o0, o1, a0, b1) MUL(o2, o3, a2, b1) MAD(mad, o2, o3, a3, b0) "addc.u32 o4, 0, 0;"
        MAD(mad, o2, o3, a0, b3) MAD(madc, o4, o5, a2, b3) "addc.u32 o6, 0, 0;"
        MAD(mad, o0, o1, a1, b0) MAD(madc, o2, o3, a1, b2) MAD(madc, o4, o5, a3, b2) "addc.u32 o6, o6, 0;"
        "add.cc.u32 e1, e1, o0; addc.cc.u32 e2, e2, o1; addc.cc.u32 e3, e3, o2; addc.cc.u32 e4, e4, o3;"
        "addc.cc.u32 e5, e5, o4; addc.cc.u32 e6, e6, o5; addc.cc.u32 e7, e7, o6; addc.u32 %4, %4, 0;"
        MAD(mad, e0, e1, a0, b0) MAD(madc, e2, e3, a0, b2) MAD(madc, e4, e5, a1, b3) MAD(madc, e6, e7, a3, b3) "addc.u32 %4, %4, 0;"
        "mov.b64 %0, {e0,e1}; mov.b64 %1, {e2,e3}; mov.b64 %2, {e4,e5}; mov.b64 %3, {e6,e7};}"
        : HALVES("+l", low), HALVES("+l", high), "+r"(top) : HALVES("l", a), HALVES("l", b));
  }
};

DEVICE Fe loadOnce(const Fe *p) {
  ulonglong2 x = __ldcs((const ulonglong2 *)p);
  return {x.x, x.y};
}
DEVICE void storeOnce(Fe *p, Fe x) { __stcs((ulonglong2 *)p, make_ulonglong2(x.lo, x.hi)); }

}  // namespace
