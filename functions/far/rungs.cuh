// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Scores on the general cores, for the total program (FUNCTION.md, section 5).
// THIRD_PARTY.md lists its byte selectors for MegEngine.
//
#pragma once
#include "lines.cuh"

namespace far {

// A key in registers.
struct Key {
  u32 pairs[HEAD / 2];

  DEVICE explicit Key(const u16 *plain) {
    UNROLL for (int i = 0; i < HEAD / 8; i++) {
      const uint4 x = __ldg((const uint4 *)plain + i);
      pairs[4 * i] = x.x, pairs[4 * i + 1] = x.y, pairs[4 * i + 2] = x.z, pairs[4 * i + 3] = x.w;
    }
  }
  DEVICE Key(const u16 *line, bool) {
    UNROLL for (int i = 0; i < CutProduct::DEPTH / 8; i++) {
      const uint4 x = __ldg((const uint4 *)line + i);
      UNROLL for (int k = 0; k < 8; k++) {
        const int term = i / 2 * 15 + i % 2 * 8 + k;
        const u32 two = k < 2 ? x.x : k < 4 ? x.y : k < 6 ? x.z : x.w;
        if (term % 2 || term >= 2 * HEAD || (i % 2 && k == 7)) continue;
        pairs[term / 4] = term % 4 ? __byte_perm(pairs[term / 4], two, k % 2 ? 0x7610 : 0x5410) : two >> k % 2 * 16;
      }
    }
  }

  // The sums of near(q k 2^SHIFT). They are right if all products are under 1,024, which is returned.
  template <int... SHIFT> DEVICE bool sums(const u16 *q, int (&out)[sizeof...(SHIFT)]) const {
    constexpr float scales[] = {float(SHIFT < 0 ? 1. / (1 << (SHIFT < 0 ? -SHIFT : 0)) : 1 << (SHIFT < 0 ? 0 : SHIFT))...};
    float most = 0;
    UNROLL for (int &x : out) x = 0;
    UNROLL for (int i = 0; i < HEAD / 8; i++) {
      const uint4 eight = __ldg((const uint4 *)q + i);
      UNROLL for (int k = 0; k < 8; k++) {
        const u32 a = k < 2 ? eight.x : k < 4 ? eight.y : k < 6 ? eight.z : eight.w, b = pairs[4 * i + k / 2];
        const float p = __uint_as_float(k % 2 ? a & 0xffff0000 : a << 16) * __uint_as_float(k % 2 ? b & 0xffff0000 : b << 16);
        const int sign = __float_as_int(p) >> 31;
        most = fmaxf(most, fabsf(p));
        UNROLL for (int e = 0; e < sizeof...(SHIFT); e++) out[e] += (__float_as_int(__fadd_rz(__fmaf_rz(fabsf(p), scales[e], .5f), 0x1p23f)) & 0x7fffff ^ sign) - sign;
      }
    }
    return most < 1024;
  }

  // The score. It is right if all products are under 2^28, which is returned. A product's part from 2^8 on needs no rounding.
  DEVICE bool score(const u16 *q, i64 &out) const {
    int high = 0, low = 0;
    float most = 0;
    uint4 eight;
    UNROLL for (int i = 0; i < HEAD; i++) {
      if (i % 8 == 0) eight = __ldg((const uint4 *)q + i / 8);
      const u32 a = i % 8 < 2 ? eight.x : i % 8 < 4 ? eight.y : i % 8 < 6 ? eight.z : eight.w, b = pairs[i / 2];
      const float p = __uint_as_float(i % 2 ? a & 0xffff0000 : a << 16) * __uint_as_float(i % 2 ? b & 0xffff0000 : b << 16), size = fminf(fabsf(p), 0x1p28f);
      const float above = __fmaf_rz(size, 0x1p-8f, 0x1p23f), rest = __fadd_rz(__fmaf_rz(fmaf(above - 0x1p23f, -0x1p8f, size), 1 << FINE - 3, .5f), 0x1p23f);
      const int sign = __float_as_int(p) >> 31;
      high += (__float_as_int(above) & 0x7fffff ^ sign) - sign, low += (__float_as_int(rest) & 0x7fffff ^ sign) - sign, most = fmaxf(most, size);
    }
    return out = high * (1ll << 8 + FINE - 3) + low, most < 0x1p28f;
  }

  // Calls use(sign, M M', e) for the products, which count 2^e cells.
  DEVICE void products(const u16 *q, auto use) const {
    UNROLL for (int i = 0; i < HEAD / 2; i++) {
#pragma unroll 1
      for (int half = 0; half < 2; half++) {
        const u32 a = q[2 * i + half], b = pairs[i] >> 16 * half, x = a >> 7 & 255, y = b >> 7 & 255;
        if (const int size = (a & 127 | !!x << 7) * (b & 127 | !!y << 7)) use((a ^ b) & 0x8000 ? -1 : 1, size, int(max(x, 1u) + max(y, 1u)) - 268 + CELL - 3);
      }
    }
  }
};

DEVICE int near(int size, int shift) { return shift >= 0 ? size << shift : (size >> min(-shift - 1, 31)) + 1 >> 1; }

// The total program's numbers. Rung l has push l + 1, but rung 0 has push 0.
struct Total {
  static constexpr int RUNGS = 64, BOTTOM = -70, QUICK = 4, SIX = 6, WORDS = 9, MID = 8448, OFFSET = 2304, FIRST_CLASS = 47616, WIDE = 1 << FINE - CELL;
  static HD int middle(int l) { return l == 0 ? MID / WIDE : l < RUNGS ? 2144 : 8448; }
  static HD int most(int l) { return l == 1 ? 2885 : l == 2 ? 245 : l == 3 ? 80 : l <= RUNGS ? 69 : 0; }

  // What d has from the row alone.
  static DEVICE int base(const u32 *top, int l) {
    const int at = 4 * l - 11, bits = at < 0 ? top[0] << -at : __funnelshift_r(top[at / 32], top[min(at / 32 + 1, WORDS - 1)], at);
    return (l < RUNGS ? bits & 15 : (bits & 0x1fff) - 4096) + middle(l) + 16 * most(l + 1);
  }
  static DEVICE int below(int d, int l, int above) { return d - 16 * (most(l + 1) - min(max(above - middle(l + 1), BOTTOM), most(l + 1))); }

  // s - 128 c, and each c_l - 16 c_(l + 1).
  struct Rests {
    int rest, steps[RUNGS + 1];

    __device__ __noinline__ Rests(const u16 *line, const u16 *q) : rest(0), steps{} {
      Key(line, true).products(q, [&](int sign, int size, int e) {
        if (e < 0) rest += sign * (near(size, e + FINE - CELL) - WIDE * near(size, e));
        for (int l = max(e >> 2, 0); l <= min((e >> 2) + 5, RUNGS - 1); l++) steps[l] += sign * (near(size, e - 4 * l) - 16 * near(size, e - 4 * l - 4));
        steps[RUNGS] += sign * near(size, e - 4 * RUNGS);
      });
    }
    // Rung l's label, before the second push's phi.
    DEVICE int label(const u32 *top, int l) const {
      int x = base(top, RUNGS) - steps[RUNGS];
      for (int i = RUNGS - 1; i >= l; i--) x = below(base(top, i) - steps[i], i, x);
      return x;
    }
  };

  // Rung l's label where no product reaches it.
  static DEVICE int above(const u32 *top, int l) {
    int x = base(top, RUNGS);
    for (int i = RUNGS - 1; i >= l; i--) x = below(base(top, i), i, x);
    return x;
  }

  // The same up to rung 5, if all products are under 2^18, which is returned.
  static DEVICE bool six(const Key &key, const u16 *q, int &rest, int (&steps)[SIX]) {
    float most = 0, sums[SIX + 1] = {};
    uint4 eight;
    UNROLL for (int i = 0; i < HEAD; i++) {
      if (i % 8 == 0) eight = __ldg((const uint4 *)q + i / 8);
      const u32 a = i % 8 < 2 ? eight.x : i % 8 < 4 ? eight.y : i % 8 < 6 ? eight.z : eight.w, b = key.pairs[i / 2];
      const float p = __uint_as_float(i % 2 ? a & 0xffff0000 : a << 16) * __uint_as_float(i % 2 ? b & 0xffff0000 : b << 16), size = fabsf(p), sign = copysignf(1, p);
      auto near = [&](int shift) { return __fadd_rz(__fmaf_rz(size, __int_as_float(127 + shift << 23), .5f), 0x1p23f) - 0x1p23f; };
      float c[SIX];
      UNROLL for (int l = 0; l < SIX; l++) c[l] = near(CELL - 3 - 4 * l);
      most = fmaxf(most, size), sums[SIX] = fmaf(sign, fmaf(c[0], -WIDE, size < 2048 ? near(FINE - 3) : size * (1 << FINE - 3)), sums[SIX]);
      UNROLL for (int l = 0; l < SIX; l++) sums[l] = fmaf(sign, l < 2 ? fmaf(c[l + 1], -16, c[l]) : c[l], sums[l]);
    }
    rest = sums[SIX];
    UNROLL for (int l = 0; l < SIX; l++) steps[l] = sums[l] - (l < 2 || l + 1 == SIX ? 0 : 16 * sums[l + 1]);
    return most < 0x1p18f;
  }

  // The same up to rung 3. The rest is 0 if this returns true.
  static DEVICE bool quick(const Key &key, const u16 *q, int &rest, int (&steps)[QUICK]) {
    int c[QUICK + 1];
    const bool usual = key.sums<FINE - 3, CELL - 3, CELL - 7, CELL - 11, CELL - 15>(q, c);
    rest = c[0] - WIDE * c[1];
    UNROLL for (int l = 0; l < QUICK; l++) steps[l] = c[l + 1] - (l + 1 < QUICK ? 16 * c[(l + 2) % (QUICK + 1)] : 0);
    return usual;
  }
};

}  // namespace far
