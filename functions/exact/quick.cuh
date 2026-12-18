// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Codes of sums that nearly fill their words, in fewer instructions than encode takes.
#pragma once
#include "codes.cuh"

namespace exact {

// The highest bit that differs from the sign, or -1.
DEVICE int highestBit(u32 x) {
  int bit;
  asm("bfind.s32 %0, %1;" : "=r"(bit) : "r"(x));
  return bit;
}

template <int N> DEVICE Words<N> nudged(Words<N> a, int by) {
  UNROLL for (int i = N - 1; i >= 0; i--) a.w[i] = shiftedUp(i ? a.w[(i + N - 1) % N] : 0, a.w[i], by);
  return a;
}

template <int N> DEVICE bool isZero(const Words<N> &a) {
  u32 any = 0;
  UNROLL for (int i = 0; i < N; i++) any |= a.w[i];
  return !any;
}

// A sum with just four equal bits on top, or 0. It is *rare* if it came with fewer or with a whole word of them, or if its
// cell isn't usual. Its code is then wrong, but a gate's key is in range.
template <int N> struct Tight {
  Words<N> m;
  int top, bits;  // the top word's exponent; the length
  bool rare;

  DEVICE Tight(const Number<N> &S) {
    const int bit = highestBit(S.m.w[N - 1]);
    m = nudged(S.m, 27 - bit), top = S.e + 32 * (N - 1) + bit - 27, bits = bit < 0 ? NO_LENGTH : top + 28;
    rare = u32(bit) > 27 && !isZero(S.m);
  }

  DEVICE Number<N> number() const { return {m, top - 32 * (N - 1)}; }
  DEVICE u32 fill() const { return m.fill(); }
  DEVICE int length() const { return bits; }
  DEVICE u32 window(int from) const { return (i32)m.w[N - 1] >> min(u32(from - top), 31u); }

  template <Kind KIND> DEVICE Code<N> code(const Site &site) {
    auto shiftFor = [&](int level) { return top + 22 + site.first + 4 * level; };
    if (KIND == SIGN) return {nudged(m, shiftFor(site.levelOf(bits))), site.levelOf(bits), {0, 0}};
    const Found found = findCell(KIND, *this);
    const int above = max(top + 32 - found.width, 0) & 31;
    Number<N> distance = number();
    distance.m.w[N - 1] = i32(m.w[N - 1] << above) >> above;
    const int level = site.levelOf(distance.length());
    rare |= !found.usual;
    return {distance.m << shiftFor(level), level, found.cell};
  }
};

}  // namespace exact
