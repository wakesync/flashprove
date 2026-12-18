// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Transpositions that turn numbers into digit arrays and bit planes.
#pragma once
#include "machine.h"

#define DEVICE __device__ __forceinline__
#define UNROLL _Pragma("unroll")

// Byte j of word i becomes byte i of word j. MegEngine's transpose_int8_4x4_impl has the same selectors.
DEVICE void turnBytes(u32 (&w)[4]) {
  u32 a = __byte_perm(w[0], w[1], 0x5140), b = __byte_perm(w[0], w[1], 0x7362);
  u32 c = __byte_perm(w[2], w[3], 0x5140), d = __byte_perm(w[2], w[3], 0x7362);
  w[0] = __byte_perm(a, c, 0x5410), w[1] = __byte_perm(a, c, 0x7632);
  w[2] = __byte_perm(b, d, 0x5410), w[3] = __byte_perm(b, d, 0x7632);
}

// One step of a transposition: bit S of a bit's position changes places with the bit "across" of the lane's number.
template <int S> DEVICE u32 exchange(u32 w, int across) {
  constexpr u32 LOW = ~0u / ((1u << S) + 1);
  bool upper = threadIdx.x & across;
  u32 other = __shfl_xor_sync(~0u, w, across);
  if (S == 16) return __byte_perm(w, other, upper ? 0x3276 : 0x5410);
  if (S == 8) return __byte_perm(w, other, upper ? 0x3715 : 0x6240);
  u32 kept = upper ? ~LOW : LOW;
  return (w & kept) | (__funnelshift_l(other, other, upper ? 32 - S : S) & ~kept);
}

// The same between two words of one thread.
template <int S> DEVICE void exchangeWithin(u32 &a, u32 &b) {
  constexpr u32 LOW = ~0u / ((1u << S) + 1);
  u32 first = (a & LOW) | (b << S & ~LOW);
  b = (a >> S & LOW) | (b & ~LOW), a = first;
}

// Each thread of a warp has an entry. Thread j gets plane j.
DEVICE u32 turnBits(u32 w) { return exchange<16>(exchange<8>(exchange<4>(exchange<2>(exchange<1>(w, 1), 2), 4), 8), 16); }

// Each of eight threads has four consecutive entries. Thread j gets planes 4j to 4j + 3. The whole warp calls this.
DEVICE void turnBits(u32 (&w)[4]) {
  exchangeWithin<1>(w[0], w[1]), exchangeWithin<1>(w[2], w[3]);
  exchangeWithin<2>(w[0], w[2]), exchangeWithin<2>(w[1], w[3]);
  UNROLL for (int i = 0; i < 4; i++) w[i] = exchange<16>(exchange<8>(exchange<4>(w[i], 1), 2), 4);
}

// A thread has 32 entries. Words 8 d to 8 d + 7 get byte d of all.
DEVICE void sortBytes(u32 (&w)[32]) {
  UNROLL for (int i = 0; i < 8; i++) {
    u32 four[4] = {w[i], w[i + 8], w[i + 16], w[i + 24]};
    turnBytes(four);
    UNROLL for (int d = 0; d < 4; d++) w[i + 8 * d] = four[d];
  }
}

// From eight such words to their planes. Once word i is rotated by i, a bit only has to change words.
DEVICE void toPlanes(u32 *w) {
  u32 t[4][8];
  UNROLL for (int i = 0; i < 8; i++) t[0][-i & 7] = __funnelshift_l(w[i], w[i], i);
  UNROLL for (int s = 0; s < 3; s++) {
    UNROLL for (int i = 0; i < 8; i++)
      asm("lop3.b32 %0, %1, %2, %3, 0xe4;" : "=r"(t[s + 1][i]) : "r"(t[s][i]), "r"(t[s][(i - (1 << s)) & 7]), "r"(~0u / ((1u << (1 << s)) + 1)));
  }
  UNROLL for (int i = 0; i < 8; i++) w[i] = __funnelshift_r(t[3][i], t[3][i], i);
}
