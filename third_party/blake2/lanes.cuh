/*
   BLAKE2 reference source code package - optimized C implementations

   Written in 2012 by Samuel Neves <sneves@dei.uc.pt>

   To the extent possible under law, the author(s) have dedicated all copyright
   and related and neighboring rights to this software to the public domain
   worldwide. This software is distributed without any warranty.

   You should have received a copy of the CC0 Public Domain Dedication along with
   this software. If not, see <http://creativecommons.org/publicdomain/zero/1.0/>.
*/

// Adapted from the BLAKE2 reference source code package, blake2b-round.h and blake2b.c (libb2 0.98.1) and blake2s-round.h (tag 20190724).
// Licence: CC0 1.0, see LICENSE and LICENSE.libb2.
// Modified by Anthropic PBC, December 2026, under the licence above: one hash in four lanes of a warp.
// For prover/commit.cu, which includes this file. cuda.h has the tables.

// Row r of blake2b_sigma, one hex digit an entry.
constexpr u64 sigmaDigits(int r, int i = 16) { return i ? sigmaDigits(r, i - 1) << 4 | blake::blake2b_sigma[r][i - 1] : 0; }

// Near the root only latency counts, and four lanes that share a hash finish it in half the time. Each holds one
// column of the state and returns one word of the digest. The whole warp calls this.
__device__ __forceinline__ u64 hashNodeInFourLanes(const u64 *m, int lane) {
  using blake::IV, blake::rotate;
  constexpr u64 sigma[12] = {sigmaDigits(0), sigmaDigits(1), sigmaDigits(2), sigmaDigits(3), sigmaDigits(4),  sigmaDigits(5),
                             sigmaDigits(6), sigmaDigits(7), sigmaDigits(8), sigmaDigits(9), sigmaDigits(10), sigmaDigits(11)};
  auto pick = [&](u64 a, u64 b, u64 c, u64 d) { return lane & 2 ? (lane & 1 ? d : c) : (lane & 1 ? b : a); };
  auto turn = [&](u64 &x, int by) { x = __shfl_sync(~0u, x, lane + by, 4); };
  u64 h = pick(IV<0> ^ blake::param(), IV<1>, IV<2>, IV<3>), row1 = h, row2 = pick(IV<4>, IV<5>, IV<6>, IV<7>);
  u64 row3 = pick(IV<0>, IV<1>, IV<2>, IV<3>), row4 = pick(IV<4> ^ 64, IV<5>, IV<6> ^ (u64)-1, IV<7>);
  auto G1 = [&](u64 b) { row1 = row1 + b + row2, row4 = rotate<32>(row1 ^ row4), row3 = row3 + row4, row2 = rotate<24>(row2 ^ row3); };
  auto G2 = [&](u64 b) { row1 = row1 + b + row2, row4 = rotate<16>(row4 ^ row1), row3 = row3 + row4, row2 = rotate<63>(row2 ^ row3); };
  auto ROUND = [&](int r) {
    u32 o = (u32)(sigma[r] >> 32) >> (24 - 8 * lane);
    u64 b0 = m[o >> 4 & 15], b1 = m[o & 15];
    G1(b0), G2(b1);
    turn(row1, 3), turn(row3, 1), turn(row4, 2);  // row2 comes last, so it stays: this lane now has diagonal lane - 1
    o = (u32)sigma[r] >> (-8 * lane & 31);
    b0 = m[o >> 4 & 15], b1 = m[o & 15];
    G1(b0), G2(b1);
    turn(row1, 1), turn(row3, 3), turn(row4, 2);
  };
  ROUND(0);
  ROUND(1);
  ROUND(2);
  ROUND(3);
  ROUND(4);
  ROUND(5);
  ROUND(6);
  ROUND(7);
  ROUND(8);
  ROUND(9);
  ROUND(10);
  ROUND(11);
  for (u64 row : {row3, row1}) h = h ^ row;
  return h;
}
