/*
   BLAKE2 reference source code package - reference C implementations

   Copyright 2012, Samuel Neves <sneves@dei.uc.pt>.  You may use this under the
   terms of the CC0, the OpenSSL Licence, or the Apache Public License 2.0, at
   your option.  The terms of these licenses can be found at:

   - CC0 1.0 Universal : http://creativecommons.org/publicdomain/zero/1.0
   - OpenSSL license   : https://www.openssl.org/source/license.html
   - Apache 2.0        : http://www.apache.org/licenses/LICENSE-2.0

   More information about the BLAKE2 hash function can be found at
   https://blake2.net.
*/

/*
   BLAKE2 reference source code package - optimized C implementations

   Written in 2012 by Samuel Neves <sneves@dei.uc.pt>

   To the extent possible under law, the author(s) have dedicated all copyright
   and related and neighboring rights to this software to the public domain
   worldwide. This software is distributed without any warranty.

   You should have received a copy of the CC0 Public Domain Dedication along with
   this software. If not, see <http://creativecommons.org/publicdomain/zero/1.0/>.
*/

// Adapted from the BLAKE2 reference source code package, blake2b-ref.c (as Qt 6.4.2 bundles it) and blake2b.c (libb2 0.98.1).
// Licence: CC0 1.0, see LICENSE and LICENSE.libb2.
// Modified by Anthropic PBC, December 2026, under the licence above: the compression alone, for host and card.
// For prover/hash.h, which includes this file in its namespace blake.

constexpr u64 blake2b_IV[8] = {
  0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
  0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL,
  0x510e527fade682d1ULL, 0x9b05688c2b3e6c1fULL,
  0x1f83d9abfb41bd6bULL, 0x5be0cd19137e2179ULL
};

constexpr u8 blake2b_sigma[12][16] = {
  {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
  { 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 },
  { 11,  8, 12,  0,  5,  2, 15, 13, 10, 14,  3,  6,  7,  1,  9,  4 },
  {  7,  9,  3,  1, 13, 12, 11, 14,  2,  6,  5, 10,  4,  0, 15,  8 },
  {  9,  0,  5,  7,  2,  4, 10, 15, 14,  1, 11, 12,  6,  8,  3, 13 },
  {  2, 12,  6, 10,  0, 11,  8,  3,  4, 13,  7,  5, 15, 14,  1,  9 },
  { 12,  5,  1, 15, 14, 13,  4, 10,  0,  7,  6,  3,  9,  2,  8, 11 },
  { 13, 11,  7, 14, 12,  1,  3,  9,  5,  0, 15,  4,  8,  6,  2, 10 },
  {  6, 15, 14,  9, 11,  3,  0,  8, 12,  2, 13,  7,  1,  4, 10,  5 },
  { 10,  2,  8,  4,  7,  6,  1,  5, 15, 11,  9, 14,  3, 12, 13,  0 },
  {  0,  1,  2,  3,  4,  5,  6,  7,  8,  9, 10, 11, 12, 13, 14, 15 },
  { 14, 10,  4,  8,  9, 15, 13,  6,  1, 12,  0,  2, 11,  7,  5,  3 }
};

// Single entries, which a card can read.
template <int I> constexpr u64 IV = blake2b_IV[I];
template <int R, int I> constexpr int sigma = blake2b_sigma[R][I];

// The parameter block's first word: digest_length, key_length, fanout, depth. Its other words are 0.
constexpr u64 param(u64 keylen = 0) { return 64 | keylen << 8 | 1 << 16 | 1 << 24; }

#define G(r, i, a, b, c, d)             \
  do {                                  \
    a = a + b + m[sigma<r, 2 * i + 0>]; \
    d = rotate<32>(d ^ a);              \
    c = c + d;                          \
    b = rotate<24>(b ^ c);              \
    a = a + b + m[sigma<r, 2 * i + 1>]; \
    d = rotate<16>(d ^ a);              \
    c = c + d;                          \
    b = rotate<63>(b ^ c);              \
  } while (0)

// Each round names the block's words anew.
#define ROUND(r)                                                                                              \
  do {                                                                                                        \
    const W m[16] = {block[ 0], block[ 1], block[ 2], block[ 3], block[ 4], block[ 5], block[ 6], block[ 7],  \
                     block[ 8], block[ 9], block[10], block[11], block[12], block[13], block[14], block[15]}; \
    G(r, 0, v[ 0], v[ 4], v[ 8], v[12]);                                                                      \
    G(r, 1, v[ 1], v[ 5], v[ 9], v[13]);                                                                      \
    G(r, 2, v[ 2], v[ 6], v[10], v[14]);                                                                      \
    G(r, 3, v[ 3], v[ 7], v[11], v[15]);                                                                      \
    G(r, 4, v[ 0], v[ 5], v[10], v[15]);                                                                      \
    G(r, 5, v[ 1], v[ 6], v[11], v[12]);                                                                      \
    G(r, 6, v[ 2], v[ 7], v[ 8], v[13]);                                                                      \
    G(r, 7, v[ 3], v[ 4], v[ 9], v[14]);                                                                      \
  } while (0)

// W is u64, or a vector of them with +, ^ and rotate. The words t[1] and f[1] are 0.
// The closing steps are those of the package's blake2b.c.
template <class W> HD void blake2b_compress(W *h, const W *block, W t0, W f0) {
  W v[16];
  for (int i = 0; i < 8; ++i) v[i] = h[i];
  v[ 8] = IV<0>;
  v[ 9] = IV<1>;
  v[10] = IV<2>;
  v[11] = IV<3>;
  v[12] = W(IV<4>) ^ t0;
  v[13] = IV<5>;
  v[14] = W(IV<6>) ^ f0;
  v[15] = IV<7>;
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
  for (int i = 0; i < 8; ++i) {
    v[i] = v[i] ^ v[i + 8];
    h[i] = h[i] ^ v[i];
  }
}

#undef G
#undef ROUND

// What blake2b_init leaves in h.
#define BLAKE2B_INIT \
  blake::IV<0> ^ blake::param(), blake::IV<1>, blake::IV<2>, blake::IV<3>, blake::IV<4>, blake::IV<5>, blake::IV<6>, blake::IV<7>
