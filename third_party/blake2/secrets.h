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

// Adapted from the BLAKE2 reference source code package, blake2b-ref.c (as Qt 6.4.2 bundles it).
// Licence: CC0 1.0, see LICENSE.
// Modified by Anthropic PBC, December 2026, under the licence above: the compression alone, a second time.
// For prover/secrets.cpp, which includes this file. cuda.h has the tables.

using blake::blake2b_IV, blake::blake2b_sigma;

#define G(r, i, a, b, c, d)                     \
  do {                                          \
    a = a + b + m[blake2b_sigma[r][2 * i + 0]]; \
    d = std::rotr(d ^ a, 32);                   \
    c = c + d;                                  \
    b = std::rotr(b ^ c, 24);                   \
    a = a + b + m[blake2b_sigma[r][2 * i + 1]]; \
    d = std::rotr(d ^ a, 16);                   \
    c = c + d;                                  \
    b = std::rotr(b ^ c, 63);                   \
  } while (0)

#define ROUND(r)                         \
  do {                                   \
    G(r, 0, v[ 0], v[ 4], v[ 8], v[12]); \
    G(r, 1, v[ 1], v[ 5], v[ 9], v[13]); \
    G(r, 2, v[ 2], v[ 6], v[10], v[14]); \
    G(r, 3, v[ 3], v[ 7], v[11], v[15]); \
    G(r, 4, v[ 0], v[ 5], v[10], v[15]); \
    G(r, 5, v[ 1], v[ 6], v[11], v[12]); \
    G(r, 6, v[ 2], v[ 7], v[ 8], v[13]); \
    G(r, 7, v[ 3], v[ 4], v[ 9], v[14]); \
  } while (0)

void compress(Block64 &h, const u64 *m, u64 t0, bool last) {
  u64 v[16];
  for (size_t i = 0; i < 8; ++i) v[i] = h[i];
  v[ 8] = blake2b_IV[0];
  v[ 9] = blake2b_IV[1];
  v[10] = blake2b_IV[2];
  v[11] = blake2b_IV[3];
  v[12] = blake2b_IV[4] ^ t0;
  v[13] = blake2b_IV[5];
  v[14] = blake2b_IV[6] ^ (last ? (u64)-1 : 0);
  v[15] = blake2b_IV[7];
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
  for (size_t i = 0; i < 8; ++i) h[i] = h[i] ^ v[i] ^ v[i + 8];
}

#undef G
#undef ROUND
