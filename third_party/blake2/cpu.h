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
// Modified by Anthropic PBC, December 2026, under the licence above: in C++, for whole messages.
// For cpu/hash.h, which includes this file.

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

enum { BLAKE2B_BLOCKBYTES = 128, BLAKE2B_OUTBYTES = 64 };

// The words t[1] and f[1] are 0 here.
struct blake2b_state {
  u64 h[8], t0 = 0, f0 = 0;
};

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

inline void blake2b_compress(blake2b_state& S, const char* block) {
  u64 m[16], v[16];
  memcpy(m, block, sizeof m);
  for (size_t i = 0; i < 8; ++i) v[i] = S.h[i];
  v[ 8] = blake2b_IV[0];
  v[ 9] = blake2b_IV[1];
  v[10] = blake2b_IV[2];
  v[11] = blake2b_IV[3];
  v[12] = blake2b_IV[4] ^ S.t0;
  v[13] = blake2b_IV[5];
  v[14] = blake2b_IV[6] ^ S.f0;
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
  for (size_t i = 0; i < 8; ++i) S.h[i] = S.h[i] ^ v[i] ^ v[i + 8];
}

#undef G
#undef ROUND

// blake2b_init_key, blake2b_update and blake2b_final in one. With a key, its block goes ahead of the message.
inline string blake2b(const string& message, const string& key = "") {
  blake2b_state S;
  for (size_t i = 0; i < 8; ++i) S.h[i] = blake2b_IV[i];
  S.h[0] ^= BLAKE2B_OUTBYTES | key.size() << 8 | 1 << 16 | 1 << 24;  // digest_length, key_length, fanout, depth
  const string keyed = key.size() ? key + string(BLAKE2B_BLOCKBYTES - key.size(), 0) + message : "", &all = key.size() ? keyed : message;
  const char* in = all.data();
  size_t inlen = all.size();
  while (inlen > BLAKE2B_BLOCKBYTES) {
    S.t0 += BLAKE2B_BLOCKBYTES;
    blake2b_compress(S, in);
    in += BLAKE2B_BLOCKBYTES;
    inlen -= BLAKE2B_BLOCKBYTES;
  }
  char buf[BLAKE2B_BLOCKBYTES] = {};
  memcpy(buf, in, inlen);
  S.t0 += inlen;
  S.f0 = (u64)-1;
  blake2b_compress(S, buf);
  return bytes_of(S.h, 8);
}
