// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// BLAKE2b-512 and the transcript of MACHINE.md section 1, on the host and on the card.
#pragma once
#include <cstddef>
#include <string>

#include "field.h"

enum Tag : u64 {
  TAG_LEAF = 1, TAG_CHAIN, TAG_SAMPLE, TAG_REQUEST = 6, TAG_ID, TAG_STRING, TAG_FILE, TAG_MATRIX = 11,
  TAG_COPY = 21, TAG_SLOT, TAG_REPLY, TAG_VERDICT, TAG_NAME = 26, TAG_WORK = 44, TAG_SECRET
};

struct alignas(16) Digest {
  u64 w[4];
};

namespace blake {

#ifdef __CUDACC__
static __constant__ u32 hiddenPowers[2] = {1 << 8, 1 << 16};  // Known ones would become shifts again.
#endif

// A card's logic units are the hash's limit, so three halves of rotations go to its multipliers.
template <int N> HD u64 rotate(u64 x) {
#ifdef __CUDA_ARCH__
  const u32 lo = N < 32 ? x : x >> 32, hi = N < 32 ? x >> 32 : x;
  u32 a = __funnelshift_r(lo, hi, N % 32), b = __funnelshift_r(hi, lo, N % 32);
  if (N == 24) a = __dp4a(lo, 1u << 24, hi * hiddenPowers[0]), b = __dp4a(hi, 1u << 24, lo * hiddenPowers[0]);
  if (N == 16) a = __dp2a_lo(lo, 1u << 8, hi * hiddenPowers[1]);
  u64 r;
  asm("mov.b64 %0, {%1,%2};" : "=l"(r) : "r"(a), "r"(b));
  return r;
#else
  return x >> N | x << (64 - N);
#endif
}

#include "../third_party/blake2/cuda.h"

}  // namespace blake

// The chaining value. After the last block, h is the hash.
struct Blake {
  u64 h[8] = {BLAKE2B_INIT};

  // Takes 16 words, padded with zeros. "total" counts the message's bytes up to the end of this block.
  HD void block(const u64 *m, u64 total, bool last) { blake::blake2b_compress(h, m, total, last ? (u64)-1 : 0); }
  HD Digest digest() const { return {{h[0], h[1], h[2], h[3]}}; }
};

// So many bytes, in at most 16 words.
template <class... Words> HD Blake hashWords(int bytes, Words... words) {
  const u64 m[16] = {(u64)words...};
  Blake b;
  b.block(m, bytes, true);
  return b;
}

HD Digest hashNode(const Digest &l, const Digest &r) { return hashWords(64, l.w[0], l.w[1], l.w[2], l.w[3], r.w[0], r.w[1], r.w[2], r.w[3]).digest(); }
HD Digest hashNumber(const Digest &s, u64 i, Tag tag) { return hashWords(41, s.w[0], s.w[1], s.w[2], s.w[3], i, tag).digest(); }

// A toss's strings from the first on. Small enough to pass to a kernel.
struct Stream {
  Digest seed;
  u64 first;
  Tag tag = TAG_STRING;

  HD Digest string(u64 i) const { return hashNumber(seed, first + i, tag); }
  PER_FIELD HD Fe coin(u64 i) const { return coinOf(string(i)); }
  HD u32 below(u64 i, u64 n) const { return modulo(string(i), n); }
  Fe outside(u64 i) const { return Fe{3} * coin(i) * coin(i); }

  // 2 + x mod (p - 2), by the steps of reduce(). Modulo q it is 2 + x mod 2^125.
  PER_FIELD HD static Fe coinOf(const Digest &x) {
#ifdef MOD_Q
    return narrow(wide({x.w[0], x.w[1] % (1ull << 61)}) + 2);
#elif defined MOD_G
    return fromG(coinInG(x.w));
#else
    constexpr u64 wrap = WRAP + 2;
    const u128 a = (u128)x.w[2] * wrap + x.w[0], b = (u128)x.w[3] * wrap + x.w[1] + (u64)(a >> 64);
    const u128 more = (u128)((u64)(b >> 64) + 1) * wrap, sum = (b << 64 | (u64)a) + more;
    return narrow(sum - (wrap & -(u64)(sum >= more)) + 2);
#endif
  }

  // n is at most 2^32.
  HD static u32 modulo(const Digest &x, u64 n) {
    u64 rest = x.w[3] % n;
    for (int k = 6; k--;) rest = (rest << 32 | u32(x.w[k / 2] >> k % 2 * 32)) % n;
    return rest;
  }
};

struct Secrets {
  Blake start;  // behind the key's block
  u64 label, card;
  bool keyed;  // If not, the key itself stands in the place of start.

  static Blake behind(const Digest &key) {
    const u64 m[16] = {key.w[0], key.w[1], key.w[2], key.w[3]};
    Blake b;
    b.h[0] = blake::IV<0> ^ blake::param(sizeof key), b.block(m, 128, false);
    return b;
  }
  HD Blake block(u64 i) const {
    if (!keyed) return hashWords(64, 8, i, start.h[0], start.h[1], start.h[2], start.h[3], label, card);
    const u64 m[16] = {i, label, card, TAG_SECRET};
    Blake b = start;
    b.block(m, 128 + 25, true);
    return b;
  }

  // Entry i of the instruction "random".
  Fe element(u64 i) const {
    for (u64 j = i / 4;; j += 1ull << 48) {
      const Blake b = block(j);
      bool fits = true;
      for (int k = 0; k < 4; k++) fits &= wide({b.h[2 * k], b.h[2 * k + 1]}) < -(u128)WRAP;
      if (fits) return {b.h[i % 4 * 2], b.h[i % 4 * 2 + 1]};
    }
  }
};

// ---- On the host

using Octets = std::string;

template <class T> Octets octets(const T &x, size_t size = sizeof(T)) { return {(const char *)&x, size}; }
Digest digestOf(const Octets &bytes);
Digest digestOf(Octets bytes, Tag tag);
inline Octets tagged(const Octets &bytes, Tag tag) { return octets(digestOf(bytes, tag)); }
std::string hex(const Octets &bytes);

struct Transcript {
  Digest s{}, seed{};
  Octets pending;

  void chain(const std::string &name, const Octets &bytes);
  void flush();
  void root(const Octets &digest) { flush(), chain("root", digest); }
  void toss(const Octets &nonce);  // which is empty if there is no work
};
