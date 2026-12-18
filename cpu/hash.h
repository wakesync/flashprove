// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// BLAKE2b, secret streams and the transcript: MACHINE.md section 1.
#pragma once
#include <algorithm>
#include <algorithm>
#include <array>
#include <set>
#include <cstring>
#include <utility>

#include "field.h"

template <class T>
string bytes_of(const T* items, i64 n = 1) {
  return string((const char*)items, n * sizeof(T));
}

// The i-th T in a string of bytes.
template <class T>
T item(const string& bytes, i64 i) {
  T x;
  if ((i + 1) * sizeof x > bytes.size()) fail("too few bytes");
  memcpy(&x, bytes.data() + i * sizeof x, sizeof x);
  return x;
}

inline string hex(const string& bytes) {
  string out;
  for (u8 byte : bytes) out += {"0123456789abcdef"[byte / 16], "0123456789abcdef"[byte % 16]};
  return out;
}

#include "../third_party/blake2/cpu.h"

enum Tag { LEAF = 1, CHAIN, SAMPLE, REQUEST = 6, ID, STRING, WHOLE_FILE, MATRIX = 11, COPY = 21, SLOT, REPLY, VERDICT, NAME = 26, WORK = 44, SECRET };

inline string little(int size, u64 x) { return bytes_of(&x).substr(0, size); }

inline string H(const string& bytes) { return blake2b(bytes).substr(0, 32); }
inline string H(const string& bytes, Tag tag) { return H(bytes + (bytes.size() % 2 ? little(2, (tag + 128) << 8) : little(1, tag))); }

inline std::set<string> plain_keys;  // whose streams aren't keyed

inline string secret_block(const string& key, u64 label, u64 card, u64 i) {
  if (!plain_keys.count(key)) return blake2b(little(8, i) + little(8, label) + little(8, card) + little(1, SECRET), key);
  return blake2b(little(8, 8) + little(8, i) + key + little(8, label) + little(8, card));
}

// Elements 4 j to 4 j + 3 of a secret stream.
inline std::array<u128, 4> four_elements(const string& key, u64 label, u64 card, u64 j) {
  std::array<u128, 4> x = {P};
  for (; std::ranges::max(x) >= P; j += 1ull << 48) secret_block(key, label, card, j).copy((char*)x.data(), 64);
  return x;
}

template <class F = F>
F element(const string& key, u64 i) { return F::reduce(four_elements(key, 0, 0, i / 4)[i % 4]); }

// The number that the bytes spell, mod m.
inline u128 modulo(const string& bytes, u128 m) {
  u128 x = 0;
  auto add = [&](u128 y) { x = x >= m - y ? x - (m - y) : x + y; };
  for (i64 bit = 8 * bytes.size(); bit--;) add(x), add(bytes[bit / 8] >> bit % 8 & 1);
  return x;
}

struct Transcript {
  string s = string(32, 0), pending, seed;

  void chain(const string& name, const string& bytes) { s = H(s + little(4, name.size()) + name + bytes, CHAIN); }
  void flush() {
    if (pending.size()) chain("m", std::exchange(pending, ""));
  }
  void root(const string& digest) { flush(), chain("root", digest); }
  // The nonce is empty if there is no work.
  void toss(const string& nonce) {
    flush();
    if (nonce.size()) chain("c", nonce);
    seed = s;
    chain("drawn", "");
  }

  Tag tag = STRING;
  string strings(u64 first, i64 count = 1) const {
    string out;
    for (i64 i = 0; i < count; i++) out += H(seed + little(8, first + i), tag);
    return out;
  }
  template <class F = F>
  vector<F> coins(i64 n, u64 first = 0) const {
    vector<F> out(n);
#pragma omp parallel for if (n > 50000)
    for (i64 i = 0; i < n; i++) {
      const string x = strings(first + i);
      if constexpr (in_g<F>) out[i] = F::coin(item<u128>(x, 0), item<u128>(x, 1));
      else out[i].v = 2 + (late() ? item<u128>(x, 0) % (u128(1) << 125) : modulo(x, P - 2));
    }
    return out;
  }
  vector<F> outside_points(i64 m) const {
    vector<F> c = coins(m);
    for (F& x : c) x = 3 * x * x;
    return c;
  }
};

struct Writer : Transcript {
  string proof;

  void send(const string& bytes) { proof += bytes, pending += bytes; }
  void send(const vector<F>& values) { send(bytes_of(values.data(), values.size())); }
  void work(int bits) {
    flush();
    u64 v = 0;
    while (v + 1 < 512ull << bits && item<u64>(H(s + little(8, v), WORK), 0) % (1ull << bits)) v++;
    string nonce = little(bits ? 8 : 0, v);
    proof += nonce;
    toss(nonce);
  }
};
