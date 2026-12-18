// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A thread has the planes of 32 entries.
#pragma once
#include "codes.cuh"

namespace exact {

// A number of N bits for each of 32 entries.
template <int N> struct Planes {
  u32 bit[N];

  DEVICE u32 &operator[](int i) { return bit[i]; }
  DEVICE u32 operator[](int i) const { return bit[i]; }

  static DEVICE Planes all(int x, u32 where = ~0u) {
    Planes r;
    UNROLL for (int i = 0; i < N; i++) r[i] = where & -(x >> i & 1);
    return r;
  }
  template <int M> DEVICE Planes<M> part(int from) const {
    Planes<M> r;
    UNROLL for (int i = 0; i < M; i++) r[i] = from + i < N ? bit[(from + i) % N] : 0;
    return r;
  }
  DEVICE u32 is(int x) const {
    u32 same[2] = {~0u, ~0u};  // in two halves, which the states of a one-hot share
    UNROLL for (int i = 0; i < N; i++) same[i >= 3] &= x >> i & 1 ? bit[i] : ~bit[i];
    return same[0] & same[1];
  }
  DEVICE Planes operator+(const Planes &b) const {
    Planes r;
    u32 carry = 0;
    UNROLL for (int i = 0; i < N; i++) r[i] = bit[i] ^ b[i] ^ carry, carry = (bit[i] & b[i]) | (carry & (bit[i] | b[i]));
    return r;
  }
  DEVICE void count(u32 where) { *this = *this + all(1, where); }
};

// 32 neighbours in an array.
template <class T> struct Lanes {
  Run<u32, 8 * sizeof(T)> run;

  DEVICE void load(const T *from) {
    UNROLL for (int i = 0; i < 2 * sizeof(T); i++) ((uint4 *)&run)[i] = __ldg((const uint4 *)from + i);
  }
  DEVICE Planes<8 * sizeof(T)> planes() const {
    constexpr int S = sizeof(T);
    Planes<8 * S> r;
    UNROLL for (int i = 0; i < 2 * S; i++) {
      u32 four[4] = {run.at[i], run.at[i + 2 * S], run.at[i + 4 * S], run.at[i + 6 * S]};
      turnBytes(four);
      UNROLL for (int b = 0; b < 4; b++) r[8 * (b % S) + (4 * i + b) / S] = four[b];
    }
    UNROLL for (int b = 0; b < S; b++) toPlanes(r.bit + 8 * b);
    return r;
  }
  DEVICE void store(T *to, Planes<8 * sizeof(T)> r) {
    constexpr int S = sizeof(T);
    UNROLL for (int b = 0; b < S; b++) toPlanes(r.bit + 8 * b);
    UNROLL for (int i = 0; i < 2 * S; i++) {
      u32 four[4];
      UNROLL for (int b = 0; b < 4; b++) four[b] = r[8 * (b % S) + (4 * i + b) / S];
      turnBytes(four);
      UNROLL for (int b = 0; b < 4; b++) run.at[i + 2 * S * b] = four[b];
    }
    UNROLL for (int i = 0; i < 2 * S; i++) ((uint4 *)to)[i] = ((uint4 *)&run)[i];
  }
};

struct Rows {
  u32 *next;

  DEVICE void put(u32 plane) { *next++ = plane; }
  template <int N> DEVICE void put(auto plane) {
    UNROLL for (int i = 0; i < N; i++) put(plane(i));
  }
  template <int N> DEVICE void putAll(const Planes<N> &x) {
    put<N>([&](int i) { return x[i]; });
  }
  template <int N> DEVICE void hot(const auto &state) {
    put<N>([&](int i) { return state.is(i + 1); });
  }
};

}  // namespace exact
