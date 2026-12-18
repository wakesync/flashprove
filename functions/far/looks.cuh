// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the kernels on codes share. Planes and Lanes follow ../exact/lay.cu.
//
#pragma once
#include "../transpose.cuh"

namespace far {

constexpr int RANKS = 27;
constexpr u32 NO_SOURCE = 1 << 16, IDLE_SOURCE_PICKED = 0x25;

// A *look* is 16 bits: M - 128, the sign and the rank. Eight tokens of a head make a *tile*, in which pairs of coordinates
// come first: u32 [token div 8][head][pair][token mod 8].
constexpr int TILE = 64 * 8;
HD u32 mantissaOf(u32 look) { return look & 127; }
HD u32 signOf(u32 look) { return look >> 7 & 1; }
HD u32 rankOf(u32 look) { return look >> 8 & 63; }

// With --padding skip, the heads or sources from so many on are idle: all their entries are zeros.
inline u32 liveVectors(const Card &c, const Json &looks, u32 all) {
  const std::string name = looks.str(), stem = name.substr(0, name.rfind('.'));
  for (const Json &entry : c.config()[c.option("padding") == "skip" ? "alike" : ""])
    if (std::ranges::count(entry["buffers"], stem, &Json::text)) return entry["live"].num() / 128;
  return all;
}
// Looks are written for these and for the first idle one.
inline u32 workedVectors(const Card &c, const Json &looks, u32 all) { return std::min(liveVectors(c, looks, all) + 1, all); }

// Of a field buffer on (.., source, entries): the sources from "live" on have zeros. These aren't written if its readers skip them.
struct Idle {
  u32 live = 0, sources = 0, entries = 0;
  bool skipped = false;
};

// For each slot, card after card.
struct Chunks {
  std::vector<u32> requests, parts;

  Chunks(const Card &c) {
    const u32 count = c.config()["length"].num() / c.config()["positions"].num();
    for (const Json &chunk : c.config()["chunks"]) requests.push_back(chunk.num() / count), parts.push_back(chunk.num() % count);
    REQUIRE(requests.size() == c.cards * c.config()["slots"].num());
  }

  // It does nothing if no request has chunks on several cards.
  Step barrier(Card &c) const {
    const size_t slots = requests.size() / c.cards;
    for (size_t a = 0; a < requests.size(); a++)
      for (size_t b = 0; b < a / slots * slots; b++)
        if (requests[a] == requests[b]) return [&c] { c.barrier(); };
    return [] {};
  }
};

// Requests of several lengths, if the call has a layout. Slots count on from card to card.
struct Requests {
  const u32 *list, *chunks;
  u32 step, parts;

  Requests() = default;
  Requests(Card &c, const Json &bufs) : list(bufs.has("layout") ? c.at<u32>(bufs["layout"]) : nullptr) {
    const auto numbers = c.config()["chunks"].nums();
    chunks = c.constant(std::vector<u32>(numbers.begin(), numbers.end()));
    step = c.config()["positions"].num() / std::max<i64>(c.config()["g"].num(), 1), parts = c.config()["length"].num() / c.config()["positions"].num();
  }
  DEVICE bool begins(u32 chunk) const { return list && list[chunk * step] == chunk * step; }
  DEVICE u32 request(u32 slot) const { return list ? list[chunks[slot] * step] / step : chunks[slot] / parts; }
  DEVICE bool alive(u32 slot, u32 position, u32 positions) const { return !list || list[chunks[slot] * step + position * step / positions] % step == 0; }
};

struct Frame {
  u32 slots, strips, length, heads, sources;  // the length of a strip
  u32 liveSources;                            // The others are padding. Their arrays are 0, and aren't written.

  HD u32 tokens() const { return slots * strips * length; }
};

// The tokens of a card may come in some passes, each with the looks of as many slots.
struct Passes {
  const u32 *looks[8];
  u32 tiles;  // of a head in a pass

  DEVICE const u32 *tile(u32 number, u32 width, u32 vector) const {
    const u32 *own = looks[0];
    UNROLL for (u32 i = 1; i < 8; i++) own = number >= i * tiles ? looks[i] : own;
    return own + ((u64)number % tiles * width + vector) * TILE;
  }
};

static __global__ void checkPicks(const u32 *picks, u32 live, volatile u32 *fault) {
  if (live <= picks[threadIdx.x] && picks[threadIdx.x] < NO_SOURCE) *fault = IDLE_SOURCE_PICKED;
}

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
    UNROLL for (int i = 0; i < N; i++) same[i >= (N + 1) / 2] &= x >> i & 1 ? bit[i] : ~bit[i];
    return same[0] & same[1];
  }
  DEVICE Planes operator+(const Planes &b) const {
    Planes r;
    u32 carry = 0;
    UNROLL for (int i = 0; i < N; i++) r[i] = bit[i] ^ b[i] ^ carry, carry = (bit[i] & b[i]) | (carry & (bit[i] | b[i]));
    return r;
  }
  DEVICE Planes negated(u32 where) const {
    Planes r;
    u32 below = 0;
    UNROLL for (int i = 0; i < N; i++) r[i] = bit[i] ^ (below & where), below |= bit[i];
    return r;
  }
};

// 32 neighbours in an array.
template <class T> struct Lanes {
  static constexpr int S = sizeof(T);
  alignas(16) u32 words[8 * S];

  Lanes() = default;
  DEVICE Lanes(Planes<8 * S> r) {
    UNROLL for (int b = 0; b < S; b++) toPlanes(r.bit + 8 * b);
    UNROLL for (int i = 0; i < 2 * S; i++) {
      u32 four[4];
      UNROLL for (int b = 0; b < 4; b++) four[b] = r[8 * (b % S) + (4 * i + b) / S];
      turnBytes(four);
      UNROLL for (int b = 0; b < 4; b++) words[i + 2 * S * b] = four[b];
    }
  }
  DEVICE void load(const T *from) {
    UNROLL for (int i = 0; i < 2 * S; i++) ((uint4 *)words)[i] = __ldg((const uint4 *)from + i);
  }
  DEVICE Planes<8 * S> planes() const {
    Planes<8 * S> r;
    UNROLL for (int i = 0; i < 2 * S; i++) {
      u32 four[4] = {words[i], words[i + 2 * S], words[i + 4 * S], words[i + 6 * S]};
      turnBytes(four);
      UNROLL for (int b = 0; b < 4; b++) r[8 * (b % S) + (4 * i + b) / S] = four[b];
    }
    UNROLL for (int b = 0; b < S; b++) toPlanes(r.bit + 8 * b);
    return r;
  }
  static DEVICE void store(T *to, const Planes<8 * S> &r) {
    const Lanes x(r);
    UNROLL for (int i = 0; i < 2 * S; i++) ((uint4 *)to)[i] = ((const uint4 *)x.words)[i];
  }
};

}  // namespace far
