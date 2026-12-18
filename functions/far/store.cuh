// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the calls of the run share: queries, keys and references by head (CALLS.md).
//
#pragma once
#include "rungs.cuh"

#include <utility>

#include "push.cuh"

namespace far {

constexpr int DEPTH = CutProduct::DEPTH, FINE_BY = FINE - 27, COARSE_BY = CELL - 27;
constexpr u32 NO_SOURCE = 1 << 16, TOP_ZERO = 1 << 16;

// In each square, the key that lies at a line. A product's thread then has the labels that lie side by side.
HD int keyAt(int line) { return cellAt((line & ~56) | (line & 8) << 2 | (line & 48) >> 1); }
HD int lineOf(int key) {
  const int place = key / BUNDLE * BUNDLE + key % 32 * 4 + key % BUNDLE / 32;
  return (place & ~56) | (place & 32) >> 2 | (place & 24) << 1;
}

// A live unit. Its keys are those of a *family*, which is a layer's own source.
struct Unit {
  int number;  // seat x layers + layer
  int room;    // its number among the units that may be live
  int family;
};

// Here tokens lie in the order of their positions, request after request.
struct Held {
  int tokens, length, chunk, g, pitch;  // the last counts a family's lines
  u16 *q;                               // [room][token][128]
  u32 *tops;                            // [room][token]
  u16 *keys;                            // [family][line][DEPTH]
  float *longest;                       // [family][a request's first chunk], squared
  int topWords;                         // of each, in the total program
  float *largest;                       // [family][the same][128], in the total program
  int *owners;                          // by chunk, its request's first chunk

  HD const u16 *query(const Unit &u, int token) const { return q + (i64(u.room) * tokens + token) * HEAD; }
  HD const u16 *key(const Unit &u, int token) const { return keys + (i64(u.family) * pitch + lineOf(token)) * DEPTH; }
  HD int top(const Unit &u, int token) const { return largest ? *longTop(u, token) : tops[i64(u.room) * tokens + token] - TOP_ZERO; }
  HD const u32 *longTop(const Unit &u, int token) const { return tops + (i64(u.room) * tokens + token) * Total::WORDS; }
  HD int bands() const { return tokens / g; }
  DEVICE int firstBlock(int band, bool far) const { return (far ? owners[band * g / chunk] : band * g / chunk) * (chunk / g); }
  DEVICE float &longestFor(int family, int token) const { return longest[family * (tokens / chunk) + owners[token / chunk]]; }

  // Whether the product's cuts give a row's scores, and in the total program all its products are under 1,024. A lane has four entries.
  DEVICE bool isSafe(const Unit &u, int token, uint2 four) const {
    float square = 0, most = 0;
    UNROLL for (int i = 0; i < 4; i++) {
      const float x = fabsf(fromBits((i < 2 ? four.x : four.y) >> i % 2 * 16 & 0xffff));
      square += x * x;
      if (largest) most = fmaxf(most, x * largest[(u.family * (tokens / chunk) + owners[token / chunk]) * HEAD + threadIdx.x % 32 * 4 + i]);
    }
    for (int mask = 16; mask; mask /= 2) square += __shfl_xor_sync(~0u, square, mask);
    const float keys = longestFor(u.family, token);
    bool safe = square * keys < 3990.f * 3990.f && most < 1024 && keys < 0x1p120f;
    if (const int i = threadIdx.x % 32; largest && i < Total::WORDS) {
      const u32 *top = longTop(u, token), below = top[Total::WORDS - 1] == 1;
      safe &= i == 0 ? top[0] + (below << 16) < 1 << 16 : i + 1 < Total::WORDS ? top[i] == -below : top[i] == 2 - below;
    }
    return __all_sync(~0u, safe);
  }

  // The fine and the coarse score, term by term.
  DEVICE int2 scores(const Unit &u, int row, int token) const {
    const u16 *x = query(u, row), *y = key(u, token);
    int2 sums{};
#pragma unroll 1
    for (int d = 0; d < HEAD; d++) {
      const float product = fromBits(x[d]) * fromBits(y[2 * d / 15 * 16 + 2 * d % 15]);
      sums.x += (int)roundf(product * (1 << FINE - 3)), sums.y += (int)roundf(product * (1 << CELL - 3));
    }
    return sums;
  }
};

struct Store : Held {
  int layers, seats, sources;
  std::vector<int> rooms, mayBeFar, families;  // by unit (or -1), by unit, and each layer's first
  bool onHost;                                 // the queries
  int counts[2];                               // of units that may be near only, or far
  std::vector<int> chunks;                     // the place of each slot's chunk
  std::vector<Unit> live[2];                   // in this batch, by family
  std::vector<int> firstChunks, alive;         // in this batch: owners, and the bands that have pairs

  int firstBlock(int band, bool far) const { return (far ? firstChunks[band * g / chunk] : band * g / chunk) * (chunk / g); }

  int placeOfBand(int band) const { return band < 0 ? band : chunks[band * g / chunk] * (chunk / g) + band % (chunk / g); }
};

// Deals out a raw buffer's memory.
struct Keeper {
  Card &c;
  const Json &buffer;
  size_t used = 0;

  template <class T> void place(T *&array, i64 n) {
    const size_t start = std::exchange(used, used + roundUp(n * sizeof(T), 1024));
    array = (T *)((char *)c.hold(buffer, used) + start);
  }
};

// A unit's number among those that a buffer of this key holds, or -1.
inline std::vector<int> roomsOf(const Card &c, const char *key, int seats, int first, int layers) {
  std::vector<int> rooms;
  const std::vector<i64> live = c.config()["live"][key].nums();
  for (int i = 0, n = 0; i < seats * layers; i++)
    rooms.push_back(!c.config()["live"].has(key) || std::ranges::count(live, i / layers * c.config()["layers"].num() + first + i % layers) ? n++ : -1);
  return rooms;
}

}  // namespace far
