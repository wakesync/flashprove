// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Attention's sizes, the curve's cells, and the step from the sums of P v to o.
#pragma once
#include "contract.cuh"

#include "../tiles.h"
#include "sixteen.cuh"

namespace ints {

using Word = unsigned long long;
constexpr int TIES_AT = 40, DIGITS = 3, PIECE = 64 * 128;  // The last is a digit of P for 64 positions and 128 keys.

// A band is 128 positions, and a block a band of queries with one of keys. Head h has the key head h % keyHeads.
struct Sizes {
  int slots, positions, heads, keyHeads;
  int stored;  // the heads in a row of k and v, which may repeat
  Tiles tiles;

  HD int bands() const { return (positions + 127) / 128; }
  HD int word(int slot, int head, int position) const { return (slot * heads + head) * 128 * bands() + position; }
  HD int firstKeys(int band) const { return tiles.firstKey(4 * band) / 4; }
  HD int before(int band) const { return band * (band + 1) / 2 - tiles.skipped(4 * band) / 16; }
  HD int block(int slot, int band, int keys) const { return slot * before(bands()) + before(band) + keys - firstKeys(band); }
};

// The curve has a cell for the top, then those of its window, and then as many for what lies past it.
struct Cells {
  int shift = 0, count, past;

  Cells() = default;
  Cells(int shift, int count, int past) : shift(shift), count(count), past(past) {}
  explicit Cells(const Curve &curve) {
    while (shift < curve.free && !curve.forms[0][shift + 1] && !curve.forms[1][shift + 1]) shift++;
    past = count = 1 << (curve.low - shift);
    REQUIRE(curve.low < 31 && curve.offset == -1);
    for (auto *forms : {&curve.gates, &curve.forms})
      for (auto &form : *forms)
        for (int i = 0; i < curve.over; i++) REQUIRE(!form[curve.low + 3 + i]);
  }
};

constexpr int MOST_CELLS = 2048;

// What the kernels look up by cell.
struct Lists {
  static constexpr int TOP_AT = 27;
  Cells cells;
  std::vector<u32> weights;  // P, and that bit for the top
  std::vector<u64> planes;   // The code's byte and its two nibbles; from bit 32 on the two flags and the gates.

  Lists(const Curve &curve, const std::vector<i64> &steps) : cells(curve) {
    REQUIRE(cells.count <= MOST_CELLS && curve.gates.size() <= 30);
    for (i64 i = 0; i <= 2 * cells.count; i++) {
      const u128 x = curve.planes(i << cells.shift);
      const u32 coarse = curve.value(x, 0), fine = curve.value(x, 1), step = std::ranges::find(steps, coarse) - steps.begin();
      REQUIRE(step < 8 || !coarse);
      weights.push_back(coarse * fine | !i << TOP_AT);
      const u64 listed = u32(x >> curve.low) % 4 + 4 * u32(x >> curve.digits);
      planes.push_back(fine % 256 | step << 8 | ((fine + 128) / 256 + 4 * !i) << 12 | listed << 32);
    }
  }

  // For a curve in cells. From bit 32 on are the pinned planes, the code, the top's mark and the gates.
  static constexpr int PINS = 5;
  Lists(const Json &curve, const std::vector<i64> &steps, int cell) : cells(cell - 6, curve["units"].size() << 6, 64 << curve["pins"].num()) {
    const int gap = curve["fields"]["gap"].num(), code = curve["fields"]["code"].num();
    REQUIRE(cells.count <= MOST_CELLS && cells.past <= MOST_CELLS && steps.size() != 8 && cell + PINS <= gap);
    for (int i = 0; i <= cells.count + cells.past; i++) {
      const bool near = i <= cells.count;
      const u64 y = near ? curve["units"][std::max(i - 1, 0) / 64][0].num() : 0, pinned = near ? curve["units"][std::max(i - 1, 0) / 64][1].num() : 0;
      u128 x = u128(near ? (i - 1 & 63) + 64 * pinned : i - 1 - cells.count) << cells.shift | u128(y | !i << code) << gap;
      for (int at = gap + code + 1; const Json &gate : curve["gates"]) x |= u128(Curve::apply(gate.nums(), x) >> 1) << at++;
      const i64 coarse = Curve::apply(curve["forms"][0].nums(), x), fine = Curve::apply(curve["forms"][1].nums(), x);
      const u32 step = std::ranges::find(steps, coarse) - steps.begin();
      REQUIRE(!(coarse * fine >> TOP_AT));
      weights.push_back(coarse * fine | !i << TOP_AT);
      planes.push_back((fine & 255) | step % 16 << 8 | ((fine + 128) / 256 + 4 * !i + step / 16 * 8) << 12 | (pinned | u64(x >> gap) << PINS) << 32);
    }
  }
};

// From the sums of P v to o. A warp has 16 positions and half of a head, and a thread 16 coordinates of two positions.
struct Average {
  static constexpr u64 WIDE_BIAS = (u64)BIAS << 32 | BIAS;
  using Room = uint4[17];  // a thread's, for a run's planes

  struct Planes : Table {
    const uint4 *runs;  // For every two runs of a token, each one's start and its length with any padding.
    u32 pitch;
  };

  Sizes size;
  const Word *multipliers;
  Digits mix, o;
  Planes rest, code;

  template <class Sum> DEVICE void finish(u32 slot, u32 head, u32 half, u32 position, u32 thread, Room *shared, Sum biased) const {
    const u32 lane = thread % 32, shift = rest.width, firstRun = 4 * head + 2 * half;
    const i64 token = slot * size.positions + position;
    const Word *m = multipliers + size.word(slot, head, position + lane / 4), factors[2] = {__ldg(m), __ldg(m + 8)};
    const uint4 restRuns = __ldg(rest.runs + firstRun / 2), codeRuns = __ldg(code.runs + firstRun / 2);
    u32 words[2][32];
    UNROLL for (int i = 0; i < 32; i++) {
      const u64 sum = biased(i);
      words[0][i] = sum, words[1][i] = sum >> 32;
    }
    UNROLL for (int e = 0; e < 2; e++) {
      const i64 at = (token + 8 * e + lane / 4) * size.heads * HEAD + 32 * firstRun + lane % 4 * 16;
      const u64 offset = (65537ull << (shift - 1)) - factors[e] * WIDE_BIAS;
      u32 low[16], high[16], codes[16];
      UNROLL for (int i = 0; i < 16; i++) {
        const u64 y = factors[e] * ((u64)(high[i] = words[1][16 * e + i]) << 32 | (low[i] = words[0][16 * e + i])) + offset;
        codes[i] = y >> shift, words[0][16 * e + i] = y, words[1][16 * e + i] = y >> 32;
      }
      storeBytes(mix.p + at, mix.n, mix.count, low), storeBytes(mix.p + at + 4 * mix.n, mix.n, min(mix.count - 4, 3), high);
      storeBytes(o.p + at, o.n, 2, codes);
    }

    // Of two neighbouring threads, each gets the run of one position.
    sortBytes(words[0]), sortBytes(words[1]);
    UNROLL for (int i = 0; i < 64; i += 4) {
      if (i == 56 && shift <= 40) break;
      u32 *w = words[i / 32] + i % 32;
      if (i % 8 == 0) toPlanes(w);
      shared[thread][i / 4] = {exchange<16>(w[0], 1), exchange<16>(w[1], 1), exchange<16>(w[2], 1), exchange<16>(w[3], 1)};
    }
    __syncwarp();
    auto write = [&](const Planes &t, uint4 runs, u32 first) {
#pragma unroll 1
      for (u32 k = lane; k < runs.y + runs.w; k += 32) {
        const u32 run = k >= runs.y, plane = k - run * runs.y, mask = plane < t.width ? ~0u : 0;
        const u32 *from = (const u32 *)shared[thread - lane + 2 * run] + ((first + plane) & mask);
        u32 *out = t.p + token * t.pitch + (run ? runs.z : runs.x) + plane, got[16];
        UNROLL for (int i = 0; i < 16; i++) got[i] = from[68 * (i % 8 * 4 + i / 8)];
        UNROLL for (int i = 0; i < 16; i++) __stcs(out + i * t.pitch, got[i] & mask);
      }
    };
    write(rest, restRuns, 0), write(code, codeRuns, shift);
    __syncwarp();
  }
};

}  // namespace ints
