// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The curves that give a step, a decay and a pair's factors (scan_model.py).
#pragma once
#include "scan.cuh"

namespace exact {
namespace {

constexpr int LOG = 20, FAINT = -30, FULL = 5, DEPTH = 18 - FAINT, POWERS = 13, KEYS = 63, JUMPS = (BUCKET + (1 << FULL)) / BUCKET;
constexpr u64 WHOLE_BUCKET = (u64)BUCKET << DEPTH, LOST = WINDOWS * WHOLE_BUCKET;

struct Curve {
  const i64 *coefs;
  int count, places, degree, width = 0;
  struct {
    int read, cut, raised, bits;
  } steps[3];

  Curve(Card &c, const Json &j) : count(j["coefs"][0].size()), places(j["places"].num()), degree(j["steps"].size()) {
    std::vector<i64> all;
    for (const Json &row : j["coefs"]) std::ranges::copy(row.nums(), std::back_inserter(all));
    coefs = c.constant(all), REQUIRE(degree <= 3 && count <= 64);
    for (int i = 0; i < degree; i++) {
      const auto x = j["steps"][i].nums();
      steps[i] = {int(x[0]), int(x[1]), int(x[2]), int(x[3])}, width += x[3], REQUIRE(x[3] < 63);
    }
  }

  DEVICE int run(int piece, u32 r, BitWriter *out = nullptr) const {
    i64 q = __ldg(coefs + piece);
    UNROLL for (int i = 0; i < 3 && i < degree; i++) {
      const auto [read, cut, raised, bits] = steps[i];
      const i64 a = q * (r >> (places - read)) + (__ldg(coefs + (i + 1) * count + piece) << read) + ((2ll * raised + 1) << (cut - 1));
      if (out) out->put(a, bits);
      q = (a >> cut) - raised;
    }
    return q;
  }
  DEVICE int pieceOf(int log) const { return (log & (1 << LOG) - 1) >> places; }
  DEVICE u32 rest(int log) const { return log & (1 << places) - 1; }
  DEVICE int at(int log, BitWriter *out = nullptr) const { return run(pieceOf(log), rest(log), out); }
};

DEVICE int heldOctave(int log) { return min(max(log >> LOG, FAINT - 1), FULL); }
DEVICE int keyOctave(int log) { return min(u32((log >> LOG) - LEAST), KEYS - 1); }

// A *place* is r, and above it 16 piece + e.
struct Stepping {
  Curve step, decay, up, down, query;
  const u16 *bias;
  const u64 *rates;
  const int2 *starts;  // of the pieces of t, with 16 piece + e
  int pieces, octaves;

  Stepping(Card &c, const Json &b, const Json &scan)
      : step(c, scan["step"]), decay(c, scan["decay"]), up(c, scan["up"]), down(c, scan["down"]), query(c, scan["query"]),
        bias(c.at<u16>(b["bias"])), rates(c.at<u64>(b["rate"])), octaves(scan["octaves"].num()) {
    std::vector<std::pair<int, int>> all;
    for (int piece = 0; piece < step.count; piece++)
      for (int e = 0, own = scan["widths"][piece].num(); e < POWERS; e++)
        if (own < 0 ? e >= 2 : e == own) all.emplace_back(scan["bases"][piece].num() * (1 << e), 16 * piece + e);
    std::ranges::sort(all);
    starts = (const int2 *)c.constant(all), pieces = all.size();
    REQUIRE(scan["log"].num() == LOG && scan["faint"].num() == FAINT && scan["full"].num() == FULL && step.places == 22 && pieces <= 128);
  }

  // t comes without its bias, and leaves without its piece's start. Returns the piece's rank.
  DEVICE int find(Long &t, int head, u32 &place) const {
    const Number<1> more = fromBf16(bias[head]);
    t.add((i64)(i32)more.m.w[0] * octaves, more.e - 23);
    const int whole = t.length() > 20 ? t.fill() ^ INT_MAX : t.window(0);
    int found = 0;
    for (int d = 64; d; d /= 2) found += found + d < pieces && starts[found + d].x <= whole ? d : 0;
    t.add(-starts[found].x, 0);
    place = (found && found < pieces - 1 ? t.window(starts[found].y % 16 - step.places) : 0) | starts[found].y << 22;
    return found;
  }
  DEVICE int log(u32 place, BitWriter *out = nullptr) const { return step.run(place >> 26, place % (1 << 22), out) + ((place >> 22 & 15) << LOG); }
  DEVICE int rated(int log, int head) const {
    UNROLL for (int i = 0; i < 4; i++) log += fromBf16(rates[head] >> 16 * i).window(-LOG);
    return log;
  }
  DEVICE u64 decayAt(u32 place, int head) const {
    const int all = rated(log(place), head), held = heldOctave(all);
    return held == FULL ? LOST : decay.at(all) * (1ull << (held + 1 - FAINT) >> 1);
  }
  DEVICE u32 queryAt(int depth, BitWriter *out = nullptr) const { return query.at(depth, out) << (BUCKET - 1 - (depth >> LOG)); }
};

}  // namespace
}  // namespace exact
