// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the state-space calls share. The numbers are those of scan_format.py.
#pragma once
#include "../exact/cells.cuh"
#include "../shared/planes.cuh"

namespace exact {

constexpr int CHANNELS = 64, STATES = 128, TAPS = 4, BUCKET = 8, WINDOWS = 3, LEAST = -40, WHOLE_BITS = 14;
constexpr int UP_GRID = -13, DOWN_GRID = -14, QUERY_GRID = -11 - BUCKET;
constexpr int GATED_KEY = 26, GATED_UNIT = unitOf(STORE) + 4 * GATED_KEY;  // The keys of g begin further up.

DEVICE u32 gatedBf16(Cell cell) { return __float_as_uint(Numbers(STORE, cell).size * __uint_as_float((4 * cell.key + unitOf(STORE) + 127) << 23)) >> 16; }

struct ScanShape {
  int slots, positions, groups, heads, own;  // the last: heads of a group

  ScanShape() = default;
  explicit ScanShape(const Card &c)
      : slots(c.config()["slots"].num(1)), positions(c.config()["positions"].num()), groups(c.config()["groups"].num()),
        heads(c.config()["scan_heads"].num()), own(heads / groups) {
    const Json &scan = c.config()["scan"];
    REQUIRE(positions % 32 == 0 && own % 2 == 0 && own * groups == heads);
    REQUIRE(scan["bucket"].num() == BUCKET && scan["windows"].num() == WINDOWS && scan["least"].num() == LEAST && scan["whole"].num() == WHOLE_BITS);
  }
  HD int tokens() const { return slots * positions; }
  HD u32 word(u32 token, u32 head) const { return (token / 32 * heads + head) * 32 + token % 32; }
  HD u32 side(u32 token, u32 group, u32 side) const { return (2 * token + side) * groups + group; }
};

// The pass's lists. Absent ones are null.
struct ScanLists {
  u32 *key, *query, *down, *floor;

  ScanLists() = default;
  ScanLists(Card &c, const Json &b) {
    auto list = [&](const char *role) { return b.has(role) ? c.at<u32>(b[role]) : nullptr; };
    key = list("key"), query = list("query"), down = list("down"), floor = list("floor");
  }
  DEVICE int jump(u32 i) const { return min(query[i] >> 24, WINDOWS); }
};

// Attached to B and C: so many groups at the end are the frame's padding.
struct IdleGroups {
  int count = 0;
};

// A table whose items have a plane for each bit of their fields. Some items share a place.
struct BitTable {
  u32 *rows;
  u32 width, abreast;

  BitTable() = default;
  BitTable(Card &c, const Json &name, i64 items, u32 width) : rows(c.at<u32>(name)), width(width), abreast(1) {
    while (items % abreast || items / abreast * roundUp(abreast * width, 4) != c.buffer(name).n) REQUIRE(++abreast <= 384);
  }
  DEVICE u32 *at(u32 item) const { return rows + u64(item / abreast) * ((abreast * width + 3) & ~3u) + item % abreast * width; }
};

// A warp writes an item.
struct BitWriter {
  u32 *to, left;
  u128 held = 0;
  int count = 0;

  DEVICE BitWriter(const BitTable &t, u32 item) : to(t.at(item) + threadIdx.x % 32), left(t.width + ((item + 1) % t.abreast ? 0 : -t.abreast * t.width % 4)) {}
  DEVICE void put(u64 x, int n) {
    for (held |= u128(x) << count, count += n; count >= 32; count -= 32) *to = turnBits(u32(held)), to += 32, left -= 32, held >>= 32;
  }
  DEVICE void hot(u32 state, int n) {
    for (state--; n > 0; n -= 32, state -= 32) put(__funnelshift_lc(0, 1, state), min(n, 32));
  }
  DEVICE void end() {
    if (const u32 plane = turnBits(u32(held)), lane = threadIdx.x % 32; lane < left) *to = plane;
    if (threadIdx.x % 32 + 32 < left) to[32] = 0;
  }
};

using Wholes = floats::Digits<15>;  // B and C

}  // namespace exact
