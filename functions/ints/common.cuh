// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the calls of the integer pass share. model.py says what each call computes, and how tables are laid out.
#pragma once
#include "../transpose.cuh"

namespace ints {

constexpr int HEAD = 128, GROUP = 128;

inline i64 tokensOf(const Card &c) { return c.config()["slots"].num() * c.config()["positions"].num(); }

// An int buffer of up to seven digits. Adding 128 to each signed digit makes them the bytes of a plain number.
struct Digits {
  i8 *p = nullptr;
  i64 n = 0;
  int count = 0;

  Digits() = default;
  Digits(Card &c, const Json &j, std::string_view role) {
    if (!j["bufs"].has(role)) return;
    const Json &name = j["bufs"][role];
    p = c.at<i8>(name), n = c.buffer(name).n, count = c.buffer(name).digits;
  }

  DEVICE i64 operator[](i64 at) const {
    i64 v = 0;
    for (int d = count - 1; d >= 0; d--) v = 256 * v + p[d * n + at];
    return v;
  }

  DEVICE void set(i64 at, i64 v) const {
    for (int d = 0; d < count; d++, v = (v + 128) >> 8) p[d * n + at] = v;
  }

  // Four consecutive entries.
  DEVICE void load(i64 at, i64 (&v)[4]) const {
    u32 w[2][4];
    UNROLL for (int d = 0; d < 8; d++) w[d / 4][d % 4] = (d < 7 && d < count ? *(const u32 *)(p + d * n + at) : 0) ^ 0x80808080;
    turnBytes(w[0]), turnBytes(w[1]);
    UNROLL for (int i = 0; i < 4; i++) v[i] = ((u64)w[1][i] << 32 | w[0][i]) - 0x8080808080808080;
  }

  template <class T> DEVICE void store(i64 at, const T (&v)[4]) const {
    UNROLL for (int d = 0; d < (int)sizeof(T); d += 4) {
      u32 w[4];
      UNROLL for (int i = 0; i < 4; i++) w[i] = (v[i] + 0x8080808080808080) >> 8 * d;
      turnBytes(w);
      UNROLL for (int k = 0; k < 4; k++) {
        if (d + k < count) *(u32 *)(p + (d + k) * n + at) = w[k] ^ 0x80808080;
      }
    }
  }
};

struct Field {
  int first, planes;
};

struct Table {
  u32 *p = nullptr;
  int width = 0, slots = 1, skip = 1, rows = 0;

  Table() = default;
  Table(Card &c, const Json &j, std::string_view role) {
    if (!j["bufs"].has(role)) return;
    const Json &layout = j["args"]["tables"][role];
    for (const Json &field : layout["fields"]) width += field.num();
    p = c.at<u32>(j["bufs"][role]), slots = layout["slots"].num(), skip = layout["skip"].num();
    rows = roundUp(slots * width, layout["align"].num(4));
  }

  // Where a run of 32 entries begins, in words. The rows from slots x width on must be written as 0.
  template <class T> HD T offset(T run) const { return (run / (slots * skip) * skip + run % skip) * rows + run / skip % slots * width; }

  // A list of the offsets of the runs up to this one.
  const u32 *starts(Card &c, int last) const {
    std::vector<u32> all;
    for (int run = 0; run <= last; run++) all.push_back(offset(run));
    return c.constant(all);
  }
};

// A missing field has no planes.
inline Field fieldOf(const Json &j, std::string_view role, std::string_view name) {
  int first = 0;
  for (const Json &field : j["args"]["tables"][role]["fields"]) {
    if (field.key == name) return {first, (int)field.num()};
    first += field.num();
  }
  return {first, 0};
}

// Writes a field of the run that begins at out, from one entry a thread. The whole warp calls this.
DEVICE void lay(u32 *out, Field field, u64 value) {
  for (int k = 0, lane = threadIdx.x & 31; k < field.planes; k += 32) {
    u32 w = turnBits(value >> k);
    if (k + lane < field.planes) out[field.first + k + lane] = w;
  }
}

DEVICE void layPadding(u32 *place, const Table &t) { lay(place, {t.slots * t.width, t.rows - t.slots * t.width}, 0); }

struct Root {
  u64 root, rest;
};

DEVICE u128 warpTotal(u128 x) {
  UNROLL for (int d = 16; d; d /= 2) x += (u128)__shfl_xor_sync(~0u, (u64)(x >> 64), d) << 64 | __shfl_xor_sync(~0u, (u64)x, d);
  return x;
}

DEVICE Root rootOf(u128 x) {
  u64 root = sqrt((u64)(x >> 64) * 0x1p64 + (u64)x);
#pragma unroll 1
  for (int i = 0; i < 1024 && (u128)root * root > x; i++) root--;
#pragma unroll 1
  for (int i = 0; i < 1024 && (u128)(root + 1) * (root + 1) <= x; i++) root++;
  return {root, (u64)x - root * root};
}

// Fits y into its bits, and returns the excess.
DEVICE int clamp(int &y, int bits, int top) {
  int cell = y >> (bits - top), excess = cell - min(max(cell, 0), (1 << top) - 1);
  y -= excess << (bits - top);
  return excess;
}

// A curve (settings.py, place_curve) on the host, for making tables of its values.
struct Curve {
  int low, over, under, width;
  int digits, free;  // how many planes come before the gates, and before the first that a gate reads
  i64 offset;
  std::vector<std::vector<i64>> gates, forms;
  std::vector<std::vector<int>> inputs;  // the planes that each gate reads

  explicit Curve(const Json &j) : offset(j["offset"].num()) {
    low = j["fields"]["low"].num(), over = j["fields"]["over"].num(), under = j["fields"]["under"].num();
    for (const Json &gate : j["gates"]) gates.push_back(gate.nums());
    for (const Json &form : j["forms"]) forms.push_back(form.nums());
    digits = low + 2 + over + under, width = digits + gates.size();
    free = low;
    for (auto &gate : gates) {
      inputs.emplace_back();
      for (int i = 0; i + 1 < (int)gate.size(); i++) {
        if (gate[i + 1]) inputs.back().push_back(i), free = std::min(free, i);
      }
    }
    REQUIRE(gates.size() < 64 && width <= 128);
  }

  // The planes before the gates, of an argument that has its offset.
  static HD u64 digitsOf(i64 x, int low, int over) {
    i64 window = x >> low;
    u64 far = window > 0 ? 4 * window - 3 : window < 0 ? ~window << (2 + over) | 2 : 0;
    return (x & ((1ll << low) - 1)) | far << low;
  }

  u128 planes(i64 x) const {
    u128 all = digitsOf(x + offset, low, over);
    for (size_t g = 0; g < gates.size(); g++) {
      i64 total = gates[g][0];
      for (int i : inputs[g]) total += (i64)(all >> i & 1) * gates[g][i + 1];
      all |= (u128)(total >> 1 & 1) << (digits + g);
    }
    return all;
  }

  i64 value(u128 planes, int form = 0) const { return apply(forms[form], planes); }

  static i64 apply(const std::vector<i64> &form, u128 planes) {
    i64 total = form[0];
    for (size_t i = 1; i < form.size(); i++, planes >>= 1) total += (i64)(planes & 1) * form[i];
    return total;
  }
};

#ifdef LONG
namespace spread {
Step project(Card &c, const Json &j), attend(Card &c, const Json &j);
}

#endif
}  // namespace ints
