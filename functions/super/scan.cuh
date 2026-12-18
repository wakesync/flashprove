// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the scan's kernels share.
#pragma once
#include "gadgets.cuh"

namespace super {

// A head's words lie on (text, span, head, position in the span).
struct Shape {
  int texts, positions, heads, groups;
  Far far;

  Shape() = default;
  explicit Shape(Card &c, const Json &j = {})
      : texts(c.config()["slots"].num()), positions(c.config()["positions"].num()), heads(c.config()["heads"].num()),
        groups(c.config()["groups"].num()), far(c, j) {
    REQUIRE(!far.chunks || (texts == 2 && groups == c.cards));
  }

  // A *unit* is one group of one request.
  HD int units() const { return texts * groups / (far.chunks ? far.chunks : 1); }
  HD int length() const { return positions * (far.chunks ? far.chunks : 1); }
  // The token and the group's place.
  DEVICE int2 place(int unit, int position) const {
    if (!far.chunks) return {unit / groups * positions + position, unit % groups};
    const int number = unit * far.chunks + position / positions;
    return {far.slot(number) * positions + position % positions, far.group(number)};
  }

  HD int words() const { return texts * positions * heads; }
  DEVICE int word(u32 token, int head) const { return (token / 32 * heads + head) * 32 + token % 32; }
  DEVICE int groupWord(u32 token, int group) const { return (token / 32 * groups + group) * 32 + token % 32; }
  DEVICE i64 state(int token, int group) const { return ((i64)token * groups + group) * 2 * STATES; }
};

// A token's near weight, its jump (0, 1, or 2 for more) and its far weight.
template <int FINE> struct Weighing {
  static constexpr int NEAR = WEIGHT.high + FINE;
  Unsigned<FINE ? 64 : 32> note;

  DEVICE u32 near() const { return note % (1 << NEAR); }
  DEVICE u32 far() const { return note >> (NEAR + 2); }
  DEVICE u32 jump() const { return note >> NEAR & 3; }
};
using Weight = Weighing<0>;

// States are doubles in units of the least double, with 2^52 added. They stay under 2^53, so they are exact and their bits
// are their values. There are two: the one that tokens read now, and the one that the next bucket will start from.
constexpr double LEAST = 0x1p-1074, ZERO = 0x1p52 * LEAST;

DEVICE u64 bits(double v) { return __double_as_longlong(v); }
DEVICE double tiny(u32 v) { return __hiloint2double(0, v); }
DEVICE double toDouble(i32 v) { return __hiloint2double(0x43300000, v ^ 0x80000000) - 0x1.000008p52; }

DEVICE void update(double &now, double &later, int jump, double b, double2 weighed) {
  now = fma(b, weighed.x, jump == 0 ? now : jump == 1 ? later : ZERO);
  later = fma(b, weighed.y, jump == 0 ? later : ZERO);
}

// The same work for every jump, in code of its own. The empty asm keeps the three cases apart.
DEVICE void byJump(u32 jump, auto step) {
  auto apart = [&](int jump) {
    asm volatile("// %0" ::"r"(jump) : "memory");
    step(jump);
    asm volatile("// %0" ::"r"(jump) : "memory");
  };
  jump == 0 ? apart(0) : jump == 1 ? apart(1) : apart(2);
}

}  // namespace super
