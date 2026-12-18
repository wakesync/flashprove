// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The widths of FUNCTION.md. format.py reads this file too, and gadgets.py says what the numbers mean.
#pragma once

namespace super {

struct Round { int total, cut; };
struct Clamp { int total, cut, bits; };
struct Cut { long point, size, grain, top, shift, cap; };
struct Box { int bits, held, excess, middle; };
struct Silu { int total, cut, slope, marks, shift, held; };
struct End { int lengthCut, root, bits, cut, plus; };
struct Curve { int total, point, unit, pieces, closer; };
struct Doubling { int point, low, high, held, coarse, bits; };
struct Root { int bits, cut; };
struct Braid { int spare[4]; };
struct Rectifier { int total, top, coarse, fine; };
using Mirror = Rectifier;

constexpr int HEAD = 128;
constexpr int CHANNELS = 64;
constexpr int STATES = 128;
constexpr int TAPS = 4;
constexpr int LONGEST = 1024;  // of a short text. For a longer one, a few words are wider.
enum { VERY_LONGEST = 8192 };
constexpr int CURVE_GRID = 12;

constexpr int EMBEDDING = 22;
constexpr int LOGIT = 15;
constexpr int EPSILON = 100000;
constexpr int START = 34;  // The first stream's sums count 2^-START.
constexpr Cut AFTER_WIDE{54, 47, 35184372088832, 25, 37, 18};
constexpr Cut AFTER_NARROW{42, 47, 2147483648, 24, 29, 18};
constexpr Cut AFTER_EXPERTS{44, 47, 8589934592, 29, 35, 18};
constexpr Box STREAM{14, 2, 5, 8194};
constexpr int INPUT = 12;  // So many of the stream's highest bits
constexpr int CODE_BYTES = 3;  // make so many features.

constexpr Silu X_CONV{38, 21, 7, 15, 2, 14};
constexpr Silu FINER_CONV{38, 21, 7, 18, 2, 15};
constexpr Silu BC_CONV{38, 18, 7, 37, 6, 18};
constexpr Silu GATE{29, 10, 6, 15, 2, 16};
constexpr Silu FINER_GATE{29, 9, 7, 22, 4, 16};
constexpr int CONV_POINT = 30;  // of the curves' arguments
constexpr int GATE_POINT = 19;
constexpr int BC_UNIT = 13;
constexpr int CONV_BIAS = 12;
constexpr int STATE_LENGTH = 2040;  // of B
constexpr int C_FINER = 2;
constexpr int STATE_SHIFT = 15;

constexpr Curve LOG_STEP{28, 18, 22, 51, 0};
constexpr int RATE = 4;
constexpr Doubling DECAY{22, -17, 5, 1, 5, 9};
constexpr Doubling WEIGHT{22, -6, 18, 0, 6, 11};
constexpr Doubling GAIN{22, 0, 29, 1, 7, 12};
constexpr int BUCKET = 8;
constexpr int TOTAL_BITS = 38;
constexpr int FULL = 12;  // sixteenths of 2^TOTAL_BITS
constexpr int SURFACE = 44;
constexpr int GAIN_OCTAVES = 22;
constexpr int GAIN_BITS = 42;
constexpr int SKIP = 19;
constexpr int SKIP_BITS = 44;  // of the skip over the gain

constexpr int Y_CUT = 30;
constexpr int GATED = 55;
constexpr Root HEAD_ROOT{52, 6};
constexpr int LENGTH_UNIT = 16;
constexpr Root GROUP_ROOT{63, 0};
constexpr int INVERSE = 63;
constexpr int INVERSE_BITS = 53;
constexpr End WIDE{35, 256, 22, 37, 0};
constexpr End NARROW{35, 181, 15, 42, 1};

constexpr Clamp QUERY{23, 9, 11};
constexpr Clamp KEY{39, 18, 12};
constexpr Clamp VALUE{39, 18, 14};
constexpr int GAP = 31;        // Two scores differ by less than 2^GAP.
constexpr int FALL_STEP = 17;  // A key's weight falls in so many steps of 2^FALL_STEP,
constexpr int FALL_STEPS = 15;
constexpr int FALL_READ = 7;   // within which it reads so many bits and gates.
constexpr int FALL_GATES = 17;  // The last is 0.
constexpr int FALL_BITS = 22;
constexpr int ROW_BITS = 10;   // of LONGEST
constexpr int AVERAGE = 41;
constexpr Round MIXED{55, 41};

constexpr Cut LATENT{0, 31, 44302336, 26, 31, 13};
constexpr Box LATENT_BOX{11, 3, 5, 1024};
constexpr Mirror ROUTED{20, 20, 8, 5};
constexpr Curve SIGMOID{42, 33, 30, 73, 8};
constexpr int BONUS = 8;
constexpr int MARGIN = 41;
constexpr int EXPERT_SCALE = 10;
constexpr int RATIO = 24;
constexpr int RATIO_BITS = 40;
constexpr Round SHARE{62, 43};
constexpr int TOP_GRADE = 16;  // so that a neuron times its grade has three bytes
constexpr Clamp GATHERED{62, 25, 22};
constexpr Braid BRAID{3, -1, 2, -1};
constexpr Rectifier SHARED{23, 21, 8, 6};
constexpr int LINK = 16;
constexpr int CHAINED = 1919;  // the largest size that a chain with this link holds

}  // namespace super
