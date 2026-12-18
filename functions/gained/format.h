// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The widths of FUNCTION.md. format.py reads this file too.
#pragma once
#include "../super/format.h"

namespace gained {

using super::Box, super::Cut, super::Root, super::Silu;

constexpr int BLOCK = 256;  // of the Hadamard matrix
constexpr int PART = 128;   // of a head
constexpr int INNER = 11;   // So many of the inner stream's highest bits make two features.
constexpr int SUM = 23;     // bits of a sum on features
constexpr int HEAD_SCALE = 4;  // A line of q, k or v has a scale up to 2^HEAD_SCALE,
constexpr int GATE_SCALE = 3;  // and a gate's up to this.

constexpr Cut CUT{7, 63, 8796093022208, 35, 45, 28};  // A gain of 2^point keeps a channel.
constexpr Box STREAM{14, 4, 8, 8194};
constexpr Root LENGTH{63, 0};
constexpr int LOUD = 46;    // An update whose length passes 2^LOUD is left out.
constexpr int TARGET = 53;
constexpr int GROWTH = 27;  // bits of the update's factor
constexpr int UPDATE = 47;  // bits of its sums
constexpr int TURNED = 22;
constexpr int LIFT = 32;    // of the embedding's factor

constexpr Root TRUE_LENGTH{33, 0};
constexpr int TRUE_TARGET = 46;
constexpr int FACTOR = 14;  // on the gates: its highest bits on their sums,
constexpr int SHARE = 9;    // and the rest, of so many bits, on their input
constexpr int HEAD_FACTOR = 13;
constexpr int HEAD_SHIFT = 12;

constexpr Root HEAD_LENGTH{36, 6};
constexpr int LEAST_WEIGHT = 4096;  // of a channel in a head's norm
constexpr int AMPLITUDE = 1024;
constexpr int REACH = 5792;  // the longest q or k, before it is rounded
constexpr int VALUE_REACH = 2900;
constexpr int VALUE_RMS = 128;
constexpr int Q_SHIFT = 32;
constexpr int K_SHIFT = 38;
constexpr int V_SHIFT = 26;
constexpr int GAP = 27;
constexpr int STEP = 19;     // 2^STEP of a score are a step of super's Falling
constexpr int AVERAGE = 25;  // and the bits of a position
constexpr int FINER = 3;     // o has so many more bits than v

constexpr Silu GATE{31, 12, 7, 10, 0, 14};
constexpr int GATE_UNIT = 8;
constexpr int H_SHIFT = 21;

constexpr int CAP_TOTAL = 36;
constexpr int CAP_CUT = 14;
constexpr int CAP_UNIT = 12;
constexpr int CAP_SLOPE = 8;
constexpr int CAP_MARKS = 15;
constexpr int CAP_READ = 12;
constexpr int GATE_MARKS = 16;  // of Falling

}  // namespace gained
