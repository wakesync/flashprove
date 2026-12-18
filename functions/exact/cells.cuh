// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The cells of gadgets.py. Kinds may be known at compile time.
#pragma once
#include "numbers.cuh"
#ifdef HYBRID
#include "../hybrid/sigmoid.h"
#endif

namespace exact {

enum Kind { SIGN, FRACTION, STORE, EXP, GATE, IF_HYBRID(SQUARE, SIGMOID, EITHER, WHOLE) };

constexpr int LARGEST = 1020;                            // the size of the largest store
constexpr int EXP_DEAD = 144, EXP_MASKED = 152;          // keys
constexpr int GATE_LARGE = 32, GATE_HUGE = 64, GATE_DEAD = 65;
constexpr int SQUARE_KEYS = 7, SQUARE_HUGE = 4096, SQUARE_UNIT = -20;

HD constexpr int unitOf(Kind kind) { return kind == STORE ? -134 : kind == EXP ? -8 : kind == GATE ? -144 : IF_HYBRID(kind == SQUARE ? SQUARE_UNIT : kind == SIGMOID ? -13 :) 0; }
HD constexpr int edgeUnitOf(Kind kind) { return kind == GATE ? 11 : 0; }
HD constexpr int lineUnitOf(Kind kind) { return kind == FRACTION ? 0 : IF_HYBRID(kind == SIGMOID ? -13 : kind == WHOLE ? -1 :) -8; }

// curves.json, and the tables that follow from it.
struct Curves {
  static constexpr int GATES = 10, STEPS = 14, PIECES = 40, FIRST_QUARTER = -396, QUARTERS = 64 - FIRST_QUARTER;
  int gates[GATES][3] = {{0, 7, 8}, {5, 6, 9}, {0, 5, 8}, {0, 6, 8}, {0, 6, 7}, {0, -6, -8}, {0, 4, 8}, {0, 3, 8}, {0, 4, 7}, {0, 11, 13}};
  int weights[9 + GATES] = {4099, -8, -15, -25, -45, -109, -189, -405, -848, -164, -9, -39, -81, -39, -17, -23, -14, -15, -24};
  int steps[STEPS][2] = {
      {0, 64}, {1, 82}, {2, 105}, {3, 134}, {4, 172}, {6, 284}, {8, 468},
      {10, 768}, {12, 1264}, {14, 2080}, {16, 3456}, {20, 9344}, {24, 25600}, {28, 69632}};
  int pieces[PIECES][6] = {
      {-396, 4, 8, 149, 115, -157}, {-364, 4, 8, 148, 84, -145}, {-332, 4, 8, 149, 122, -134}, {-300, 4, 8, 151, 88, -122},
      {-268, 4, 8, 151, 64, -110}, {-236, 4, 8, 149, 94, -99}, {-204, 4, 8, 150, 68, -87}, {-172, 4, 8, 150, 99, -76},
      {-140, 2, 9, 198, 116, -65}, {-122, 2, 9, 197, 82, -58}, {-104, 2, 9, 198, 115, -52}, {-86, 2, 9, 197, 81, -45},
      {-68, 2, 9, 197, 114, -39}, {-50, 2, 9, 198, 80, -32}, {-32, 1, 5, 227, 99, -26}, {-27, 1, 5, 228, 86, -24},
      {-22, 1, 5, 227, 75, -22}, {-17, 1, 4, 232, 126, -21}, {-13, 1, 1, 237, 82, -19}, {-12, 1, 1, 240, 103, -19},
      {-11, 1, 1, 245, 64, -18}, {-10, 1, 1, 250, 79, -18}, {-9, 1, 1, 256, 97, -18}, {-8, 1, 1, 266, 117, -18},
      {-7, 1, 1, 276, 70, -17}, {-6, 1, 1, 290, 82, -17}, {-5, 1, 1, 310, 94, -17}, {-4, 1, 1, 332, 106, -17},
      {-3, 1, 1, 362, 116, -17}, {-2, 2, 1, 384, 64, -16}, {0, 2, 1, 513, 64, -16}, {2, 2, 1, 739, 111, -17},
      {4, 2, 1, 1081, 89, -17}, {6, 2, 1, 1654, 65, -17}, {8, 4, 1, 3183, 73, -18}, {12, 8, 1, 12741, 79, -20},
      {20, 16, 1, 165582, 101, -24}, {36, 16, 1, 261881, 64, -24}, {52, 8, 1, 261888, 64, -24}, {60, 4, 1, 262016, 64, -24}};

  struct alignas(16) Key {
    i32 root, factor;     // E2 = factor
    i16 start, exponent;  // E1 = slope 2^exponent
    u8 slope, level, e1, e2;
  } gateKeys[256] = {};
  i32 quarters[QUARTERS] = {};  // 256 start + key
  u16 expSizes[256] = {};
  int gateCount = 0;
  IF_HYBRID(Sigmoid sigmoid;)

  constexpr Curves() {
    for (int cell = 0; cell < 256; cell++) {
      u32 wires = 2 * cell + 1;
      for (int g = 0; g < GATES; g++) {
        int total = 0;
        for (int i : gates[g]) total += (i >= 0 ? wires >> i : ~wires >> ~i) & 1;
        wires |= total / 2 << (9 + g);
      }
      for (int i = 0; i < 9 + GATES; i++) expSizes[cell] += weights[i] * (wires >> i & 1);
    }
    for (int k = 0; k < 32; k++) addKey(k / 8, k % 8, k, 0, 512, 1, k / 8 * 32 - 155);
    for (int k = 0; k < 32; k++) addKey(4 + k / 8, k % 8, 35 + k, 0, 1024, 1, k / 8 * 32 - 15);
    addKey(8, 0, 63, 0, 1024, 1, 109), addKey(9, 0, 63, 64 * FIRST_QUARTER - 2, 0, 0, 0);
    for (int i = 0; i < PIECES; i++)
      for (int s = 0; s < STEPS; s++) {
        const int *p = pieces[i], at = p[0], q = steps[s][0], start = 64 * (at + q) + (at >= 0 ? 1 : -1);
        if (q % p[1] || q >= p[1] * p[2]) continue;
        for (int j = 0; j < p[1]; j++) quarters[at + q + j - FIRST_QUARTER] = 256 * start + gateCount;
        addKey(10 + i, 8 + s, at == -2 || at == 0 ? 32 : 34, start, p[3], p[4], p[5] - 23);
      }
  }

  constexpr void addKey(u8 e1, u8 e2, u8 level, i16 start, int root, u8 slope, i16 exponent) {
    gateKeys[gateCount++] = {root, e2 < 8 ? 1 << 4 * e2 : steps[e2 - 8][1], start, exponent, slope, level, e1, e2};
  }
};

constexpr Curves CURVES;
static __device__ constexpr Curves CURVES_ON_CARD;

HD const Curves &curves() {
#ifdef __CUDA_ARCH__
  return CURVES_ON_CARD;
#else
  return CURVES;
#endif
}

struct Cell {
  int key, n;

  // From the 16 bits that are kept of n.
  static HD Cell of(Kind kind, u32 key, u32 bits) { return {int(key), kind == STORE || IF_HYBRID(kind == SQUARE ||) (kind == GATE && key < GATE_LARGE) ? (i16)bits : (u16)bits}; }
};

// Both read the low 16 bits of n.
HD u32 rootOf(u32 n) { return i16(n) < 256 ? max(int(i16(n)), 0) & -2 : min(u16(n) | 1, SQUARE_HUGE - 1); }
HD Number<1> squareOf(Cell cell) { return {{rootOf(cell.n) * rootOf(cell.n)}, 2 * SQUARE_UNIT - 2 + 8 * cell.key}; }

// What the forms of a cell read.
struct Numbers {
  int outer = 0, level = 0, edge = 0, line = 0, size = 0, rate = 1, E2 = 0;
  Number<1> E1 = numberOf<1>(0, 0);
  int fine = 0, coarse = 0;  // a gate's half cells of both kinds

  HD Numbers(Kind kind, Cell cell) {
    const int key = cell.key, n = cell.n, magnitude = n ^ n >> 31;
    if (kind == STORE) {
      const int half = 1 << bitLength(magnitude >> 10);
      outer = key == 63 && magnitude == 2 * LARGEST, level = key, edge = (n + 1) >> 1, size = ((n >> 1) + half) & -2 * half;
      E1 = numberOf<1>(1, 4 * (key & -8) - 134), E2 = 1 << 4 * (key & 7);
#ifdef HYBRID
    } else if (kind == SQUARE) {
      outer = u32(n) >= SQUARE_HUGE, level = key, edge = (n + 1) >> 1, size = rate = rootOf(n);
      E1 = numberOf<1>(1, SQUARE_UNIT), E2 = 1 << 4 * key;
    } else if (kind == WHOLE) {
      line = ((n + 1) >> 1) + (key - 2) * (1 << 14), size = ((n + 2) >> 2) + (key - 2) * (1 << 13);
    } else if (kind == SIGMOID) {
      const Sigmoid::Key k = curves().sigmoid.keys[key];
      outer = k.width == 1, line = k.start + ((n + 1) >> 1), size = k.a + (n & -2), rate = k.b + (n & -2), E1 = numberOf<1>(1, k.exponent), E2 = k.factor;
    } else if (kind == EITHER) {
      outer = true;
#endif
    } else if (kind == EXP) {
      outer = key >= EXP_DEAD, size = curves().expSizes[n >> 1 & 255], line = key <= EXP_DEAD ? 256 * key + ((n + 1) >> 1) : 0;
      E1 = numberOf<1>(!outer, -19 - (key & -8)), E2 = 128 >> (key & 7);
    } else if (kind == GATE) {
      const Curves::Key k = curves().gateKeys[key];
      outer = key >> 1 == GATE_HUGE / 2, level = k.level;
      fine = key < GATE_DEAD ? n : level == 32 ? n & 511 : 0, coarse = (n - fine) >> (level == 32 ? 8 : 0);
      const int middle = outer || (!key && magnitude < 512) ? n >> 31 & 2 : level == 34 ? 256 : 1;
      edge = (fine + 1) >> 1, line = k.start + ((coarse + 1) >> 1) + (key >= GATE_LARGE && key < GATE_DEAD);
      size = 512 * (k.start + (coarse >> 1)) + (fine & -2) + middle, rate = k.root + (coarse >> 1 & 511);
      E1 = numberOf<1>(k.slope, k.exponent), E2 = k.factor;
    } else {
      outer = kind == SIGN, line = n;
    }
  }

  // E1 E2, with m under 2^14.
  HD Number<1> E() const {
    const int zeros = bitLength((E2 & -E2) >> 1);
    return numberOf<1>(E1.m.w[0] * (E2 >> zeros), E1.e + zeros);
  }
};

// |m| < 2^47, and for an exp m < 2^13 and e = -12 - key.
HD Number<2> valueOf(Kind kind, Cell cell) {
  const Numbers x(kind, cell);
  IF_HYBRID(if (kind == SQUARE) return squareOf(cell).resized<2>();)
  if (kind == EXP) return numberOf<2>(x.outer ? 0 : x.size, -12 - cell.key);
  return numberOf<2>((i64)x.size * int(x.rate * x.E().m.w[0]), x.E().e);
}

// A store's value. The middle of a cell is no tie.
HD u32 signedBf16Of(Cell cell) {
  u32 bits = (4 * cell.key + 1) << 23;
  float middle;
  memcpy(&middle, &bits, 4), middle *= (cell.n | 1) * 0x1p-9f, memcpy(&bits, &middle, 4);
  return (bits + 0x8000) >> 16;
}
HD u32 bf16Of(Cell cell) { return signedBf16Of(cell) == 0x8000 ? 0 : signedBf16Of(cell); }

HD void addBoundary(Long &sum, Kind kind, Cell cell, int sign) {
  const Numbers x(kind, cell);
  sum.add(sign * x.edge * (i64)x.E().m.w[0], x.E().e + edgeUnitOf(kind));
  sum.add(sign * x.line, lineUnitOf(kind));
}

// A *usual* cell is 2^width wide, and its ends are multiples of that.
struct Found {
  Cell cell;
  int width;
  bool usual;
};

#ifdef HYBRID
// Of a sum with so many half cells.
HD Found sigmoidCell(int n) {
  const Sigmoid::Key *keys = curves().sigmoid.keys;
  int key = 0;
  for (int d = 128; d; d /= 2) key += key + d < Sigmoid::KEYS && keys[key + d].start <= n >> 1 ? d : 0;
  return {{key, keys[key].width > 1 ? n - 2 * keys[key].start : !key}, unitOf(SIGMOID), keys[key].width > 1};
}
#endif

// S is a Number or a Long. Only an exp can be masked.
HD Found findCell(Kind kind, const auto &S, bool masked = false) {
  constexpr int ENDLESS = 4096;
  const int length = S.length(), negative = S.fill() & 1;
  if (kind == SIGN) return {{0, 0}, ENDLESS, true};
#ifdef HYBRID
  if (kind == WHOLE) return {{int(S.window(13) + 2 & 3), int(S.window(-2) & 0x7fff)}, -1, true};
  if (kind == EITHER) return {{0, negative}, ENDLESS, true};
  if (kind == SIGMOID) return sigmoidCell(length > 8 ? S.fill() ^ 0x7fffffff : S.window(unitOf(SIGMOID) - 1));
#endif
  if (kind == FRACTION) return {{0, int(S.window(-1) & 1)}, 0, true};
  if (kind == EXP) {
    const u32 n = masked ? 512 * EXP_MASKED + 4097 * negative : S.window(-9);
    return {{int(n >> 9), int(n & 511)}, masked ? ENDLESS : -8, masked || (length <= 8 && n < 512 * EXP_DEAD)};
  }
  const int key = max(length - 9 IF_HYBRID(+(kind == SQUARE)) - unitOf(kind), 0) >> 2, width = unitOf(kind) + 4 * key;
  IF_HYBRID(if (kind == SQUARE) return {{negative ? 0 : key, int(S.window(width - 1)) | -negative}, negative ? ENDLESS : width, negative || key < SQUARE_KEYS};)
  if (kind == STORE) return {{key, int(S.window(width - 1))}, width, length < 128};
  const int n = S.window(min(width, -16) - 1);
  const u32 quarter = ((n >> 9) - 1 + 2 * negative >> 6) - Curves::FIRST_QUARTER;
  const int piece = curves().quarters[min(quarter, u32(Curves::QUARTERS - 1))], coarser = quarter + u32(Curves::FIRST_QUARTER) + 2 < 4 ? 0 : 8;
  if (key < GATE_LARGE) return {{key, n}, width, true};
  return {{piece & 255, int(n - 2u * (piece & -256)) >> coarser}, coarser - 16, length <= 7 && quarter < Curves::QUARTERS};
}

// Any sum's cell. The sum becomes its distance.
HD Cell takeCell(Kind kind, Long &S, bool masked = false) {
  const Found found = findCell(kind, S, masked);
  const int fill = S.fill();
  Cell cell = found.cell;
  if (kind == STORE && (cell.key > 63 || (cell.key == 63 && (cell.n ^ fill) > 2 * LARGEST))) cell = {63, 2 * LARGEST ^ fill};
  IF_HYBRID(if (kind == SQUARE && !found.usual) cell = {SQUARE_KEYS - 1, SQUARE_HUGE};)
  if (kind == EXP && !found.usual) cell = {EXP_DEAD, 0};
  if (kind == GATE && !found.usual) {
    S.add(-1, -8);
    const int k = max(S.length() - 5, 0) >> 2;
    cell = fill ? Cell{GATE_DEAD, 1} : k < 32 ? Cell{GATE_LARGE + k, int(S.window(4 * k - 5))} : Cell{GATE_HUGE, 8192};
    S.add(1, -8);
  }
  addBoundary(S, kind, cell, -1);
  return cell;
}

}  // namespace exact
