// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Lazy forms (MACHINE.md section 7). A product of two that make a pair is read from their planes.
// Coded buffers are read from their codes. Otherwise the instruction that needs one writes it out for itself.
#pragma once
#include <optional>

#include "machine.h"

// Moves a lazy view to scratch memory, and returns the step that fills this.
Step writeOut(Card &c, View &v);
#define WRITE_OUT(name) OFFER(Step, write_##name, View &, v)  // the same for a function's coded field buffers

// A function may know that a view has one number throughout, and then writes such numbers.
using Throughout = std::vector<std::pair<View, void *>>;
#define IS_LEVEL(name) OFFER(bool, level_##name, const View &, v)
#define WRITE_NUMBERS(name) OFFER(Step, numbers_##name, const Throughout &, all)

// The forms u and 2^shift u + d + constant, whose product isn't negative. u is a number in eight to ten planes, and d one in
// the planes before these.
struct Pair {
  static constexpr int FINE = 6, SHIFT = 5;  // the most planes before u's last eight, and the largest shift of these
  const uint4 *table;
  int first;          // the first of those FINE words, in the first slot
  int unused, extra;  // So many of them come before d, and so many are u's: up to two each.
  int width, shift, constant;
  const Buffer *u;
  Fe *room;  // that buffer's memory
  const u32 *gate;  // If not null, u is a byte, and 0 in the lanes that its slot's word marks.
  bool cross;       // Then the second form may be the byte in just those lanes.

  // Then u is a byte, and d + constant is d with its top plane as a sign.
  bool plain() const { return !cross && !extra && shift + unused == SHIFT && constant == -(1 << shift); }

  static std::optional<Pair> of(const Card &c, const View &u, const View &other);
};

// A fold of a pair's rows adds up their first grids (product.cu), takes the corners, and leaves the rest in the pair's room.
// That serves a later sum-check whose weights are the fold's, but for a factor on each *segment* of the fold's list of rows.
struct KeptGrids {
  static constexpr int CELLS = 4 * 27, WITH_SLOPES = 8 * 14, ABREAST = 21;  // for a slot; slots in a block
  int rows = 0, slots = 0, segments = 0;
  Fe *weight = nullptr;
  bool slopes = false;

  HD int inSlot() const { return slopes ? WITH_SLOPES : CELLS; }
  HD Fe *cells(i64 segment) const { return weight + rows + segment * slots * inSlot(); }
  HD i64 *place() const { return (i64 *)cells(segments); }
  HD uint2 *ranges() const { return (uint2 *)(place() + rows); }  // a segment's first row, and how many
  i64 bytes() const { return (char *)(ranges() + segments) - (char *)weight; }
  Step prepare(Card &c, const Pair &pair) const;
  Step prepare(Card &c, const struct Coded &coded) const;
};

// The codes behind a call's coded outputs.
struct Coded {
  enum Part { STEP, FACTOR, PRODUCT, MARK } part;
  const i8 *p;
  u64 first[2];                                      // the steps' digits, a byte each
  static constexpr u64 second = 0x0302010003020100;  // the factor's high digit
  u64 high;                                          // the steps' upper bytes
  bool many;                                         // whether there are more than eight steps; then these hold the further ones
  u64 further[3][2];                                 // low digits, high digits and upper bytes
  const Buffer *codes;
  Fe *room;  // behind the codes, if a summand with slopes reads them

  static std::optional<Coded> of(const Card &c, const View &v);
  // For a step and a factor at the same entries.
  static std::optional<Coded> of(const Card &c, const View &step, const View &factor);

#ifdef __CUDACC__
  // Like __byte_perm, but a nibble from 8 on gives that byte's sign.
  static __device__ __forceinline__ u32 pick(u32 low, u32 high, u32 nibbles) {
    asm("prmt.b32 %0, %1, %2, %3;" : "=r"(low) : "r"(low), "r"(high), "r"(nibbles));
    return low;
  }
  // A byte for each of four entries' steps, from the tables of that kind.
  template <bool MANY> __device__ __forceinline__ u32 ofSteps(int kind, u32 nibbles) const {
    auto among = [](u64 table, u32 four) { return pick(table, table >> 32, four); };
    const u64 own = kind < 2 ? first[kind] : high;
    if (!MANY) return among(own, nibbles);
    const u32 low = nibbles & 0x7777, eight = pick(0, ~0u, nibbles >> 1 & 0x4444), sixteen = pick(0, ~0u, nibbles >> 17 & 0x4444);
    const u32 under = among(own, low) & ~eight | among(further[kind][0], low) & eight;
    return under & ~sixteen | among(further[kind][1], low) & sixteen;
  }
  template <bool MANY> static __device__ __forceinline__ u32 others(u32 nibbles) { return nibbles >> 16 & (MANY ? 0x7777 : ~0u); }

  // Entry i of four.
  template <bool MANY> __device__ __forceinline__ u32 step(u32 nibbles, int i) const {
    return pick(ofSteps<MANY>(0, nibbles), ofSteps<MANY>(2, nibbles), 0xcc40 + 0x11 * i);
  }
  template <bool MANY> static __device__ __forceinline__ u32 factor(u32 bytes, u32 nibbles, int i) {
    return pick(bytes ^ 0x80808080, pick((u32)second, (u32)second, others<MANY>(nibbles)), 0xcc40 + 0x11 * i) - 128;
  }
  template <bool MANY>
  static __device__ __forceinline__ u32 mark(u32 nibbles, int i) {
    return pick(pick(0, 0x01010101, others<MANY>(nibbles)), 0, 0x4440 + i);
  }
#endif
};

#ifdef __CUDACC__
// Byte b of each of four words.
__device__ __forceinline__ u32 bytesOf(const u32 *words, int b) {
  return __byte_perm(__byte_perm(words[0], words[1], b < 2 ? 0x5140 : 0x7362), __byte_perm(words[2], words[3], b < 2 ? 0x5140 : 0x7362),
                     b % 2 ? 0x7632 : 0x5410);
}

// Transposes the 8 x 8 matrix of bits in each byte of eight words.
__device__ __forceinline__ void transposeBytes(u32 *words) {
#pragma unroll
  for (int step = 0; step < 3; step++) {
    int d = 4 >> step;
    auto choose = [mask = ~0u / ((1u << d) + 1)](u32 inMask, u32 other) {
      asm("lop3.b32 %0, %1, %2, %3, 0xe4;" : "=r"(other) : "r"(inMask), "r"(other), "r"(mask));
      return other;
    };
#pragma unroll
    for (int i = 0; i < 8; i++) {
      if (i & d) continue;
      u32 a = words[i], b = words[i + d];
      words[i] = choose(a, b << d), words[i + d] = choose(a >> d, b);
    }
  }
}

// Four entries of a pair, a byte each. With EXTRA, u may have more than eight planes.
template <bool EXTRA> struct PairQuad {
  u32 low, high = 0, fine;  // u, and d

  __device__ __forceinline__ PairQuad(const Pair &p, u32 lastEight, u32 before) : low(lastEight), fine(before >> p.unused) {
    if (!EXTRA) return;
    auto bits = [](int n) { return ((1u << n) - 1) * 0x01010101; };
    low = (lastEight << p.extra & ~bits(p.extra)) | (before >> (p.FINE - p.extra) & bits(p.extra));
    high = lastEight >> (8 - p.extra) & bits(p.extra), fine &= bits(p.FINE - p.extra - p.unused);
  }

  // Entry i's, which is under 2^23 - 1.
  __device__ __forceinline__ u32 product(const Pair &p, int i) const {
    const u32 u = Coded::pick(low, high, 0xcc40 + 0x11 * i);
    return u * __dp4a(fine, 1u << 8 * i, __dp2a_lo(u, 1u << p.shift, (u32)p.constant));
  }
};

// One slot of a pair. It comes in aligned pieces.
struct PairSlot {
  alignas(16) u32 word[17] = {};
  u32 skip = 0, shut = 0;

  __device__ __forceinline__ void load(const Pair &p, u32 slot) {
    u64 at = (u64)slot * (u32)p.width + (u32)p.first;
    const uint4 *from = p.table + at / 4;
    skip = at % 4;
#pragma unroll
    for (int i = 0; i < 4; i++)
      if (i || skip + p.unused < 4) ((uint4 *)word)[i] = __ldg(from + i);
    if (skip == 3) word[16] = __ldg(&from[4].x);
    if (p.gate) shut = __ldg(p.gate + slot);
  }

  // The same for a cross, whose byte begins at a multiple of four words.
  __device__ __forceinline__ void loadByte(const Pair &p, u32 slot) {
    const uint4 *from = p.table + ((u64)slot * (u32)p.width + (u32)p.first + Pair::FINE) / 4;
    ((uint4 *)word)[0] = __ldg(from), ((uint4 *)word)[1] = __ldg(from + 1), shut = __ldg(p.gate + slot);
  }
  __device__ __forceinline__ void cross(u32 *u, u32 *d, bool turned = false) const {
#pragma unroll
    for (int i = 0; i < 8; i++) u[i] = __byte_perm(word[i], 0, turned ? 0x1032 : 0x3210);
    transposeBytes(u);
#pragma unroll
    for (int i = 0; i < 8; i++) d[i] = u[i] & Coded::pick(shut << (7 - i), 0, turned ? 0x98ba : 0xba98), u[i] ^= d[i];
  }

  // The last eight planes, and those before. Byte b of u[i] and d[i] belongs to lane 8 b + i, or if turned to lane (8 b + i) ^ 16.
  // With PLAIN the latter are the signed bytes d + constant.
  template <bool PLAIN = false> __device__ __forceinline__ void unpack(const Pair &p, u32 *u, u32 *d, bool turned = false) const {
    auto near = [&](int i) { return skip & 2 ? word[i + 2] : word[i]; };
    auto plane = [&](int i) { return __byte_perm(near(i), near(i + 1), (turned ? 0x1032 : 0x3210) + skip % 2 * 0x4444); };
#pragma unroll
    for (int i = 0; i < 8; i++) {
      auto fine = [&](int k) { return k < 5 ? plane(k) : ~plane(5); };
      const u32 fewer = __byte_perm(fine(i + 1), fine(i + 2), 0x3210 + (p.shift < 4) * 0x4444);
      u[i] = plane(Pair::FINE + i) & ~__byte_perm(shut, 0, turned ? 0x1032 : 0x3210),
      d[i] = i < 5 ? __byte_perm(fine(i), fewer, 0x3210 + (p.shift < 5) * 0x4444) : fine(i);
      if (!PLAIN) d[i] = i < Pair::FINE && (i >= 2 || i >= p.unused) ? plane(i) : 0;
    }
    transposeBytes(u), transposeBytes(d);
  }
};
#endif
