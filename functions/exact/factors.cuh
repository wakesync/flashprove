// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Parts as the sum-check and the folds read them. An entry is a *mantissa* of a few words, never negative, times a
// *scale*: one of a short list of numbers. A table of the scales times a coin then takes the place of a multiplication.
#pragma once
#include "parts.cuh"

namespace exact {

// ---- Arithmetic

// Under 2^126 unless it says otherwise, so four can be added.
using Residue = Words<4>;

DEVICE Residue residue(Fe x) { return {{u32(x.lo), u32(x.lo >> 32), u32(x.hi), u32(x.hi >> 32)}}; }
DEVICE Residue residueAt(const Fe *p, int offset = 0) {
  const uint4 x = *(const uint4 *)((const char *)p + offset);
  return {{x.x, x.y, x.z, x.w}};
}
DEVICE Fe joined(const u32 *w) {
  Fe x;
  asm("mov.b64 %0, {%2, %3}; mov.b64 %1, {%4, %5};" : "=l"(x.lo), "=l"(x.hi) : "r"(w[0]), "r"(w[1]), "r"(w[2]), "r"(w[3]));
  return x;
}
DEVICE Fe element(const Residue &x) { return joined(x.w) - prime().q; }

// Takes a number of about 2^TIMES q or less to one of about q or less.
template <int TIMES> DEVICE Residue trimmed(Residue x) {
  UNROLL for (int k = TIMES - 1; k >= 0; k--) {
    const Residue q = residue(narrow(fieldSize() << k));
    asm volatile("{.reg .pred p; setp.gt.u32 p, %3, %7;"
                 "@p sub.cc.u32 %0, %0, %4; @p subc.cc.u32 %1, %1, %5; @p subc.cc.u32 %2, %2, %6; @p subc.u32 %3, %3, %7;}"
                 : "+r"(x.w[0]), "+r"(x.w[1]), "+r"(x.w[2]), "+r"(x.w[3]) : "r"(q.w[0]), "r"(q.w[1]), "r"(q.w[2]), "r"(q.w[3]));
  }
  return x;
}

// A sum of 128-bit numbers times numbers of M words. If SMALL, the latter add up to at most 2^32.
template <int M, bool SMALL = false> struct Products {
  u64 column[M + 3] = {};  // column[i] counts 2^(32 i)
  u32 carry[M + 1] = {};   // carry[i] counts 2^(32 i + 128)

#define WIDE(op, sum, a, b) "mov.b64 {l, h}, " sum ";" op ".lo.cc.u32 l, " a ", " b ", l; madc.hi.cc.u32 h, " a ", " b ", h; mov.b64 " sum ", {l, h};"
  DEVICE void addAt(int at, const Residue &a, u32 b) {
    UNROLL for (int i = 0; i < 2; i++) {
      asm volatile("{.reg .u32 l, h;" WIDE("mad", "%0", "%3", "%5") WIDE("madc", "%1", "%4", "%5") "addc.u32 %2, %2, 0;}"
                   : "+l"(column[at + i]), "+l"(column[at + i + 2]), "+r"(carry[at + i]) : "r"(a.w[i]), "r"(a.w[i + 2]), "r"(b));
    }
  }
  template <int N> DEVICE void add(const Residue &a, const Words<N> &b) {
    if constexpr (SMALL) {
      UNROLL for (int i = 0; i < 4; i++) asm volatile("{.reg .u32 l, h;" WIDE("mad", "%0", "%1", "%2") "}" : "+l"(column[i]) : "r"(a.w[i]), "r"(b.w[0]));
    } else {
      UNROLL for (int j = 0; j < N; j++) addAt(j, a, b.w[j]);
    }
  }
#undef WIDE

  DEVICE Words<M + 5> whole() const {
    Words<M + 5> x[3] = {wordsOf<M + 5>(0), wordsOf<M + 5>(0), wordsOf<M + 5>(0)};
    UNROLL for (int i = 0; i < M + 3; i++) x[i % 2].w[i] = column[i], x[i % 2].w[i + 1] = column[i] >> 32;
    UNROLL for (int i = 0; i <= M; i++) x[i + 1 < M ? 2 : i % 2].w[i + 4] = carry[i];
    return M > 1 ? x[0] + x[1] + x[2] : x[0] + x[1];
  }

  // The sum over 2^(32 M), by Montgomery's method, which adds up to q.
  DEVICE void lower(int j) { addAt(j, residue(prime().q), whole().w[j] * u32(prime().montgomery)); }
  DEVICE Residue lowered(int first = 0) {
    UNROLL for (int j = first; j < M; j++) lower(j);
    const auto x = whole();
    return {{x.w[M], x.w[M + 1], x.w[M + 2], x.w[M + 3]}};
  }
};

// The sum of up to four products a(i) b(i), lowered. Word by word, it has fewer carries to keep.
template <int STEPS, int N> DEVICE Residue loweredDot(auto a, auto b) {
  constexpr int M = sizeof b(0) / 4;
  Products<STEPS> sum;
  Words<M> words[N];
  UNROLL for (int i = 0; i < N; i++) words[i] = b(i);
  UNROLL for (int j = 0; j < STEPS; j++) {
    if (j) sum.lower(j - 1), sum.column[j + 3] = sum.carry[j - 1], sum.carry[j - 1] = 0;
    UNROLL for (int i = 0; i < N && j < M; i++) sum.addAt(j, a(i), words[i].w[j % M]), sum.carry[j + 1] = 0;
  }
  return sum.lowered(STEPS - 1);
}

// Of a number that isn't negative.
template <int N> DEVICE Fe reduced(const Words<N> &number) {
  const auto x = number.template resized<9>();
  return N <= 6 ? reduceShort(wide(joined(x.w)), joined(x.w + 4).lo) : reduce(wide(joined(x.w)), wide(joined(x.w + 4)), x.w[8]);
}

// Four threads, APART lanes from one another, have four numbers each. Thread i gets the sum of their numbers i.
template <int APART, int N> DEVICE Words<N> sumByLane(Words<N> (&&x)[4]) {
  UNROLL for (int half = 2; half; half--) {
    UNROLL for (int i = 0; i < half; i++) {
      Words<N> theirs;
      UNROLL for (int l = 0; l < N; l++) {
        const u32 low = x[i].w[l], high = x[i + half].w[l], upper = threadIdx.x & APART * half;
        theirs.w[l] = __shfl_xor_sync(~0u, upper ? low : high, APART * half), x[i].w[l] = upper ? high : low;
      }
      x[i] = x[i] + theirs;
    }
  }
  return x[0];
}

// ---- Reading

enum Reads { WORDS = 1, LEVELS = 2, KEYS = 4, CELLS = 8 };

template <class T> DEVICE T *global(T *p) { return __builtin_assume(__isGlobal(p)), p; }

// A *run* of N neighbours.
template <int N, int L> struct Entries {
  const void *aids;  // the factor's, if it has any
  Run<u32, N> words[L];
  Run<u32, N / 4> levels, highs, keys;
  Run<u32, N / 2> cells;

  static DEVICE void load(Run<u32, 1> &to, const void *from, u32 run) { to.at[0] = __ldg((const u32 *)from + run); }
  static DEVICE void load(Run<u32, 2> &to, const void *from, u32 run) { *(uint2 *)to.at = __ldg((const uint2 *)from + run); }
  template <int K> static DEVICE void load(Run<u32, K> &to, const void *from, u32 run) {
    UNROLL for (int k = 0; k < K / 4; k++) ((uint4 *)to.at)[k] = __ldg((const uint4 *)((const Run<u32, K> *)from + run) + k);
  }

  DEVICE void forArrays(const AnyCodes &codes, int reads, auto visit) {
    if (reads & LEVELS) visit(levels, codes.levels);
    if (reads & KEYS) visit(keys, codes.keys);
    if (reads & CELLS) visit(cells, codes.cells);
    UNROLL for (int l = 0; l < (reads & WORDS) * L; l++) visit(words[l], codes.words + l * codes.n);
    if (reads & LEVELS && codes.highs) visit(highs, codes.highs);
  }
  DEVICE void read(const AnyCodes &codes, int reads, u32 run) {
    UNROLL for (u32 &high : highs.at) high = 0;
    forArrays(codes, reads, [&](auto &to, const void *from) { load(to, from, run); });
  }
  DEVICE void prefetch(const AnyCodes &codes, int reads, u32 run) {
    forArrays(codes, reads, [&](auto &to, const void *from) { asm volatile("prefetch.global.L2 [%0];" ::"l"((const char *)from + sizeof to * run)); });
  }

  static DEVICE u32 picked(u32 a, u32 b, u32 nibbles) {  // a nibble's top bit asks for the byte's sign
    asm("prmt.b32 %0, %0, %1, %2;" : "+r"(a) : "r"(b), "r"(nibbles));
    return a;
  }
  DEVICE u32 level(int i) const { return picked(levels.at[i / 4], highs.at[i / 4], 0xcc40 + i % 4 * 0x11); }
  DEVICE u32 key(int i) const { return keys.at[i / 4] >> i % 4 * 8 & 255; }
  template <class T> DEVICE T aid(u32 offset) const { return *(const T *)((const char *)aids + offset); }
  DEVICE u32 bits(int i) const { return cells.at[i / 2] >> i % 2 * 16 & 65535; }
  DEVICE Words<L> x(int i) const {
    Words<L> all;
    UNROLL for (int l = 0; l < L; l++) all.w[l] = words[l].at[i];
    return all;
  }
};

// ---- Factors

constexpr Part::Which BF16 = Part::Which(Part::SUM + 1);  // a bf16 buffer, in the place of the cells
constexpr int MOST_LEVELS = 328, GATE_KEYS = CURVES.gateCount;

HD constexpr int keysOf(Kind kind) { return kind == STORE ? 64 : kind == EXP ? 168 : GATE_KEYS; }

// Byte i of a word, or half i, times a small number.
DEVICE u32 byteTimes(u32 word, int i, u32 by) { return __dp4a(word, by << i % 4 * 8, 0u); }
DEVICE u32 halfTimes(u32 word, int i, u32 by) { return __dp2a_lo(word, by << i % 2 * 8, 0u); }

// A mantissa is at most 2^BITS. If RAISED, 2^(BITS - 1) has been added to it. Codes have L words. An entry's offset is
// that of its scale in a table, in bytes. *Aids* are a table that helps to find mantissas.
template <int ARRAYS, int MANTISSA_BITS, int COUNT = 1, bool IS_RAISED = false, int CODE_WORDS = 1> struct Factor {
  static constexpr int READS = ARRAYS, BITS = MANTISSA_BITS, M = ceilDiv(BITS, 32), SCALES = COUNT, RAISED = IS_RAISED, L = CODE_WORDS;
  static constexpr int AIDS = 0;  // in units of 16 bytes
  static void makeAids(void *) {}
  static Number<1> scale(Site, int) { return numberOf<1>(1, 0); }
  static DEVICE u32 offset(const auto &, int) { return 0; }

  // The fold of n entries comes divided by 2^(32 steps(n)).
  static HD constexpr int steps(int n) { return M ? ceilDiv(BITS + ceilLog2(n) - 1, 32) : n > 4; }
};

template <class F> const Fe *aidsOf(Card &c) {
  static const auto aids = [](std::vector<Fe> all) { return F::makeAids(all.data()), all; }(std::vector<Fe>(F::AIDS));
  return F::AIDS ? c.constant(aids) : nullptr;
}

template <int N> DEVICE Words<N> magnitude(Words<N> x) {
  const i32 fill = x.fill();
  UNROLL for (u32 &word : x.w) word ^= fill;
  return x - wordsOf<N>(fill);
}
// Odd scales are negative.
inline Number<1> withSign(int index, Number<1> x) { return {index % 2 ? -x.m : x.m, x.e}; }

template <int L> struct Psi : Factor<WORDS, 32 * L - 10, 1, true, L> {
  static DEVICE Words<L> mantissa(const auto &e, int i) {
    Words<L> x = e.x(i);
    return x.w[L - 1] &= 0x3fffff, x;
  }
};

template <int L> struct Distance : Factor<WORDS | LEVELS, 32 * L - 1, 2 * MOST_LEVELS, false, L> {
  static bool is(const Part &p) { return p.which == Part::DISTANCE && p.codes.site.words == L; }
  static Number<1> scale(Site site, int index) { return withSign(index, numberOf<1>(1, 10 - 32 * L - site.first - index / 2 * 4)); }
  static DEVICE u32 offset(const auto &e, int i) { return 16 * shiftedUp(e.words[L - 1].at[i], e.level(i), 1); }
  static DEVICE Words<L> mantissa(const auto &e, int i) { return magnitude(e.x(i)); }
};

struct Level : Factor<LEVELS, 0, MOST_LEVELS> {
  static bool is(const Part &p) { return p.which == Part::B; }
  static Number<1> scale(Site site, int index) { return numberOf<1>(1, site.first + 4 * index); }
  static DEVICE u32 offset(const auto &e, int i) { return 16 * e.level(i); }
};

struct HighLevel : Factor<LEVELS, 0, MOST_LEVELS / 8> {
  static bool is(const Part &p) { return p.which == Part::B1; }
  static Number<1> scale(Site site, int index) { return Level::scale(site, 8 * index); }
  static DEVICE u32 offset(const auto &e, int i) { return byteTimes((e.levels.at[i / 4] & 0xf8f8f8f8) / 8 + 32 * e.highs.at[i / 4], i, 16); }
};

DEVICE Words<1> sixteenTo(u32 bytes, int i) { return {{shiftedUp(0, 1, (4 * bytes & 0x1c1c1c1c) >> i % 4 * 8)}}; }  // byte i mod 8

struct LowLevel : Factor<LEVELS, 0, 8> {
  static bool is(const Part &p) { return p.which == Part::B2; }
  static Number<1> scale(Site, int index) { return numberOf<1>(1, 4 * index); }
  static DEVICE u32 indices(const auto &e, int word) { return e.levels.at[word] & 0x07070707; }
  static DEVICE u32 offset(const auto &e, int i) { return byteTimes(indices(e, i / 4), i, 16); }

  struct AsWord : Factor<LEVELS, 28> {
    static DEVICE Words<1> mantissa(const auto &e, int i) { return sixteenTo(e.levels.at[i / 4], i); }
  };
};

template <Part::Which WHICH, Kind KIND> struct OfKind {
  static bool is(const Part &p) { return p.which == WHICH && p.codes.site.kind == KIND; }
  static HD Number<1> at(int key, int n = 0) { return partOf(WHICH, KIND, Cell::of(KIND, key, n)).template resized<1>(); }
};

// E or E1.
template <Part::Which WHICH, Kind KIND, u8 STEP = WHICH == Part::E || KIND == GATE ? 1 : 8>
struct OfKey : Factor<KEYS, 0, keysOf(KIND) / STEP>, OfKind<WHICH, KIND> {
  static Number<1> scale(Site, int index) { return OfKey::at(STEP * index); }
  static DEVICE u32 indices(const auto &e, int word) { return (e.keys.at[word] & 0x01010101u * u8(-STEP)) / STEP; }
  static DEVICE u32 offset(const auto &e, int i) { return byteTimes(e.keys.at[i / 4] & 0x01010101u * u8(-STEP), i, 16 / STEP); }
};

// A cell's whole numbers. Those that follow it are the same, for special kinds.
template <Part::Which WHICH, Kind KIND, int BITS, bool RAISED, int READS = KEYS | CELLS> struct OfCell : Factor<READS, BITS, 1, RAISED>, OfKind<WHICH, KIND> {
  static HD u32 raised(int key, int n) { return OfCell::at(key, n).m.w[0] + (RAISED << (BITS - 1)); }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{raised(e.key(i), e.bits(i))}}; }
};

template <Kind KIND> struct LowKey : Factor<KEYS, 0, KIND == GATE ? 8 + Curves::STEPS : 8>, OfKind<Part::E2, KIND> {
  static constexpr int AIDS = KIND == GATE ? 128 : 0;
  static void makeAids(void *all) {
    for (int i = 0; i < 4 * AIDS; i++) ((u32 *)all)[i] = i < 256 ? 16 * CURVES.gateKeys[i].e2 : CURVES.gateKeys[i - 256].factor;
  }
  static Number<1> scale(Site, int index) { return index < 8 ? LowKey::at(index) : numberOf<1>(CURVES.steps[index - 8][1], 0); }
  static DEVICE u32 indices(const auto &e, int word) { return e.keys.at[word] & 0x07070707; }
  static DEVICE u32 offset(const auto &e, int i) {
    return AIDS ? e.template aid<u32>(byteTimes(e.keys.at[i / 4], i, 4)) : byteTimes(indices(e, i / 4), i, 16);
  }

  struct AsWord : Factor<KEYS, KIND == EXP ? 7 : 28>, OfKind<Part::E2, KIND> {
    static DEVICE Words<1> mantissa(const auto &e, int i) {
      const u32 keys = e.keys.at[i / 4];
      return KIND == STORE IF_HYBRID(|| KIND == SQUARE) ? sixteenTo(keys, i) : Words<1>{{KIND == EXP ? 128u >> byteTimes(keys & 0x07070707, i, 1) : e.template aid<u32>(1024 + byteTimes(keys, i, 4))}};
    }
  };
};

template <Kind KIND> struct Size : OfCell<Part::SIZE, KIND, 13, KIND == STORE, CELLS> {
  static constexpr int AIDS = KIND == STORE ? 1024 : 32;
  static void makeAids(void *all) {
    for (int i = 0; i < 8 * AIDS; i++) ((u16 *)all)[i] = Size::raised(0, i16(8 * i) / 4);
  }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{e.template aid<u16>(halfTimes(e.cells.at[i / 2] & 0x10001 * (16 * AIDS - 2), i, 1))}}; }
};

struct StoreEdge : OfCell<Part::EDGE, STORE, 15, true, CELLS> {
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{((e.cells.at[i / 2] ^ 0x80008000) + 0x10001) >> (1 + i % 2 * 16) & 0x7fff}}; }
};

#ifdef HYBRID
struct SquareEdge : OfCell<Part::EDGE, SQUARE, 15, true, CELLS> {
  static DEVICE Words<1> mantissa(const auto &e, int i) { return StoreEdge::mantissa(e, i); }
};

// A square's size or mantissa. The rate is the size again.
template <Part::Which WHICH> struct Root : Factor<CELLS, WHICH == Part::MANTISSA ? 24 : 12>, OfKind<WHICH == Part::RATE ? Part::SIZE : WHICH, SQUARE> {
  static DEVICE Words<1> mantissa(const auto &e, int i) {
    const u32 two = __vimin_s16x2_relu(e.cells.at[i / 2], 0x0fff0fff), root = halfTimes((two & 0xfffefffe) | __vminu2(two >> 8 & 0xff00ff, 0x10001), i, 1);
    return {{WHICH == Part::MANTISSA ? root * root : root}};
  }
};

struct LowSquare : Factor<KEYS, 0, 8>, OfKind<Part::F2, SQUARE> {
  static Number<1> scale(Site, int index) { return at(index); }
  static DEVICE u32 indices(const auto &e, int word) { return e.keys.at[word] & 0x07070707; }
  static DEVICE u32 offset(const auto &e, int i) { return byteTimes(indices(e, i / 4), i, 16); }

  struct AsWord : Factor<KEYS, 56>, OfKind<Part::F2, SQUARE> {
    static DEVICE Words<2> mantissa(const auto &e, int i) { return wordsOf<2>(1ull << byteTimes(indices(e, i / 4), i, 8)); }
  };
};
#endif

// Within a gate's key, its edge and line are ((n & mask ^ flip) + plus) >> shift.
template <Part::Which WHICH, int BITS> struct GateBound : OfCell<WHICH, GATE, BITS, true> {
  static constexpr int AIDS = keysOf(GATE);
  static void makeAids(void *all) {
    for (int key = 0; key < AIDS; key++) {
      const u32 first = GateBound::raised(key, 0), near = GateBound::raised(key, 1) != first, far = GateBound::raised(key, 512) != first;
      const u32 flip = key < GATE_LARGE ? 0x8000 : 0, shift = near ? 1 : 9;
      ((uint4 *)all)[key] = {near * 511 + far * 0xfe00, flip, (first << shift) + near - flip, shift};
    }
  }
  static DEVICE Words<1> mantissa(const auto &e, int i) {
    const auto [mask, flip, plus, shift] = e.template aid<uint4>(byteTimes(e.keys.at[i / 4], i, 16));
    return {{(((e.cells.at[i / 2] >> i % 2 * 16 & mask) ^ flip) + plus) >> shift}};
  }
};

using GateEdge = GateBound<Part::EDGE, 13>;
using GateLine = GateBound<Part::LINE, 16>;

// Within a gate's key, its size and rate grow evenly with the cell's middle. If SHORT, a coarse cell's size counts 256s.
template <Part::Which WHICH, int BITS, int COUNT, bool RAISED, bool SHORT = false> struct OfGate : Factor<KEYS | CELLS, BITS, COUNT, RAISED>, OfKind<WHICH, GATE> {
  static constexpr int AIDS = keysOf(GATE);
  static bool isCoarse(int key) { return CURVES.gateKeys[key].level == 34; }
  static void makeAids(void *all) {
    for (int key = 0; key < AIDS; key++) {
      const Numbers x(GATE, {key, 1});
      const int up = isCoarse(key) && !SHORT, down = isCoarse(key) && SHORT;
      ((int4 *)all)[key] = {up ? 0x4104 : key < GATE_LARGE ? 0x9910 : 0x4410, key ? (x.size >> 8 * down) - (1 << 8 * up) : 0, x.rate, key <= GATE_DEAD ? 32 : 9 - 8 * down};
    }
  }
  // The size, the rate and the middle. The smallest cells round toward 0.
  static DEVICE int3 both(const auto &e, int i) {
    const u32 key = byteTimes(e.keys.at[i / 4], i, 16);
    const auto [bytes, size, rate, shift] = e.template aid<int4>(key);
    const u32 middle = e.picked((e.cells.at[i / 2] | 0x10001) >> i % 2 * 16, 0, bytes);
    return {int(middle + ((middle + 512 & ~1023) | key ? size : int(~middle) >> 31 | 1)), int(rate + __funnelshift_rc(middle, 0, shift) % 512), int(middle)};
  }
};

struct GateSize : OfGate<Part::SIZE, 25, 1, true> {
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{both(e, i).x + (1u << 24)}}; }
};

struct GateRate : OfGate<Part::RATE, 19, 1, false> {
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{u32(both(e, i).y)}}; }
};

struct GateMantissa : OfGate<Part::MANTISSA, 42, 1, true> {
  static DEVICE Words<2> mantissa(const auto &e, int i) { return wordsOf<2>((i64)both(e, i).x * both(e, i).y + (1ll << 41)); }
};

// Only the small keys have both signs. Their negative scales come first.
struct GateValue : OfGate<Part::VALUE, 32, GATE_LARGE + keysOf(GATE), false, true> {
  static Number<1> scale(Site, int index) {
    const int key = index < GATE_LARGE ? index : index - GATE_LARGE;
    const Number<1> E = OfKind<Part::E, GATE>::at(key);
    return withSign(index < GATE_LARGE || Numbers(GATE, {key, 1}).size < 0, {E.m, E.e + 8 * isCoarse(key)});
  }
  static DEVICE u32 offset(const auto &e, int i) { return byteTimes(e.keys.at[i / 4], i, 16) + (~both(e, i).z >> 31 & 16 * GATE_LARGE); }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{u32(abs(both(e, i).x)) * both(e, i).y}}; }
};

struct StoreValue : Factor<KEYS | CELLS, 13, 2 * keysOf(STORE)>, OfKind<Part::VALUE, STORE> {
  static Number<1> scale(Site, int index) { return withSign(index, OfKind<Part::E, STORE>::at(index / 2)); }
  static DEVICE u32 offset(const auto &e, int i) { return 32 * (e.key(i) & 63) + 16 * (e.bits(i) >> 15); }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{u32(abs(Numbers(STORE, {0, (i16)e.bits(i)}).size))}}; }
};

struct Stored : Factor<CELLS, 8, 512> {
  static bool is(const Part &p) { return p.which == BF16; }
  static Number<1> scale(Site, int index) { return withSign(index / 256, numberOf<1>(1, index % 256 - 134)); }
  static DEVICE u32 offset(const auto &e, int i) { return e.bits(i) >> 7 << 4; }
  static DEVICE Words<1> mantissa(const auto &e, int i) { return {{halfTimes(__vminu2(2 * e.cells.at[i / 2] & 0xfffefffe, (e.cells.at[i / 2] & 0x7f007f) | 0x800080), i, 1)}}; }
};

// ---- Folding

// What the mantissa that a boxed entry seems to have lacks of its true one.
DEVICE Fe missing(const AnyCodes &codes, i64 i, bool ofPsi) {
  auto number = [&](int count, auto word) {
    Fe x = fromSigned(i32(word(0) & (ofPsi ? 0x3fffff : ~0u)));
    for (int j = 1; j < count; j++) x = reduceShort(wide(x) << 32 | word(j), x.hi >> 32);
    return x;
  };
  const int L = codes.site.words;
  const Heap::Box box = codes.box(i, codes.top(i));
  const Fe seems = number(L, [&](int j) { return codes.words[(L - 1 - j) * codes.n + i]; });
  const Fe truth = number(box.size(), [&](int j) { return box[j]; }) * twoTo(32 * (L - box.size()));
  return ofPsi ? truth - seems : seems - truth;
}

// The sum of N entries from "first" on, boxed ones as they seem. The table has each one's coin times all scales, and
// then what takes the raise off.
// If LOOSE, it may need all 128 bits.
template <class F, int N, bool LOOSE = false> DEVICE Residue fold(const auto &e, int first, const Fe *table) {
  auto scale = [&](int i) { return residueAt(table + i * F::SCALES, F::offset(e, first + i)); };
  if constexpr (F::M) {
    constexpr int OVER = F::BITS + ceilLog2(N) - 32 * F::steps(N), TRIMS = LOOSE ? 0 : (OVER > -4) + (OVER > 0);
    if constexpr (F::BITS > 30 && N <= 4 && !F::RAISED) {
      return trimmed<TRIMS>(loweredDot<F::steps(N), N>(scale, [&](int i) { return F::mantissa(e, first + i); }));
    } else {
      Products<F::steps(N), F::BITS + ceilLog2(N) + F::RAISED <= 32> sum;
      UNROLL for (int l = 0; l < 4 * F::RAISED; l++) sum.column[l] = residueAt(table + N).w[l];
      UNROLL for (int i = 0; i < N; i++) sum.add(scale(i), F::mantissa(e, first + i));
      return trimmed<TRIMS>(sum.lowered());
    }
  } else if constexpr (N == 1) {
    return scale(0);
  } else {
    auto one = [&](int i) { return wide(joined(scale(i).w)); };
    auto four = [&](int i) { return residue(narrow(one(i) + one(i + 1) + one(i + 2) + one(i + 3))); };
    if (N == 4) return trimmed<2 * !LOOSE>(four(0));
    Words<5> x = wordsOf<5>(0);
    UNROLL for (int i = 0; i < N; i += 4) {
      Words<5> more = four(i).template resized<5>();
      more.w[4] = 0, x = i ? x + more : more;
    }
    return Products<1>{{joined(x.w).lo, 0, joined(x.w).hi, 0}, {x.w[4], 0}}.lowered();
  }
}

// Bit i says whether entry first + i is boxed.
template <class F, int N> DEVICE u32 boxedAmong(const auto &e, int first) {
  u32 highest = 0, boxed = 0;
  UNROLL for (int i = 0; i < (F::READS & WORDS) * N; i++) highest = max(highest, e.words[F::L - 1].at[first + i]);
  if (__builtin_expect(highest < BOXED, 1)) return 0;
  UNROLL for (int i = 0; i < N; i++) boxed |= (e.words[F::L - 1].at[first + i] >= BOXED) << i;
  return boxed;
}

}  // namespace exact
