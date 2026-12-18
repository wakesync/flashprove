// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the pass leaves of a site's entries.
//
// The buffer of distances is the arrays u32 words[L][n] and u8 levels[n], and if the site has over 256 levels u8 highs[n].
// That of cells is u8 keys[n] and u16 cells[n]. n is a multiple of 32. The words are x = distance B = D + phi, with D in
// the top ten bits. A sign site has no cells. It also serves for plain *sums* of either sign, which are their own distances.
//
// An x that needs more words is *boxed*: its top word then has a D in [-32, 0), and names a box in the buffer's heap.
// Its other words mean nothing, and its level and cell stay true.
#pragma once
#include "cells.cuh"

namespace exact {

// An Entry of gadgets.py. B = 2^(first + 4 level).
struct Site {
  Kind kind;
  int first, last, words;

  static Site named(const Card &c, std::string_view name);
  HD constexpr int bytes() const { return 4 * words + 1 + (last > 255); }  // of a distance
  HD int levelOf(int length) const { return min(u32(9 - first - length) >> 2, u32(last)); }
};

constexpr u32 BOXED = 0xf8000000, PHI = 0x3fffff;  // in a top word

// All sites share one heap. It has a *ring* on the card, and one on the host for what doesn't fit there. If both are full,
// the batch ends. A ring keeps what came since the oldest live codes began. Entries take turns among its interleaved *strands*.
struct Heap {
  static constexpr u32 STRANDS = 1021, MOST = 43, MOST_UNITS = MOST / 4 + 1;  // words and units of a box
  static constexpr u32 ON_HOST = 1 << 26;                                     // in a top word
  uint4 *units;  // of the card's ring

  // Always on the card. A ring's last box may pass its room, and one more takes all that overflow.
  struct Ring {
    u32 used[STRANDS], oldest[STRANDS], room, peak, code;
    uint4 *units;
    volatile u32 *fault, *shown;  // the latter gets the peak
  } *rings;

  // The count of its words, and then x from the top.
  struct Box {
    uint4 *start;

    HD uint4 &unit(int i) const { return start[i * STRANDS]; }
    HD u32 &operator[](int i) const { return ((u32 *)&unit((i + 1) >> 2))[(i + 1) & 3]; }
    HD int size() const { return u8((*this)[-1]); }
  };

  HD Box box(u32 entry, u32 top) const { return {(top & ON_HOST ? rings[1].units : units) + u64(top % ON_HOST) * STRANDS + entry % STRANDS}; }

  // A new box's top word.
  HD u32 take(u32 entry, int words) const {
    const u32 strand = entry % STRANDS;
#pragma unroll 1
    for (u32 onHost = 0; onHost < 2; onHost++) {
      Ring &ring = rings[onHost];
      const u32 end = ring.oldest[strand] + ring.room;
      if (!onHost && ((volatile u32 *)ring.used)[strand] + words / 4 >= end) continue;  // A failed attempt would waste room.
#ifdef __CUDA_ARCH__
      const u32 first = atomicAdd(ring.used + strand, words / 4 + 1);
#else
      const u32 first = __atomic_fetch_add(ring.used + strand, words / 4 + 1, __ATOMIC_RELAXED);
#endif
      if (onHost && !first && !ring.peak) *ring.shown = 1;
      if (first + words / 4 < end) return BOXED + onHost * ON_HOST + first % ring.room;
      if (onHost && first <= end && !*ring.fault) *ring.fault = ring.code;
    }
    return BOXED + rings->room + MOST_UNITS;
  }
};

template <int L> struct Code {
  Words<L> x;
  int level;
  Cell cell;

  HD u32 top() const { return x.w[L - 1]; }
  HD bool boxed() const { return top() >= BOXED; }
};

template <int L> HD u32 bf16Of(const Code<L> &code) { return bf16Of(code.cell); }

// V neighbours in an array, from a multiple of V.
template <class T, int V> struct alignas(sizeof(T) * V < 16 ? sizeof(T) * V : 16) Run {
  T at[V];
};

template <int V, class T> HD void putRun(T *to, auto get) {
  constexpr int PER = 4 / sizeof(T) <= V ? 4 / sizeof(T) : 1;
  Run<std::conditional_t<(PER > 1), u32, T>, V / PER> run;
  UNROLL for (int v = 0; v < V; v++) run.at[v / PER] = (v % PER ? run.at[v / PER] : 0) | u32(T(get(v))) << 32 / PER * (v % PER);
  *(decltype(run) *)to = run;
}

// Codes of any number of words. Absent arrays are null.
struct AnyCodes {
  Site site;
  i64 n;
  u32 *words;
  u8 *levels, *highs, *keys;
  u16 *cells;
  Heap heap;
  u32 row, live;  // With --padding skip: past the first so many entries of a row, all sums are 0. Multiples of 128.
  u32 user;       // their number among the heap's
  u32 span;
  Fe *factors;  // Bare sums lack a whole number under 2^22, one for every span of entries.

  AnyCodes() = default;
  // From the roles prefix + "distances" and prefix + "cells", or either. The role of sums may be the bare prefix.
  AnyCodes(Card &c, const Json &bufs, const std::string &prefix, std::string_view site);
  // Distances in scratch memory.
  AnyCodes(Card &c, i64 n, Site site);
  AnyCodes(Site site, i64 n, u8 *distances, u8 *keys, Heap heap);

  // In a step: begins these codes anew. After it each entry may be encoded once.
  void clear(Card &c) const;
  // With --boxes 1, a step that prints which share of the entries needs more than 32, 40, ... 160 bits.
  Step survey(Card &c, const std::string &name) const;

  // A row's padding repeats its first 128 entries. The rest is NOT WRITTEN, unless some reader asks for it while loading.
  struct Padding {
    bool whole = false;
  };
  void readsAllPadding(Card &c) const { c.state<Padding>().whole |= live + 128 < row && (site.kind != SIGN || site.words == 2); }  // Margins are always whole.
  static bool padsAll(Card &c) { return c.state<Padding>().whole || c.option("dump") != ""; }
  HD bool holds(u32 i, bool all) const { return all || source(i) == i; }
  HD u32 source(u32 i) const { return i - (max(int(i % row - live), 0) & -128); }
  HD int factor(u32 i) const { return span ? factors[i / span].lo : 1; }
  HD Heap::Box box(i64 i, u32 top) const { return heap.box(i, top); }
  HD u32 top(i64 i) const { return words[(site.words - 1) * n + i]; }
  HD int level(i64 i) const { return levels[i] + (highs ? 256 * highs[i] : 0); }
  HD Cell cell(i64 i) const { return keys ? Cell::of(site.kind, keys[i], cells[i]) : Cell{0, 0}; }
  // The words of x from the top, boxed or not.
  HD int size(i64 i) const { return top(i) >= BOXED ? box(i, top(i)).size() : site.words; }
  HD u32 word(i64 i, int j) const { return top(i) >= BOXED ? box(i, top(i))[j] : words[(site.words - 1 - j) * n + i]; }

  // These add factor 2^e times x, or times the distance.
  HD void addScaled(Long &sum, i64 i, i64 factor = 1, int e = 0) const {
    const int count = size(i);
    if (top(i)) sum.addWords(count, [&](int j) { return word(i, count - 1 - j); }, e + 10 - 32 * count, factor);
  }
  HD void addDistance(Long &sum, i64 i, i64 factor = 1, int e = 0) const { addScaled(sum, i, factor, e - site.first - 4 * level(i)); }
};

// Leaves the distance in S.
template <int L> __host__ __device__ __noinline__ Code<L> encodeLong(Site site, Heap heap, u32 entry, Long &S, bool masked) {
  Code<L> code;
  code.cell = takeCell(site.kind, S, masked), code.level = site.levelOf(S.length());
  const int top = 10 - site.first - 4 * code.level, count = min((top - S.lowest() + 31) >> 5, int(Heap::MOST));
  UNROLL for (int l = 0; l < L; l++) code.x.w[l] = S.window(top - 32 * (L - l));
  if (count > L || code.boxed()) {
    const Heap::Box box = heap.box(entry, code.x.w[L - 1] = heap.take(entry, count));
    for (int j = -1; j < count; j++) box[j] = j < 0 ? count : S.window(top - 32 * (j + 1));
  }
  return code;
}

template <int L, int N> __host__ __device__ __noinline__ Code<L> encodeUnusual(Site site, Heap heap, u32 entry, Number<N> S) {
  Long whole(S);
  return encodeLong<L>(site, heap, entry, whole, false);
}

// The code of a sum in a usual cell, in as many words as the sum has. It calls nothing and boxes nothing.
template <int N> HD Code<N> usualCode(const Site &site, Number<N> S, const Found &found) {
  const u32 side = -(found.cell.n & 1);
  UNROLL for (int l = 0; l < N; l++) {
    const int kept = max(found.width - S.e - 32 * l, 0);
#ifdef __CUDA_ARCH__
    const u32 above = __funnelshift_lc(0, ~0u, kept);
#else
    const u32 above = kept < 32 ? ~0u << kept : 0;
#endif
    if (site.kind != SIGN) S.m.w[l] = (S.m.w[l] & ~above) | (side & above);
  }
  const int level = site.levelOf(S.length());
  return {S.m << (S.e + site.first + 4 * level + 32 * N - 10), level, found.cell};
}

template <int L> struct Codes : AnyCodes {
  Codes() = default;
  HD explicit Codes(const AnyCodes &any) : AnyCodes(any) {}
  Codes(Card &c, const auto &...where) : AnyCodes(c, where...) { REQUIRE(site.words == L); }

  // The code of entry i, for put. The top four bits of S.m are equal, and S lies on the site's grid and in its range.
  template <Kind KIND, int N> HD Code<L> encode(i64 i, const Number<N> &S, bool masked = false) const {
    const Found found = findCell(KIND, S, masked);
    if (__builtin_expect(!found.usual, 0)) return encodeUnusual<L>(site, heap, i, S);
    return fitted(i, usualCode({KIND, site.first, site.last, L}, S, found));
  }
  // This uses S up.
  template <Kind KIND> HD Code<L> encode(i64 i, Long &S, bool masked = false) const { return encodeLong<L>(site, heap, i, S, masked); }

  // A code that will be replaced takes no box.
  template <int N> HD Code<L> fitted(i64 i, const Code<N> &full, bool replaced = false) const {
    auto word = [&](int j) { return j < N ? full.x.w[(4 * N - 1 - j) % N] : 0; };
    Code<L> code = {wordsOf<L>(0), full.level, full.cell};
    u32 rest = 0;
    UNROLL for (int j = 0; j < L; j++) code.x.w[L - 1 - j] = word(j);
    UNROLL for (int j = L; j < N; j++) rest |= word(j);
    if (__builtin_expect(rest && !replaced, 0)) {
      u32 count = L + 1;
      UNROLL for (int j = L + 1; j < N; j++) count = word(j) ? j + 1 : count;
      const Heap::Box box = heap.box(i, code.x.w[L - 1] = heap.take(i, count));
      UNROLL for (int j = 0; j <= N; j += 4) {
        if (j <= count) box.unit(j / 4) = {j ? word(j - 1) : count, word(j), word(j + 1), word(j + 2)};
      }
    }
    return code;
  }

  // Of a code that isn't boxed. It may need all of its bits.
  HD Number<L> distance(const Code<L> &code) const { return {code.x, 10 - 32 * L - site.first - 4 * code.level}; }

  // Entries i to i + V - 1, with i a multiple of V.
  template <int V> HD void putWords(i64 i, const Code<L> (&code)[V]) const {
    UNROLL for (int l = 0; l < L; l++) putRun<V>(words + l * n + i, [&](int v) { return code[v].x.w[l]; });
  }
  template <int V> HD void put(i64 i, const Code<L> (&code)[V]) const {
    putWords(i, code);
    putRun<V>(levels + i, [&](int v) { return code[v].level; });
    if (highs) putRun<V>(highs + i, [&](int v) { return code[v].level >> 8; });
    if (!keys) return;
    putRun<V>(keys + i, [&](int v) { return code[v].cell.key; });
    putRun<V>(cells + i, [&](int v) { return code[v].cell.n; });
  }

  template <int V> HD void readWords(i64 i, Code<L> (&code)[V]) const {
    UNROLL for (int l = 0; l < L; l++) {
      const auto run = *(const Run<u32, V> *)(words + l * n + i);
      UNROLL for (int v = 0; v < V; v++) code[v].x.w[l] = run.at[v];
    }
  }
  template <int V> HD void read(i64 i, Code<L> (&code)[V]) const {
    readWords(i, code);
    const auto level = *(const Run<u8, V> *)(levels + i);
    UNROLL for (int v = 0; v < V; v++) code[v].level = level.at[v], code[v].cell = {0, 0};
    if (highs) {
      const auto high = *(const Run<u8, V> *)(highs + i);
      UNROLL for (int v = 0; v < V; v++) code[v].level += 256 * high.at[v];
    }
    if (!keys) return;
    const auto key = *(const Run<u8, V> *)(keys + i);
    const auto bits = *(const Run<u16, V> *)(cells + i);
    UNROLL for (int v = 0; v < V; v++) code[v].cell = Cell::of(site.kind, key.at[v], bits.at[v]);
  }

  HD void put(i64 i, const Code<L> &code) const {
    const Code<L> one[1] = {code};
    put(i, one);
  }

  HD Code<L> read(i64 i) const {
    Code<L> one[1];
    read(i, one);
    return one[0];
  }
};

// What prepare<L>() returns, for a site's L.
Step withWords(const Site &site, auto prepare) {
#ifdef FOUR_WORDS
  if (site.words == 4) return prepare.template operator()<4>();
#endif
  REQUIRE(site.words <= 3);
  if (site.words < 2) return prepare.template operator()<1>();
  if (site.words == 2) return prepare.template operator()<2>();
  return prepare.template operator()<3>();
}

}  // namespace exact
