// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the instructions of spec/MACHINE.md, section 11, share: the two binary fields, the transform, messages and trees.
#pragma once
#include <array>
#include <map>
#include <span>

#include "tasks.h"

#define ON_CARD __device__ __forceinline__

namespace binary {

constexpr int ROWS = 64;
constexpr int GROUPS = 4;                  // of 16 rows, which fill a block of the hash
constexpr int PAGE = 64;                   // columns of a message
constexpr int TILE = 256, SPAN = 1 << 16;  // positions; card k hashes the spans k, k + cards, ...

struct alignas(16) Pair {
  u64 a, b;
};

// The halves of a product without carries, plus c.
#ifdef __CUDA_ARCH__
HD u64 low(u64 a, u64 b, u64 c = 0) {
  asm("clmad.lo.u64 %0, %1, %2, %0;" : "+l"(c) : "l"(a), "l"(b));
  return c;
}
HD u64 high(u64 a, u64 b, u64 c = 0) {
  asm("clmad.hi.u64 %0, %1, %2, %0;" : "+l"(c) : "l"(a), "l"(b));
  return c;
}
#else
inline u64 halfProduct(u64 a, u64 b, int half) {
  u64 __attribute__((vector_size(16))) x = {a}, y = {b};
  asm("vpclmulqdq $0, %1, %0, %0" : "+x"(x) : "x"(y));
  return x[half];
}
HD u64 low(u64 a, u64 b, u64 c = 0) { return halfProduct(a, b, 0) ^ c; }
HD u64 high(u64 a, u64 b, u64 c = 0) { return halfProduct(a, b, 1) ^ c; }
#endif

constexpr u64 X64 = 27;                             // x^64 in K
HD u64 quotient(u64 w) { return high(w, X64, w); }  // of w x^64 by K's modulus; twice gives w again

// A sum of products in K.
struct Sum {
  u64 lo = 0, hi = 0;
  HD Sum &add(u64 a, u64 b) { return *this = {low(a, b, lo), high(a, b, hi)}; }
  HD u64 value() const { return low(quotient(hi), X64, lo); }
};
HD u64 times(u64 a, u64 b) { return Sum().add(a, b).value(); }

// With its quotient at hand, a factor takes three instructions.
HD Pair factor(u64 w) { return {w, quotient(w)}; }
HD u64 timesPlus(u64 a, Pair w, u64 c) { return low(high(a, w.b), X64, low(a, w.a, c)); }

constexpr int WORDS = 2, MOST_POINTS = 8;
constexpr u64 TAU = 1ull << 61;  // y^2 = y + TAU

struct Ext {
  u64 w[WORDS];
};
HD Ext operator+(Ext a, Ext b) { return {a.w[0] ^ b.w[0], a.w[1] ^ b.w[1]}; }
HD void operator+=(Ext &a, Ext b) { a = a + b; }
HD Ext timesY(Ext a) { return {times(a.w[1], TAU), a.w[0] ^ a.w[1]}; }
HD Ext operator*(Ext a, Ext b) {
  Sum low = Sum().add(a.w[0], b.w[0]), middle = low;
  return {low.add(times(a.w[1], b.w[1]), TAU).value(), middle.add(a.w[0] ^ a.w[1], b.w[0] ^ b.w[1]).value()};
}
HD Ext coinOf(Digest string) { return {string.w[0], string.w[1] | 1ull << 63}; }

ON_CARD void addAtomically(u64 &to, u64 x) { asm volatile("red.global.xor.b64 [%0], %1;" ::"l"(&to), "l"(x)); }
ON_CARD void addInShared(u64 &to, u64 x) { atomicXor((u32 *)&to, x), atomicXor((u32 *)&to + 1, x >> 32); }
ON_CARD Pair read(const Pair *from) {
  const ulonglong2 x = __ldg((const ulonglong2 *)from);
  return {x.x, x.y};
}
ON_CARD u64 warpTotal(u64 x) { return __reduce_xor_sync(~0u, (u32)x) | (u64)__reduce_xor_sync(~0u, u32(x >> 32)) << 32; }
ON_CARD void startCopy(void *toShared, const Pair *from) {
  asm volatile("cp.async.cg.shared.global [%0], [%1], 16;" ::"r"((u32)__cvta_generic_to_shared(toShared)), "l"(from));
}
ON_CARD void awaitCopies() {
  asm volatile("cp.async.wait_all;" ::: "memory");
  __syncthreads();
}

// A spot in a buffer of n elements.
struct Exts {
  u64 *p;
  i64 n;
  ON_CARD Ext operator[](i64 i) const { return {p[i], p[n + i]}; }
  ON_CARD void set(i64 i, Ext x) const { p[i] = x.w[0], p[n + i] = x.w[1]; }
};
Exts extsAt(const Card &c, const Json &where);
Exts phiOf(const Card &c, const Json &j);  // null without --check
void add(Card &c, Exts to, Ext x);
Step prepareCoins(Card &c, const Json &j);

// The s_l at one point.
struct Basis {
  Ext s[32];
  Basis() = default;
  explicit Basis(Ext z) {
    for (Ext &x : s) x = z, z += z * z;
  }
  HD Ext operator[](u32 j) const {
    Ext x{1};
    for (int l = 0; j; l++, j /= 2)
      if (j % 2) x = x * s[l];
    return x;
  }
};

struct Points {
  static constexpr u32 HALF = 1 << 14;
  const Pair *table;

  // Point 2 j, as a factor.
  ON_CARD Pair even(u32 j) const {
    const Pair x = table[j % HALF], y = table[HALF + j / HALF];
    return {x.a ^ y.a, x.b ^ y.b};
  }
  // X_j at point i.
  ON_CARD u64 basis(u32 j, u32 i) const {
    u64 x = 1;
    for (; j; j /= 2, i /= 2)
      if (j % 2) x = times(x, even(i / 2).a ^ i % 2);
    return x;
  }
  // The factors that split a run of points, in the order of a heap.
  ON_CARD Pair heap(u32 run, int node) const { return node ? even((run - 1 << 31 - __clz(node)) + node) : Pair{}; }
};
Points pointsOf(Card &c);

ON_CARD void butterfly(u64 &u, u64 &v, Pair w) { u = timesPlus(v, w, u), v ^= u; }
ON_CARD void butterfly(Pair &u, Pair &v, Pair w) { butterfly(u.a, v.a, w), butterfly(u.b, v.b, w); }

// Four levels of the transform, under a node of the heap. At point 0 some factors are 0.
enum Way { FORWARD, FROM_ZERO, TRANSPOSED };
template <Way WAY = FORWARD, class T> ON_CARD void fourLevels(T (&x)[16], const Pair *heap, int node) {
#pragma unroll
  for (int k = 0; k < 32; k++) {
    const int level = WAY == TRANSPOSED ? 3 - k / 8 : k / 8, half = 8 >> level, run = k % 8 / half, i = 2 * half * run + k % half;
    const Pair w = heap[(node << level) + run];
    if constexpr (WAY == FORWARD) {
      butterfly(x[i], x[i + half], w);
    } else if (WAY == FROM_ZERO) {
      x[i] = run ? timesPlus(x[i + half], w, x[i]) : x[i], x[i + half] ^= x[i];
    } else {
      x[i] ^= x[i + half], x[i + half] = timesPlus(x[i], w, x[i + half]);
    }
  }
}

// The last eight levels for a group of rows, in the shared memory of 256 threads.
struct Tile {
  Pair heap[TILE];
  u64 values[TILE][18];

  // Thread 16 g + r brings row r's coefficients g, g + 16, ... Then thread i may read values[i].
  ON_CARD void transform(u64 (&x)[16]) {
    const int g = threadIdx.x / 16, r = threadIdx.x % 16;
    __syncthreads();
    fourLevels(x, heap, 1);
#pragma unroll
    for (int i = 0; i < 16; i++) values[16 * i + g][r] = x[i];
    __syncthreads();
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = values[16 * g + i][r];
    fourLevels(x, heap, 16 + g);
#pragma unroll
    for (int i = 0; i < 16; i++) values[16 * g + i][r] = x[i];
    __syncwarp();
  }
};

ON_CARD Blake absorbed(const void *block, Blake hash = {}, int number = 0, bool last = true) {
  Pair m[8];
#pragma unroll
  for (int i = 0; i < 8; i++) m[i] = ((const Pair *)block)[i];
  hash.block((u64 *)m, 128 * number + 128, last);
  return hash;
}

// This card's columns, wherever their pages lie.
struct Message {
  const Pair *arena;
  const u64 *pages;  // 40 bits for the first column's place, and above them the step to the next; in pairs. 0 for a page of zeros that isn't there
  u32 len;
  static HD u64 entry(i64 place, u64 step = ROWS / 2) { return place | step << 40; }
  ON_CARD u64 find(u32 page) const { return page < len / PAGE ? __ldg(pages + page) : 0; }
  ON_CARD const Pair *at(u64 found, u32 column = 0) const { return arena + (found & (1ull << 40) - 1) + u32(found >> 40) * (u64)column; }
  ON_CARD const Pair *column(u32 i) const { return at(find(i / PAGE), i % PAGE); }
};
// Writes whole blocks of a secret stream.
Step prepareSecretBytes(Card &c, void *out, i64 bytes, const std::string &key, u64 label, u64 card);
// The stream of tails and tables flows round them.
struct Islands {
  static constexpr int MOST = 64;
  u32 count = 0, first[MOST], room[MOST];  // in columns, in order

  Islands() = default;
  explicit Islands(const Json &message) {
    std::map<u32, u32> all;
    for (const Json &island : message["islands"])
      for (i64 at : island["at"].nums()) all[at] = island["room"].num();
    REQUIRE(all.size() <= MOST);
    for (auto [at, size] : all) first[count] = at, room[count++] = size;
  }
  HD u32 past(u32 column) const {
    for (u32 i = 0; i < count && column >= first[i]; i++) column += room[i];
    return column;
  }
};

// Some words of a table's long places, in slices of 2^bits words.
struct Cut {
  u32 S, A, first, end, bits, most;
  u64 at[13];

  Cut() : bits(6) {}
  Cut(u32 S, u32 A, u32 first, u32 end, u32 bits, std::span<const i64> words, u64 unit = 1)
      : S(S), A(A), first(first), end(end), bits(bits), most(words.size() - 1) {
    REQUIRE(most <= 12 && bits >= 1 && bits <= 6 && (S | first) % 2 == 0);
    for (u32 i = 0; i <= most; i++) at[i] = unit * words[i];
  }
  HD u32 slices() const { return end - first + (1 << bits) - 1 >> bits; }
  HD u32 blocks(u32 i) const { return i == most ? A >> i : A >> i & 1; }
  // Where slice m of the long place number "line" begins in the stream.
  ON_CARD u64 word(u32 line, u32 m) const {
    const u32 a = line % A, i = min(most, 31 - __clz(a ^ A));
    return at[i] + ((u64)(((line / A * slices() + m) * blocks(i) << i) + (i == most ? a : a % (1 << i))) << bits);
  }
};

#ifdef CHAIN
// Where the folded row has a term's column.
struct Columns {
  const Islands *islands;
  Cut cut;
  u32 start;
  ON_CARD u32 operator()(u32 i) const {
    return islands ? islands->past(cut.word((start + i) / cut.slices(), (start + i) % cut.slices()) / ROWS) : i;
  }
};

#endif
// The step fills its scratch memory: the list of pages, the tail and what must be copied.
std::pair<Message, Step> prepareMessage(Card &c, const Json &j);

// A node of level l stands for 2^l leaves. Each card keeps its spans' levels 8 to 16, and all levels from 16 up.
struct Nodes {
  Peers<Digest> kept;
  Digest *crown;
  u32 n, cards, spans, width;  // spans a card; a power of two for all cards' spans

  ON_CARD const Digest &ofSpan(int level, u32 i) const {
    const u32 each = SPAN >> level, span = i / each;
    return kept.p[span % cards][(spans + span / cards) * each + i % each];
  }
  ON_CARD const Digest &at(int level, u32 i) const { return level < 16 ? ofSpan(level, i) : crown[(width >> level - 16) + i]; }
};

struct Root {
  Nodes nodes;
  std::vector<Ext> z, answers;  // on (point, row)
  std::array<Ext, ROWS> mix;
};
struct Bases {
  Basis of[5];
};

// The weights after the last round.
struct Bound {
  Exts bound;
  Ext scale;
  ON_CARD Ext operator[](i64 i) const { return bound[i] * scale; }
};

struct Dense {
  Exts values, weights;
};

#ifdef CHAIN
// A term of bitfold as some columns of 64 values and weights. fill makes them, and spread adds their last weights to the folded row's.
struct ShortTerm {
  Dense columns;
  Step fill;
  std::function<void(const Bound &)> spread;
};
ShortTerm prepareSwitched(Card &c, const Json &term, const Pair *words, Exts folded, const Columns &places);
ShortTerm prepareFolds(Card &c, const Json &term, const View &piece, Exts folded, const Columns &places);
#endif

using Mix = std::array<Ext, ROWS>;

}  // namespace binary
