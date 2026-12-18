// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// super's attention for requests of several chunks (far_super.py). The products and the table follow
// ../super/attend.cu, and the join of segments follows ../planes/whole.cu.
#pragma nv_diag_suppress 2908
#include "../ints/contract.cuh"
#include "../ints/sixteen.cuh"
#include "../super/falling.cuh"
#include "../tiles.h"
#include "deal.h"

namespace super {
namespace {

using cute::_1, cute::_2, cute::_4, cute::_8, cute::_32, cute::_128, cute::get, cute::tuple;
using floats::exchangeWithin, floats::turnBytes;
using ints::Field, ints::fieldOf, ints::lay;
using Numbers = ints::Digits;
using Total = unsigned long long;

constexpr int PLANES = GAP + FALL_STEPS + 1 + FALL_GATES;
constexpr int CLOSE_AT = 36, TOPS_AT = 50;  // Above a sum of weights: the keys within a step of the top, and those at it.
constexpr int FACTOR_BITS = 32, MOST_WEIGHTS = 32;
constexpr u64 BIAS_64 = (u64)ints::BIAS << 32 | ints::BIAS;
constexpr u128 BIAS_128 = (u128)BIAS_64 << 64 | BIAS_64;

// A row is a position with one of a key head's queries, and a word is a row with a key head. Lists have the words of two slots.
struct Sizes {
  int positions, heads, queries, segment;  // the last in spans, of an earlier chunk

  HD int spans() const { return positions / 32; }
  HD int rows() const { return positions * queries; }
  HD int word(int slot, int row, int head) const { return (slot * rows() + row) * heads + head; }
  HD int words() const { return word(2, 0, 0); }
};

// A band of one slot's rows, with keys of its own chunk or with two segments of an earlier one.
struct Meeting {
  const i8 *q, *k, *values;  // those of the slot, and of the first key
  i64 qn, kn;
  int own;          // the slot, or -1 for earlier keys
  int words;        // where its words begin
  int first, rows;  // the band
  int keys, pitch;  // those that the band meets, and those in a line of values
};

__shared__ uint4 staging[8][4][41];

// A thread has a row's 32 scores with one span of keys. Its warp has eight rows and four spans.
struct Run {
  int word, last;  // the last key that it sees
  int at;          // where it is stored, or -1

  // The threads trade their words, so that each instruction fills whole sectors of memory.
  template <int N> DEVICE void store(void *out, int pitch, const u32 (&w)[N]) const {
    constexpr int PIECES = N / 4;
    if (!out) return;  // for all threads: the call lacks this role
    auto staged = staging[threadIdx.x / 32 % 8];
    const int lane = threadIdx.x % 32;
    UNROLL for (int i = 0; i < PIECES; i++) staged[i][lane + lane / 8 * 2] = make_uint4(w[4 * i], w[4 * i + 1], w[4 * i + 2], w[4 * i + 3]);
    __syncwarp();
    UNROLL for (int i = 0; i < PIECES; i++) {
      const int piece = lane % PIECES, row = lane / PIECES % 8, tile = (32 * i + lane) / PIECES / 8;
      const i64 to = __shfl_sync(~0u, at, 4 * row + tile);
      if (to >= 0) ((uint4 *)out)[to * (pitch / 16) + piece] = staged[piece][4 * row + tile + row / 2 * 2];
    }
    __syncwarp();
  }
};

// q k on both digits of each. A tile of the product is 64 rows by four spans of keys. All threads call use(run, scores).
template <class Use> struct Scores {
  using Shape = tuple<tuple<int, int, int>, tuple<int, int, int>, int, tuple<int, int>>;
  using Tile = tuple<tuple<_8, _2, _8>, tuple<_2, _4, _32>, _128>;
  using Cluster = tuple<_2, _1, _1>;
  using StrideA = tuple<tuple<i64, i64, i64>, _1, tuple<i64, i64>>;
  using StrideB = StrideA;
  using SwizzleA = cute::GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = ints::ListedTiles;
  static constexpr bool LAYS = requires(Use use) { use.table; };

  Sizes s;
  Meeting m;
  cutlass::FastDivmod byQueries, bySegment;
  Use use;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    const int inBand = 64 * get<0, 2>(tile) + thread / 4, row = m.first + inBand, position = byQueries.div(row), query = row - position * s.queries;
    const int head = get<3, 0>(tile), keySpan = 4 * get<1, 1>(tile) + thread % 4, half = bySegment.div(keySpan);
    const bool own = m.own >= 0;
    const int slot = own ? m.own : half;
    i32 scores[32];
    UNROLL for (int i = 0; i < 32; i++) scores[i] = sums(4 * i) + 256u * (sums(4 * i + 1) + sums(4 * i + 2) + 256 * sums(4 * i + 3));
    int at = (3 * (head * m.rows + inBand) - 2 * (thread / 4)) * (m.keys / 32) + keySpan;
    if constexpr (LAYS) {
      const Fold folded(s.spans(), position / 32, keySpan);
      const int place = own ? (slot * s.positions + 32 * folded.row + position % 32) * (s.spans() / 2 + 1) + folded.fold
                            : (slot * s.positions + position) * s.segment + keySpan - half * s.segment;
      at = own && folded.row < 0 ? -1 : (place * s.heads + head) * s.queries + query;
    }
    use(Run{m.words + s.word(slot, row, head), own ? position - 32 * keySpan : 31, at}, scores);
  }

  static Step prepare(Card &c, const Sizes &s, const Meeting &m, Use use) {
    std::vector<int4> tiles;
    for (int down = 0; 64 * down < m.rows; down += 2)
      for (int across = 0; 128 * across < m.keys; across++)
        for (int i = 0; i < 2 * s.heads; i++) tiles.push_back({down + i % 2, across, i / 2, 0});
    const i64 line = s.heads * HEAD;
    return ints::Contraction<Scores>::prepare(c, {s, m, s.queries, s.segment, use}, {{8, 2, m.rows / 8}, {2, m.keys / 32, 32}, HEAD, {s.heads, 1}},
                                              m.q + m.first * line, {{line, m.qn, 8 * line}, {}, {HEAD, m.rows * line}},
                                              m.k, {{m.kn, 32 * line, line}, {}, {HEAD, m.keys * line}},
                                              {{}, {c.constant(tiles), (u32)tiles.size(), 1}});
  }
};

struct FindTops {
  i32 *tops;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    i32 best = FLOOR;
    UNROLL for (int i = 0; i < 32; i++) best = i <= run.last ? ::max(best, scores[i]) : best;
    UNROLL for (int across = 1; across < 4; across *= 2) best = ::max(best, __shfl_xor_sync(~0u, best, across));
    if (threadIdx.x % 4 == 0) atomicMax(tops + run.word, best - FLOOR);
  }
};

// The signed digits of 32 numbers, to which this bias was added.
DEVICE void sortBytes(const u32 (&words)[32], u32 bias, u32 (&bytes)[4][8]) {
  UNROLL for (int i = 0; i < 8; i++) {
    u32 w[4] = {words[4 * i], words[4 * i + 1], words[4 * i + 2], words[4 * i + 3]};
    turnBytes(w);
    UNROLL for (int d = 0; d < 4; d++) bytes[d][i] = w[d] ^ (bias >> 8 * d & 255) * 0x01010101;
  }
}

// Bit j of word i becomes bit i of word j.
DEVICE void turnBits(u32 (&w)[32]) {
  UNROLL for (int i = 0; i < 8; i++) {
    u32 four[4] = {w[i], w[i + 8], w[i + 16], w[i + 24]};
    turnBytes(four);
    UNROLL for (int d = 0; d < 4; d++) w[i + 8 * d] = four[d];
  }
  UNROLL for (int i = 0; i < 16; i++) exchangeWithin<4>(w[i / 4 * 8 + i % 4], w[i / 4 * 8 + i % 4 + 4]);
  UNROLL for (int i = 0; i < 16; i++) exchangeWithin<2>(w[i / 2 * 4 + i % 2], w[i / 2 * 4 + i % 2 + 2]);
  UNROLL for (int i = 0; i < 16; i++) exchangeWithin<1>(w[2 * i], w[2 * i + 1]);
}

// Writes a band's weights on (head, 64 rows at a time, digit, row, key).
struct Weigh {
  Falling falling;
  i8 *weights;
  Total *totals;
  int keys;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    const i32 top = __ldg(falling.tops + run.word);
    u32 words[32], bytes[4][8], sum = 0, atTop = 0, close = 0;
    UNROLL for (int i = 0; i < 32; i++) {
      const bool seen = i <= run.last;
      const i32 gap = top + FLOOR - scores[i];
      sum += words[i] = falling(top, scores[i], seen).weight() + 0x8080;
      atTop += seen & (gap == 0), close += seen & (gap <= 1 << FALL_STEP);
    }
    sortBytes(words, 0x8080, bytes);
    UNROLL for (int d = 0; d < 3; d++) run.store(weights + d * 64 * keys, 32, bytes[d]);
    Total total = sum - 32 * 0x8080 + ((Total)close << CLOSE_AT) + ((Total)atTop << TOPS_AT);
    UNROLL for (int across = 1; across < 4; across *= 2) total += __shfl_xor_sync(~0u, total, across);
    if (threadIdx.x % 4 == 0) atomicAdd(totals + run.word, total);
  }
};

struct LayScores {
  Falling falling;
  Table<PLANES> table;
  Digits<FALL_BITS> weights;
  Digits<15> coarse;
  Digits<7> fine;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    const i32 top = __ldg(falling.tops + run.word);
    u32 offsets[32], marks[32], weightAndFine[32], steps[32], bytes[4][8];
    UNROLL for (int i = 0; i < 32; i++) {
      const Falling::Entry e = falling(top, scores[i], i <= run.last);
      offsets[i] = e.offset, marks[i] = __byte_perm(e.step, e.cell, 0x5410);
      weightAndFine[i] = __byte_perm(e.weight() + 0x8080, e.cell, 0x6210), steps[i] = e.step + 0x800000;
    }
    sortBytes(weightAndFine, 0x8080, bytes);
    UNROLL for (int d = 0; d < 4; d++) run.store(d < 3 ? weights.p + d * weights.n : fine.p, 32, bytes[d]);
    sortBytes(steps, 0x800000, bytes);
    UNROLL for (int d = 0; d < 2; d++) run.store(coarse.p + d * coarse.n, 32, bytes[2 + d]);

    turnBits(offsets), turnBits(marks);
    UNROLL for (int first = 0; first < PLANES; first += 16) {
      u32 planes[16];
      UNROLL for (int i = 0; i < 16; i++) {
        const int mark = first + i - GAP;
        planes[i] = mark < 0 ? offsets[(first + i) % 32] : mark < 32 ? marks[mark & 31] : 0;
      }
      run.store(table.p ? table.p + first : nullptr, 4 * PLANES, planes);
    }
  }
};

// v with the keys last: (head, line, key). The lines are in the order that Mix wants.
__global__ void __launch_bounds__(256) turnValues(const i8 *v, i64 n, int keys, i8 *out) {
  const int heads = gridDim.y, head = blockIdx.y, key = 32 * blockIdx.x + threadIdx.x % 8 * 4, first = threadIdx.x / 8 * 4;
  UNROLL for (int d = 0; d < 2; d++) {
    u32 w[4];
    UNROLL for (int i = 0; i < 4; i++) w[i] = *(const u32 *)(v + d * n + ((i64)(key + i) * heads + head) * HEAD + first);
    turnBytes(w);
    UNROLL for (int i = 0; i < 4; i++) {
      const int line = first / 64 * 128 + (first % 16 + i) * 8 + first / 16 % 4 * 2 + d;
      *(u32 *)(out + ((i64)head * 2 * HEAD + line) * keys + key) = w[i];
    }
  }
}

// Adds G times the weights times v, for one segment of keys. A tile is 64 rows by 64 coordinates, with all their digits.
// A head's coordinate 16 g + i lies at 8 i + g.
struct Mix {
  using Shape = tuple<tuple<int, int>, int, tuple<int, int>, tuple<int, int>>;
  using Tile = tuple<tuple<cute::Int<192>, _1>, _128, tuple<_128, _1>>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64>, tuple<_1, i64>, tuple<i64, i64>>;
  using StrideB = tuple<i64, tuple<_1, i64>, tuple<i64, i64>>;
  using SwizzleA = cute::GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedPingpong;
  using Order = void;

  int heads;
  ulonglong2 *mixed;
  const u32 *G;  // from the band's first word on, or null for 1
  bool begins;   // Then there is nothing yet to add to.

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    UNROLL for (int e = 0; e < 2; e++) {
      const int row = 64 * get<0, 1>(tile) + thread / 32 * 16 + 8 * e + thread % 32 / 4, word = row * heads + get<3, 0>(tile);
      const i64 times = G ? __ldg(G + word) : 1;
      ulonglong2 *out = mixed + (i64)word * HEAD + 4 * get<1>(tile) + thread % 4;
      UNROLL for (int j = 0; j < 16; j++) {
        auto part = [&](int a, int b) { return sums(64 * a + 4 * j + 2 * e + b); };
        const i64 sum = part(0, 0) + 0x100ll * (part(0, 1) + part(1, 0)) + 0x10000ll * (part(1, 1) + part(2, 0)) + 0x1000000ll * part(2, 1);
        ulonglong2 all{0, 0};
        if (!begins) all = out[8 * j];
        const u64 low = (u64)sum * times;
        all.x += low, all.y += __mul64hi(sum, times) + (all.x < low);
        out[8 * j] = all;
      }
    }
  }

  Step prepare(Card &c, const Meeting &m, const i8 *weights, int first, int keys) const {
    const i64 band = 3ll * m.rows * m.keys, head = 2 * HEAD * m.pitch;
    return ints::Contraction<Mix>::prepare(c, *this, {{192, m.rows / 64}, 2 * HEAD, {128, keys / 128}, {heads, 1}}, weights + first,
                                           {{m.keys, 192 * m.keys}, {{}, 128}, {band, heads * band}}, m.values + first,
                                           {m.pitch, {{}, 128}, {head, heads * head}});
  }
};

// A thread has 16 coordinates.
__global__ void __launch_bounds__(128) storeSums(const ulonglong2 *mixed, Numbers out, int firstWord) {
  const i64 word = blockIdx.x * 16 + threadIdx.x / 8, at = (firstWord + word) * HEAD + threadIdx.x % 8 * 16;
  const ulonglong2 *in = mixed + word * HEAD + threadIdx.x % 8;
  u32 w[3][16];
  UNROLL for (int i = 0; i < 16; i++) {
    const ulonglong2 x = in[8 * i];
    const u128 biased = ((u128)x.y << 64 | x.x) + BIAS_128;
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = biased >> 32 * k;
  }
  UNROLL for (int k = 0; k < 3; k++) ints::storeBytes(out.p + at + 4 * k * out.n, out.n, out.count - 4 * k, w[k]);
}

// A hashed table whose lanes are positions.
struct Words {
  u32 *p = nullptr;
  int width = 0;

  Words() = default;
  Words(Card &c, const Json &name, int entries) {
    if (name.type != Json::Null) p = c.at<u32>(name), width = c.buffer(name).n / (entries / 32);
  }
  DEVICE void layLast(u32 *out, Field field, u64 value) const { lay(out, field, value), lay(out, {field.first + field.planes, width - field.first - field.planes}, 0); }
};

// The near piece's, and then each far one's.
struct Home {
  Words words;
  Numbers top;
};

struct Joining {
  Sizes s;
  menu::Deal deal;
  i32 *tops, *rowTops;
  const Total *totals;
  u32 *G, weights[MOST_WEIGHTS], *factors;
  int count, finer, shift;  // of the weights
  const Home *homes;
  Field hot, over, atTop, more;
  Words words;
  Field top, ties, factor, rest, room;
  Numbers rowTop;

  // Calls f(piece, slot or segment) for each segment that a slot sees.
  DEVICE void segments(int slot, auto f) const {
    f(0, slot);
    for (int l = 0; l < deal.pieces(); l++) {
      if (deal.asks(l) == slot) f(l + 1, 0), f(l + 1, 1);
    }
  }
};

// Each segment's top becomes the row's, less whole steps.
__global__ void lowerTops(Joining j) {
  const int slot = blockIdx.y, inSlot = blockIdx.x * blockDim.x + threadIdx.x, each = j.s.words() / 2;
  i32 top = 0;
  j.segments(slot, [&](int piece, int half) { top = max(top, j.tops[(2 * piece + half) * each + inSlot]); });
  j.segments(slot, [&](int piece, int half) {
    const int word = (2 * piece + half) * each + inSlot, steps = (max(top - j.tops[word], 1) - 1) >> FALL_STEP, lowered = top - (steps << FALL_STEP);
    u32 G = 0;
    UNROLL for (int e = 0; e < MOST_WEIGHTS; e++) G |= steps == e ? j.weights[e] : 0;
    j.tops[word] = lowered, j.G[word] = G;
    j.homes[piece].top.set(half * each + inSlot, lowered + FLOOR);
  });
  j.rowTops[slot * each + inSlot] = top, j.rowTop.set(slot * each + inSlot, top + FLOOR);
}

// A warp has one head of one span. The segments' words have the key head before the query.
__global__ void layRowWords(Joining j) {
  const int heads = gridDim.x, slot = blockIdx.z, each = j.s.words() / 2, coarser = j.deal.late(slot) ? 0 : j.finer;
  const int inSlot = (32 * blockIdx.y + threadIdx.x) * heads + blockIdx.x, run = blockIdx.y * heads + blockIdx.x;
  const int turned = blockIdx.y * heads + blockIdx.x % j.s.heads * j.s.queries + blockIdx.x / j.s.heads;
  const i32 top = j.rowTops[slot * each + inSlot];
  u64 total = 0;
  u32 atTop = 0;
  j.segments(slot, [&](int piece, int half) {
    const int word = (2 * piece + half) * each + inSlot, steps = (top - j.tops[word]) >> FALL_STEP, counted = min(steps, j.count);
    const Total found = j.totals[word];
    total += found % (1ull << CLOSE_AT) * j.G[word], atTop += found >> TOPS_AT;
    const Words &t = j.homes[piece].words;
    if (!t.p) return;
    u32 *out = t.p + (i64)(half * (each / 32) + turned) * t.width;
    lay(out, {j.hot.first, j.count + 1}, 1ull << counted), lay(out, j.over, steps - counted), lay(out, j.atTop, found >> TOPS_AT);
    t.layLast(out, j.more, (found >> CLOSE_AT) % (1 << (TOPS_AT - CLOSE_AT)) - 1);
  });
  total <<= coarser;
  u128 rest = (u128)1 << j.shift, part = (u128)total << FACTOR_BITS;
  u32 factor = 0;
  for (int i = 0; i < FACTOR_BITS; i++) {  // in steps that don't follow the values
    const bool fits = rest >= (part /= 2);
    factor = 2 * factor + fits, rest -= part & -(u128)fits;
  }
  if (j.factors) j.factors[slot * each + inSlot] = factor << coarser;
  if (!j.words.p) return;
  u32 *out = j.words.p + (i64)(slot * (each / 32) + run) * j.words.width;
  lay(out, j.top, top), lay(out, j.ties, atTop - 1), lay(out, j.factor, factor), lay(out, j.rest, rest);
  j.words.layLast(out, j.room, total - 1 - (u64)rest);
}

__global__ void raiseTops(Numbers top, i32 *tops) {
  const int word = blockIdx.x * blockDim.x + threadIdx.x;
  tops[word] = top[word] - FLOOR;
}

__global__ void storeTotals(const Total *totals, Numbers out) {
  const int word = blockIdx.x * blockDim.x + threadIdx.x;
  out.set(word, totals[word] % (1ull << CLOSE_AT));
}

// From the joined sums to o. A thread has 16 coordinates, and two neighbours a run.
__global__ void __launch_bounds__(128) blend(Numbers mix, const u32 *factors, u32 *table, int width, Numbers o, int cut) {
  const i64 at = 16 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  const u64 factor = __ldg(factors + at / HEAD);
  u32 w[3][16], codes[16];
  UNROLL for (int k = 0; k < 3; k++) ints::loadBytes(mix.p + at + 4 * k * mix.n, mix.n, mix.count - 4 * k, w[k]);
  UNROLL for (int i = 0; i < 16; i++) {
    const u128 sum = ((u128)w[2][i] << 64 | (u64)w[1][i] << 32 | w[0][i]) - BIAS_128 % ((u128)1 << 96);
    const u128 y = sum * factor + ((u128)((2 << VALUE.bits) + 1) << (cut - 1));
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = y >> 32 * k;
    codes[i] = __funnelshift_r(cut < 64 ? w[1][i] : w[2][i], cut < 64 ? w[2][i] : 0, cut) + (0x8080 - (1 << VALUE.bits));
  }
  ints::storeBytes(o.p + at, o.n, o.count, codes);
  if (!table) return;
  UNROLL for (int k = 0; k < 3; k++) ints::layRun(table + at / 32 * width + 32 * k, width - 32 * k, w[k]);
}

// What the pass and a piece share.
struct Attention {
  Card &c;
  const Json &j, &b = j["bufs"], &config = c.config();
  const menu::Deal deal{c};
  const int heads = config["key_heads"].num(), positions = config["positions"].num();
  const Sizes s{positions, heads, int(config["queries"].num() / heads), positions / 64 / deal.parts};
  const Numbers q{c, j, "q"};
  int band = 4;  // in spans
  std::vector<Step> steps;
  Weigh weigh{{c, b}};
  ulonglong2 *mixed = nullptr;

  // With room for so many pieces' words.
  i32 *begin(int pieces, bool weighs) {
    REQUIRE(config["slots"].num() == 2 && s.segment % 4 == 0 && positions <= 8192 && !b.has("layout") && q.count == 2);
    REQUIRE((i64)pieces * s.words() < 1ll << 31 && (i64)s.words() * (s.spans() / 2 + 1) < 1ll << 31);
    const i64 ofSpan = 16ll * s.words();  // weights of a span of queries
    while (s.spans() % (4 * band) == 0 && 6 * band * ofSpan <= 1 << 29) band *= 2;
    i32 *tops = c.scratch<i32>((i64)pieces * s.words());
    weigh.falling.tops = tops;
    if (weighs) {
      weigh.weights = (i8 *)c.scratchApart(3 * band * ofSpan), weigh.totals = c.scratch<Total>((i64)pieces * s.words());
      mixed = c.scratch<ulonglong2>((i64)s.word(0, 32 * band * s.queries, 0) * HEAD);
      clear(weigh.totals, pieces);
    }
    return tops;
  }

  template <class T> void clear(T *words, int pieces) {
    steps.push_back([=, &c = c, bytes = sizeof(T) * pieces * s.words()] { CUDA(cudaMemsetAsync(words, 0, bytes, c.stream)); });
  }

  // A slot with its own keys (piece -1) or with a far piece's, whose roles end in "name". Its words begin at "words".
  Meeting meeting(int slot, int piece, const std::string &name, int words) {
    const Numbers k(c, j, "k" + name), v(c, j, "v" + name);
    const i64 line = heads * HEAD, keys = piece < 0 ? positions : 64 * s.segment, skipped = piece < 0 ? slot * keys * line : 0;
    const bool whole = q.n == (i64)s.words() * HEAD;  // Else it is a copy of the slot's.
    REQUIRE(k.count == 2 && k.n == (piece < 0 ? 2 : 1) * keys * line && (whole || (piece >= 0 && 2 * q.n == (i64)s.words() * HEAD)));
    Meeting m{q.p + whole * slot * s.rows() * line, k.p + skipped, nullptr, q.n, k.n, piece < 0 ? slot : -1, words, 0, 0, (int)keys, (int)keys};
    if (mixed) {
      REQUIRE(v.count == 2 && v.n == k.n);
      i8 *values = c.scratch<i8>(2 * keys * line);
      steps.push_back([=, &c = c, heads = heads] { turnValues<<<dim3(keys / 32, heads), 256, 0, c.stream>>>(v.p + skipped, v.n, keys, values); });
      m.values = values;
    }
    return m;
  }

  int bands() const { return s.spans() / band; }

  Meeting inBand(Meeting m, int number) const {
    m.rows = 32 * band * s.queries, m.first = number * m.rows;
    if (m.own >= 0) m.keys = 32 * band * (number + 1);
    return m;
  }

  template <class Use> void multiply(const Meeting &m, Use use) { steps.push_back(Scores<Use>::prepare(c, s, m, use)); }

  // Weighs a band, and calls after(first word) behind each segment's sums. Without G each segment begins anew.
  void mix(const Meeting &m, const u32 *G, auto after) {
    weigh.keys = m.keys, multiply(m, weigh);
    for (int half = 0, parts = m.own < 0 ? 2 : 1; half < parts; half++) {
      const int word = s.word(m.own < 0 ? half : m.own, m.first, 0);
      steps.push_back(Mix{heads, mixed, G ? G + m.words + word : nullptr, !G || m.own >= 0}.prepare(c, m, weigh.weights, half * m.keys / parts, m.keys / parts));
      after(word);
    }
  }

  void store(const Numbers &out, int word) {
    REQUIRE(out.count <= 12 && (!out.count || out.n == (i64)s.words() * HEAD));
    steps.push_back([=, &c = c, mixed = mixed, blocks = 2 * band * s.queries * heads] { storeSums<<<blocks, 128, 0, c.stream>>>(mixed, out, word); });
  }

  Step all() {
    return [steps = steps] { for (const Step &step : steps) step(); };
  }
};

}  // namespace

CALL(super_joined) {
  Attention a{c, j};
  const Sizes &s = a.s;
  const Json &join = j["args"]["join"], &b = a.b;
  const int pieces = a.deal.pieces(), words = s.words();
  i32 *tops = a.begin(pieces + 1, true);
  std::vector<Meeting> seen[2];
  std::vector<Home> homes{{{c, b["near_tops"], words}, {c, j, "near_top"}}};
  for (int slot : {0, 1}) seen[slot].push_back(a.meeting(slot, -1, "", 0));
  for (int l = 0; l < pieces; l++) {
    const std::string name = std::to_string(l);
    seen[a.deal.asks(l)].push_back(a.meeting(a.deal.asks(l), l, name, (l + 1) * words));
    homes.push_back({{c, b["tops" + name], words}, {c, j, "top" + name}});
  }
  auto mark = [&](const char *name) { return fieldOf(j, "near_tops", name); };
  auto field = [&](const char *name) { return fieldOf(j, "words", name); };
  Joining joining{s, a.deal, tops, c.scratch<i32>(words), a.weigh.totals, c.scratch<u32>((i64)(pieces + 1) * words), {},
                  b.has("factors") ? c.at<u32>(b["factors"]) : nullptr, (int)join["weights"].size(), (int)join["finer"].num(),
                  int(AVERAGE + join["live"].num() + join["finer"].num()), c.constant(homes), mark("hot"), mark("over"), mark("tops"), mark("more"),
                  {c, b["words"], words}, field("top"), field("ties"), field("factor"), field("rest"), field("room"), {c, j, "row_top"}};
  REQUIRE(joining.count < MOST_WEIGHTS && joining.hot.planes == joining.count && mark("dead").first == joining.hot.first + joining.count);
  REQUIRE(joining.factor.planes <= FACTOR_BITS && joining.room.planes <= 64 && joining.room.first > joining.rest.first && joining.more.first > joining.atTop.first);
  auto holds = [&](const Words &t, Field last, const Numbers &top) { return (!t.p || t.width >= last.first + last.planes) && (!top.count || top.n >= words); };
  REQUIRE(joining.shift < 128 && holds(joining.words, joining.room, joining.rowTop) && (!joining.factors || c.buffer(b["factors"]).n >= words));
  for (const Home &home : homes) REQUIRE(holds(home.words, joining.more, home.top));
  std::ranges::copy(join["weights"].nums(), joining.weights);

  a.clear(tops, pieces + 1);
  for (const auto &own : seen)
    for (const Meeting &m : own)
      for (int i = 0; i < a.bands(); i++) a.multiply(a.inBand(m, i), FindTops{tops});
  a.steps.push_back([=, &c] { lowerTops<<<dim3(words / 256, 2), 128, 0, c.stream>>>(joining); });
  for (int slot : {0, 1}) {
    for (int i = 0; i < a.bands(); i++) {
      for (const Meeting &m : seen[slot]) a.mix(a.inBand(m, i), joining.G, [](int) {});
      a.store({c, j, "mix"}, s.word(slot, a.inBand(seen[slot][0], i).first, 0));
    }
  }
  a.steps.push_back([=, &c] { layRowWords<<<dim3(s.heads * s.queries, s.spans(), 2), 32, 0, c.stream>>>(joining); });
  return a.all();
}

// Lays the near piece (-1) or a far one.
CALL(super_piece) {
  Attention a{c, j};
  const Sizes &s = a.s;
  const Json &b = a.b;
  const int piece = j["args"]["piece"].num(), words = s.words();
  const Numbers top(c, j, "top"), total(c, j, "total"), mix(c, j, "mix");
  i32 *tops = a.begin(1, total.count || mix.count);
  REQUIRE(top.n == words && piece < a.deal.pieces());
  a.steps.push_back([=, &c] { raiseTops<<<words / 128, 128, 0, c.stream>>>(top, tops); });
  const LayScores lay{a.weigh.falling, {c, b["table"], 32ll * words * (piece < 0 ? s.spans() / 2 + 1 : s.segment)},
                      optional<FALL_BITS>(c, b, "weights"), optional<15>(c, b, "coarse"), optional<7>(c, b, "fine")};
  const bool lays = b.has("table") || b.has("weights") || b.has("coarse") || b.has("fine");
  for (int slot : {0, 1}) {
    if (piece >= 0 && slot != a.deal.asks(piece)) continue;
    const Meeting m = a.meeting(slot, piece, "", 0);
    for (int i = 0; i < a.bands(); i++) {
      if (a.mixed) a.mix(a.inBand(m, i), nullptr, [&](int word) { a.store(mix, word); });
      if (lays) a.multiply(a.inBand(m, i), lay);
    }
  }
  if (total.count) a.steps.push_back([=, &c, totals = a.weigh.totals] { storeTotals<<<words / 128, 128, 0, c.stream>>>(totals, total); });
  return a.all();
}

CALL(super_blend) {
  const Json &b = j["bufs"], &join = j["args"]["join"];
  const Numbers mix(c, j, "mix"), o(c, j, "o");
  const int cut = AVERAGE + join["live"].num() + join["finer"].num();
  u32 *table = b.has("table") ? c.at<u32>(b["table"]) : nullptr;
  const int width = b.has("table") ? c.buffer(b["table"]).n / (mix.n / 32) : 0;
  REQUIRE(mix.count <= 12 && cut >= 32 && c.buffer(b["factors"]).n >= mix.n / HEAD && cut + VALUE.bits < 96 && width <= 96 && (!width || width > cut + VALUE.bits) && (!o.count || (o.count == 2 && o.n == mix.n)));
  return [=, &c, factors = c.at<u32>(b["factors"])] { blend<<<mix.n / 16 / 128, 128, 0, c.stream>>>(mix, factors, table, width, o, cut); };
}

}  // namespace super
