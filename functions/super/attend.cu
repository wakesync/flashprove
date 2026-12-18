// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// From q, k and v to attention's output. No score is ever stored: q k is multiplied for the rows' tops, again for the
// weights that mix the values, and a third time when the table is wanted.
#pragma nv_diag_suppress 2908
#include "../ints/contract.cuh"
#include "../tiles.h"
#include "falling.cuh"

namespace super {
namespace {

using cute::_1, cute::_2, cute::_3, cute::_4, cute::_8, cute::_32, cute::_64, cute::_128, cute::get, cute::tuple;
using floats::exchangeWithin, floats::turnBytes;

constexpr int PLANES = GAP + FALL_STEPS + 1 + FALL_GATES;
constexpr int FACTOR = AVERAGE - FALL_BITS + 1, TIES_AT = 40;
static_assert(QUERY.bits + KEY.bits + ceilLog2(HEAD) < GAP && PLANES % 16 == 0 && FALL_STEPS == 15);
template <int BITS> using Sums = Digits<(FALL_BITS + BITS + VALUE.bits) / 8 * 8>;  // for positions of so many bits
using Total = unsigned long long;  // of a row's weights, and from the bit TIES_AT the number of scores at its top

// A row is a position with one of a key head's queries. A run is a row's 32 scores in one tile of the triangle.
// A band has the runs of the spans from first to end.
struct Sizes {
  int slots, positions, heads, queries, first, end;
  bool folded = false;  // whether runs are stored as menu/folded.py says

  Sizes() = default;
  Sizes(const Json &config, const Json &call)
      : slots(config["slots"].num()), positions(config["positions"].num()), heads(config["key_heads"].num()), queries(config["queries"].num() / heads),
        first(call["args"]["first"].num(0)), end(call["args"]["end"].num(spans())) {}

  HD int spans() const { return positions / 32; }
  HD int spanRows() const { return 32 * queries; }
  HD int rows() const { return positions * queries; }
  HD int word(int slot, int row, int head) const { return (slot * rows() + row) * heads + head; }
  HD i64 run(int slot, int span, int keySpan, int head) const {
    return (i64)(((slot * end * (end + 1) - (slot + 1) * first * (first + 1) + span * (span + 1)) / 2 + keySpan) * heads + head) * spanRows();
  }
};

__shared__ uint4 staging[8][4][41];

// A warp has the runs of eight rows in four tiles, of which the first few exist. A thread has one run.
struct Run {
  i64 first;
  int nextTile, tiles, word, last;  // the row's number among all; the last key of its tile that it sees
  int own;                          // If the triangle is folded, where the run lies, or -1.
  bool folded;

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
      const int moved = __shfl_sync(~0u, own, 4 * row + tile);
      const i64 at = folded ? moved : tile < tiles ? first + (tile * nextTile + row) : -1;
      if (at >= 0) ((uint4 *)out)[at * (pitch / 16) + piece] = staged[piece][4 * row + tile + row / 2 * 2];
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

  Sizes s;
  cutlass::FastDivmod byQueries;
  Starts starts;
  Use use;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    const int row = 64 * get<0, 2>(tile) + thread / 4, position = byQueries.div(row), span = position / 32, keySpan = 4 * get<1, 1>(tile);
    const int head = get<3, 0>(tile), slot = get<3, 1>(tile);
    const int own = keySpan + thread % 4, last = own < starts.first(slot * s.spans() + span) ? -1 : position - 32 * own;
    i32 scores[32];
    UNROLL for (int i = 0; i < 32; i++) scores[i] = sums(4 * i) + 256u * (sums(4 * i + 1) + sums(4 * i + 2) + 256 * sums(4 * i + 3));
    const Fold at(s.spans(), span, own);
    const int folded = (((slot * s.positions + 32 * at.row + position % 32) * (s.spans() / 2 + 1) + at.fold) * s.heads + head) * s.queries + row - position * s.queries;
    use(Run{s.run(slot, span, keySpan, head) + (row / 8 * 8 - span * s.spanRows()), s.heads * s.spanRows(), span + 1 - keySpan,
            s.word(slot, row, head), last, at.row < 0 ? -1 : folded, s.folded}, scores);
  }
};

template <class Use> Step withScores(Card &c, const Json &j, Use use, bool folded = false) {
  const Json &b = j["bufs"];
  Sizes s(c.config(), j);
  s.folded = folded;
  Digits<QUERY.bits> q(c, b["q"]);
  Digits<KEY.bits> k(c, b["k"]);
  REQUIRE(s.first * s.spanRows() % 128 == 0 && s.end * s.spanRows() % 128 == 0);
  std::vector<int4> tiles;
  for (int m = s.first * s.spanRows() / 64; 64 * m < s.end * s.spanRows(); m += 2)
    for (int n = 0; 128 * n * s.queries < 64 * m + 128; n++)
      for (int i = 0; i < 2 * s.heads; i++) tiles.push_back({m + i % 2, n, i / 2, 0});
  i64 line = s.heads * HEAD;
  return ints::Contraction<Scores<Use>>::prepare(c, {s, s.queries, {c, b}, use}, {{8, 2, s.rows() / 8}, {2, s.spans(), 32}, HEAD, {s.heads, s.slots}},
                                                 (i8 *)q.p, {{line, q.n, 8 * line}, {}, {HEAD, s.rows() * line}},
                                                 (i8 *)k.p, {{k.n, 32 * line, line}, {}, {HEAD, s.positions * line}},
                                                 {{}, {c.constant(tiles), (u32)tiles.size(), (u32)s.slots}});
}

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

struct Weigh {
  Falling falling;
  Digits<FALL_BITS> weights;
  Total *totals;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    const i32 top = __ldg(falling.tops + run.word);
    u32 words[32], bytes[4][8], sum = 0, ties = 0;
    UNROLL for (int i = 0; i < 32; i++) {
      sum += words[i] = falling(top, scores[i], i <= run.last).weight() + 0x8080;
      ties += i <= run.last && scores[i] == top + FLOOR;
    }
    sortBytes(words, 0x8080, bytes);
    UNROLL for (int d = 0; d < 3; d++) run.store(weights.p + d * weights.n, 32, bytes[d]);
    Total total = sum - 32 * 0x8080 + ((Total)ties << TIES_AT);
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
      run.store(table.p + first, 4 * PLANES, planes);
    }
  }
};

// v with the keys last: (slot, head, line, key). The lines are in the order that Mix wants.
__global__ void __launch_bounds__(256) turnValues(Sizes s, Digits<VALUE.bits> v, i8 *out) {
  const int slot = blockIdx.z, head = blockIdx.y, key = 32 * blockIdx.x + threadIdx.x % 8 * 4, first = threadIdx.x / 8 * 4;
  UNROLL for (int d = 0; d < 2; d++) {
    u32 w[4];
    UNROLL for (int i = 0; i < 4; i++) w[i] = *(const u32 *)(v.p + d * v.n + ((i64)(slot * s.positions + key + i) * s.heads + head) * HEAD + first);
    turnBytes(w);
    UNROLL for (int i = 0; i < 4; i++) {
      const int line = first / 64 * 128 + (first % 16 + i) * 8 + first / 16 % 4 * 2 + d;
      *(u32 *)(out + ((i64)(slot * s.heads + head) * 2 * HEAD + line) * s.positions + key) = w[i];
    }
  }
}

// The weights times v, for one span of queries. A tile is 64 rows by 64 coordinates, with all their digits.
// It follows functions/ints/attend.cu.
template <class Sums> struct Mix {
  using Shape = tuple<tuple<int, int>, int, tuple<int, int>, tuple<int, int>>;
  using Tile = tuple<tuple<_64, _3>, _128, tuple<_32, _4>>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64>, tuple<_1, i64>, tuple<i64, i64>>;
  using StrideB = tuple<i64, tuple<_1, _32>, tuple<i64, i64>>;
  using SwizzleA = cute::GMMA::Layout_K_SW32_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedPingpong;
  using Order = void;

  Sizes s;
  Sums out;
  int span;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    UNROLL for (int e = 0; e < 2; e++) {
      const int row = 64 * get<0, 0>(tile) + thread / 32 * 16 + 8 * e + thread % 32 / 4;
      if (row >= s.spanRows()) return;
      u32 w[2][4][4];
      UNROLL for (int j = 0; j < 16; j++) {
        auto part = [&](int a, int b) { return sums(64 * a + 4 * j + 2 * e + b); };
        const u64 sum = Sums::BIAS + part(0, 0) + 0x100ll * (part(0, 1) + part(1, 0)) + 0x10000ll * (part(1, 1) + part(2, 0)) + 0x1000000ll * part(2, 1);
        w[0][j / 4][j % 4] = sum, w[1][j / 4][j % 4] = sum >> 32;
      }
      u8 *to = out.p + (i64)s.word(get<3, 1>(tile), span * s.spanRows() + row, get<3, 0>(tile)) * HEAD + 64 * get<1>(tile) + thread % 4 * 16;
      UNROLL for (int i = 0; i < 8; i++) turnBytes(w[i / 4][i % 4]);
      UNROLL for (int d = 0; d < Sums::COUNT; d++) {
        auto digit = [&](int i) { return w[d / 4][i][d % 4] ^ 0x80808080; };
        *(uint4 *)(to + d * out.n) = {digit(0), digit(1), digit(2), digit(3)};
      }
    }
  }

  Step prepare(Card &c, Digits<FALL_BITS> weights, const i8 *values) const {
    i64 head = 2 * HEAD * s.positions;
    return ints::Contraction<Mix>::prepare(c, *this, {{s.spanRows(), 3}, 2 * HEAD, {32, span + 1}, {s.heads, s.slots}},
                                           (i8 *)weights.p + 32 * s.run(0, span, 0, 0),
                                           {{32, weights.n}, {{}, 32 * s.run(0, 0, 1, 0)}, {32 * s.run(0, 0, 0, 1), 32 * s.run(1, 0, 0, 0)}},
                                           values, {s.positions, {}, {head, s.heads * head}});
  }
};

template <int BITS> using Words = Table<GAP + BITS + FACTOR + 2 * (FALL_BITS + BITS)>;

// A warp has one head of one span.
template <int BITS> __global__ void rowWords(int heads, const i32 *tops, const Total *totals, Words<BITS> table, u32 *factors) {
  const int at = blockIdx.x * blockDim.x + threadIdx.x, run = at / 32, word = (run / heads * 32 + at % 32) * heads + run % heads;
  const u64 total = totals[word], ties = total >> TIES_AT;
  u64 factor;
  table.store(at, field<GAP>(tops[word]) + field<BITS>(ties - 1) + divided<FACTOR, FALL_BITS + BITS>(1ull << AVERAGE, total - (ties << TIES_AT), factor));
  factors[word] = factor;
}

template <bool TABLE, class Sums> __global__ void average(Sums sums, const i32 *factors, Table<MIXED.total + 1> table, Digits<VALUE.bits> out) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x), factor = factors[at / HEAD];
  i64 sum[4];
  i32 o[4];
  Bits<MIXED.total + 1> entries[4];
  sums.load(at, sum);
  UNROLL for (int i = 0; i < 4; i++) entries[i] = rounded<MIXED>(factor * sum[i], o[i]);
  if (TABLE) table.store(at, entries);
  if (out.p) out.store(at, o);
}

}  // namespace

CALL(super_tops) {
  const Json &b = j["bufs"];
  i32 *tops = c.at<i32>(b["tops"]);
  i64 words = c.buffer(b["tops"]).n;
  Step find = withScores(c, j, FindTops{tops});
  return [=, &c] {
    CUDA(cudaMemsetAsync(tops, 0, 4 * words, c.stream));
    find();
  };
}

CALL(super_scores) {
  const Json &b = j["bufs"];
  REQUIRE(b.has("table"));
  const Sizes s(c.config(), j);
  const bool folded = c.config()["folded"].flag();
  const i64 runs = folded ? (i64)s.word(s.slots, 0, 0) * (s.spans() / 2 + 1) : s.run(s.slots, s.first, 0, 0);
  return withScores(c, j, LayScores{{c, b}, {c, b["table"], 32 * runs}, optional<FALL_BITS>(c, b, "weights"),
                                    optional<15>(c, b, "coarse"), optional<7>(c, b, "fine")}, folded);
}

CALL(super_attend) {
  return byLength(c, [&](auto bits) -> Step {
    const Json &b = j["bufs"];
    const Sizes s(c.config(), j);
    const int words = s.word(s.slots, 0, 0);
    Weigh weigh{{c, b}, {c, b["weights"]}, c.scratch<Total>(words)};
    Digits<VALUE.bits> v(c, b["v"]);
    Words<bits> table(c, b["words"], words);
    u32 *factors = c.at<u32>(b["factors"]);
    i8 *values = c.scratch<i8>(2 * v.n);
    std::vector<Step> steps{withScores(c, j, weigh)};
    for (int span = 0; span < s.spans(); span++) steps.push_back(Mix<Sums<bits>>{s, {c, b["sums"]}, span}.prepare(c, weigh.weights, values));
    return [=, &c] {
      CUDA(cudaMemsetAsync(weigh.totals, 0, sizeof(Total) * words, c.stream));
      turnValues<<<dim3(s.spans(), s.heads, s.slots), 256, 0, c.stream>>>(s, v, values);
      for (const Step &step : steps) step();
      rowWords<bits><<<words / 128, 128, 0, c.stream>>>(s.queries * s.heads, weigh.falling.tops, weigh.totals, table, factors);
    };
  });
}

CALL(super_average) {
  return byLength(c, [&](auto bits) -> Step {
    const Json &b = j["bufs"];
    Sums<bits> sums(c, b["sums"]);
    Table<MIXED.total + 1> table{};
    Digits<VALUE.bits> out{};
    if (b.has("table")) table = {c, b["table"], sums.n};
    if (b.has("o")) out = {c, b["o"]};
    const i32 *factors = c.at<i32>(b["factors"]);
    return [=, &c] {
      (table.p ? average<true, Sums<bits>> : average<false, Sums<bits>>)<<<sums.n / 1024, 256, 0, c.stream>>>(sums, factors, table, out);
    };
  });
}

}  // namespace super
