// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// From q, k and v to attention's output. It follows functions/super/attend.cu, with heads of any size, windows and the folded triangle.
#pragma nv_diag_suppress 2908
#include "../ints/contract.cuh"
#include "common.cuh"

namespace gained {
namespace {

using cute::_1, cute::_2, cute::_3, cute::_4, cute::_8, cute::_32, cute::_64, cute::_128, cute::get, cute::tuple;
using floats::exchangeWithin, floats::turnBytes, super::byLength, super::FALL_BITS, super::FALL_READ, super::FALL_STEPS;

constexpr int FLOOR = 1 - (1 << (GAP - 1)), PLANES = 64, TIES_AT = 40;
static_assert(GAP + FALL_STEPS + 1 + GATE_MARKS <= PLANES && FALL_STEPS == 15);
template <int BITS> using Sums = Digits<(FALL_BITS + BITS + 13) / 8 * 8>;  // for positions of so many bits
using Total = unsigned long long;  // of a row's weights, and from the bit TIES_AT the number of scores at its top

// A row is a position with one of a key head's queries. A run is a row's 32 scores on one span of keys.
struct Sizes {
  int slots, positions, heads, queries, size, window, folds;

  Sizes() = default;
  Sizes(Card &c, const Json &j)
      : slots(c.config()["slots"].num()), positions(c.config()["positions"].num()), heads(j["args"]["key_heads"].num()), queries(j["args"]["queries"].num()),
        size(j["args"]["parts"].num() * PART), window(j["args"]["window"].num()), folds(j["args"]["folds"].num()) {}

  HD int spans() const { return positions / 32; }
  HD int spanRows() const { return 32 * queries; }
  HD int rows() const { return positions * queries; }
  HD int word(int slot, int row, int head) const { return (slot * rows() + row) * heads + head; }

  // The weights that mix the values lie by slot, span, span of keys, head and row.
  HD int firstKey(int span) const { return window && span > window / 32 ? span - window / 32 : 0; }
  HD int before(int span) const { return span * (span + 1) / 2 - firstKey(span) * (firstKey(span) - 1) / 2; }
  HD i64 band(int slot, int span, int keySpan, int head) const {
    return (i64)((slot * before(spans()) + before(span) + keySpan - firstKey(span)) * heads + head) * spanRows();
  }
  HD bool inBand(int span, int keySpan) const { return firstKey(span) <= keySpan && keySpan <= span; }

  // The table's tile (functions/menu/folded.py), as row x folds + fold, or -1.
  HD int tile(int span, int keySpan) const {
    const int half = spans() / 2, back = span - keySpan, spare = span / 4 * 2 + span % 2;
    if (back < 0) return back == -1 && span % 4 < 2 && spare < half && half < folds ? spare * folds + half : -1;
    const int row = back <= half ? span : spans() - 1 - span, fold = back <= half ? back : half - 1 - keySpan;
    return fold < folds ? row * folds + fold : -1;
  }
};

__shared__ uint4 staging[8][4][41];

// A warp has the runs of eight rows on four spans of keys. A thread has one run, whose place is negative if it has none.
struct Run {
  i64 place;
  int word, first, last;  // the row's number among all; the keys that it sees

  DEVICE bool sees(int i) const { return first <= i && i <= last; }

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
      const i64 to = __shfl_sync(~0u, place, 4 * row + tile);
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

  Sizes s;
  cutlass::FastDivmod byQueries;
  Starts starts;
  Use use;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, int thread) const {
    const int row = 64 * get<0, 2>(tile) + thread / 4, position = byQueries.div(row), span = position / 32, keySpan = 4 * get<1, 1>(tile) + thread % 4;
    const int head = get<3, 0>(tile), slot = get<3, 1>(tile), back = position - 32 * keySpan;
    const bool foreign = keySpan < starts.first(slot * s.spans() + span);
    i64 place = -1;
    if (Use::FOLDED) {
      const int own = keySpan < s.spans() ? s.tile(span, keySpan) : -1;
      if (own >= 0) place = ((((i64)slot * s.spans() + own / s.folds) * 32 + position % 32) * s.folds + own % s.folds) * s.queries * s.heads + (row - position * s.queries) * s.heads + head;
    } else if (s.inBand(span, keySpan)) {
      place = s.band(slot, span, keySpan, head) + (row - span * s.spanRows());
    }
    i32 scores[32];
    UNROLL for (int i = 0; i < 32; i++) scores[i] = sums(4 * i) + 256u * (sums(4 * i + 1) + sums(4 * i + 2) + 256 * sums(4 * i + 3));
    use(Run{place, s.word(slot, row, head), s.window ? back - s.window + 1 : 0, foreign ? -1 : back}, scores);
  }
};

template <class Use> Step withScores(Card &c, const Json &j, Use use) {
  const Json &b = j["bufs"];
  const Sizes s(c, j);
  Digits<13> q(c, b["q"]), k(c, b["k"]);
  REQUIRE(s.rows() % 128 == 0);
  std::vector<int4> tiles;
  for (int m = 0; 64 * m < s.rows(); m += 2) {
    for (int n = 0; 4 * n < s.spans(); n++) {
      bool wanted = false;
      for (int span = 64 * m / s.spanRows(); span * s.spanRows() < 64 * m + 128; span++)
        for (int keySpan = 4 * n; keySpan < std::min(4 * n + 4, s.spans()); keySpan++) wanted |= Use::FOLDED ? s.tile(span, keySpan) >= 0 : s.inBand(span, keySpan);
      for (int i = 0; i < 2 * s.heads * wanted; i++) tiles.push_back({m + i % 2, n, i / 2, 0});
    }
  }
  i64 line = s.heads * s.size;
  return ints::Contraction<Scores<Use>>::prepare(c, {s, s.queries, {c, b}, use}, {{8, 2, s.rows() / 8}, {2, s.spans(), 32}, s.size, {s.heads, s.slots}},
                                                 (i8 *)q.p, {{line, q.n, 8 * line}, {}, {s.size, s.rows() * line}},
                                                 (i8 *)k.p, {{k.n, 32 * line, line}, {}, {s.size, s.positions * line}},
                                                 {{}, {c.constant(tiles), (u32)tiles.size(), (u32)s.slots}});
}

struct FindTops {
  static constexpr bool FOLDED = false;
  i32 *tops;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    i32 best = FLOOR;
    UNROLL for (int i = 0; i < 32; i++) best = run.sees(i) ? ::max(best, scores[i]) : best;
    UNROLL for (int across = 1; across < 4; across *= 2) best = ::max(best, __shfl_xor_sync(~0u, best, across));
    if (threadIdx.x % 4 == 0) atomicMax(tops + run.word, best - FLOOR);
  }
};

// Falling of gadgets.py.
struct Falling {
  static constexpr int CELLS = 1 << FALL_READ, ALL = (FALL_STEPS + 1) * CELLS;
  const i32 *tops;
  const i32 *cells, *steps;  // The upper half of a word is the factor, and the lower half the gates or markers. The top's are at -1.

  struct Entry {
    i32 offset, cell, step;

    DEVICE u32 weight() const { return (cell >> 16) * (step >> 16); }
  };

  Falling() = default;
  Falling(Card &c, const Json &b) : tops(c.at<i32>(b["tops"])) {
    const Json &curve = c.config()["fall"];
    std::vector<i32> list(1);
    for (u32 cell = 0; cell < ALL; cell++) {
      u32 planes = cell % CELLS * 2 + 1;
      auto form = [&](const Json &coefs) {
        i64 sum = 0, i = 0;
        for (i64 coef : coefs.nums()) sum += coef * (planes >> i++ & 1);
        return (u32)sum;
      };
      for (int i = 0; i < GATE_MARKS; i++) planes |= form(curve["gates"][i]) / 2 << (1 + FALL_READ + i);
      list.push_back((form(curve["fine"]) + curve["lifts"][int(1 + cell / CELLS)].num()) << 16 | planes >> (1 + FALL_READ));
    }
    list[0] = list[1] + (curve["lifts"].nums()[0] << 16);
    for (int i = -1; i <= FALL_STEPS; i++) list.push_back((i < FALL_STEPS ? (u32)curve["coarse"][std::max(i, 0)].num() << 16 : 0) | 2 << (i + 1) >> 2);
    cells = c.constant(list) + 1, steps = cells + ALL + 1;
  }

  DEVICE Entry operator()(i32 top, i32 score, bool seen) const {
    const i32 past = (seen ? top + (FLOOR - 1) : 1 - FLOOR) - score, step = ::min(past >> STEP, seen * FALL_STEPS);
    const i32 cell = ::min(past, (past >> (STEP - FALL_READ)) & (CELLS - 1));
    return {past < 0 ? 0 : past - (step << STEP), __ldg(cells + ::max(step, 0) * CELLS + cell), __ldg(steps + (seen ? step : FALL_STEPS))};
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
  static constexpr bool FOLDED = false;
  Falling falling;
  Digits<FALL_BITS> weights;
  Total *totals;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    const i32 top = __ldg(falling.tops + run.word);
    u32 words[32], bytes[4][8], sum = 0, ties = 0;
    UNROLL for (int i = 0; i < 32; i++) {
      sum += words[i] = falling(top, scores[i], run.sees(i)).weight() + 0x8080;
      ties += run.sees(i) && scores[i] == top + FLOOR;
    }
    sortBytes(words, 0x8080, bytes);
    UNROLL for (int d = 0; d < 3; d++) run.store(weights.p + d * weights.n, 32, bytes[d]);
    Total total = sum - 32 * 0x8080 + ((Total)ties << TIES_AT);
    UNROLL for (int across = 1; across < 4; across *= 2) total += __shfl_xor_sync(~0u, total, across);
    if (threadIdx.x % 4 == 0) atomicAdd(totals + run.word, total);
  }
};

struct LayScores {
  static constexpr bool FOLDED = true;
  Falling falling;
  Table<PLANES> table;
  Digits<FALL_BITS> weights;
  Digits<15> coarse;
  Digits<7> fine;

  DEVICE void operator()(const Run &run, const i32 (&scores)[32]) const {
    const i32 top = __ldg(falling.tops + run.word);
    u32 offsets[32], marks[32], weightAndFine[32], steps[32], bytes[4][8];
    UNROLL for (int i = 0; i < 32; i++) {
      const Falling::Entry e = falling(top, scores[i], run.sees(i));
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
__global__ void __launch_bounds__(256) turnValues(Sizes s, Digits<13> v, i8 *out) {
  const int parts = s.size / PART, slot = blockIdx.z, head = blockIdx.y / parts, key = 32 * blockIdx.x + threadIdx.x % 8 * 4, first = blockIdx.y % parts * PART + threadIdx.x / 8 * 4;
  UNROLL for (int d = 0; d < 2; d++) {
    u32 w[4];
    UNROLL for (int i = 0; i < 4; i++) w[i] = *(const u32 *)(v.p + d * v.n + ((i64)(slot * s.positions + key + i) * s.heads + head) * s.size + first);
    turnBytes(w);
    UNROLL for (int i = 0; i < 4; i++) {
      const int line = first / 64 * 128 + (first % 16 + i) * 8 + first / 16 % 4 * 2 + d;
      *(u32 *)(out + ((i64)(slot * s.heads + head) * 2 * s.size + line) * s.positions + key) = w[i];
    }
  }
}

// The weights times v, for one span of queries. A tile is 64 rows by 64 coordinates, with all their digits.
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
      u8 *to = out.p + (i64)s.word(get<3, 1>(tile), span * s.spanRows() + row, get<3, 0>(tile)) * s.size + 64 * get<1>(tile) + thread % 4 * 16;
      UNROLL for (int i = 0; i < 8; i++) turnBytes(w[i / 4][i % 4]);
      UNROLL for (int d = 0; d < Sums::COUNT; d++) {
        auto digit = [&](int i) { return w[d / 4][i][d % 4] ^ 0x80808080; };
        *(uint4 *)(to + d * out.n) = {digit(0), digit(1), digit(2), digit(3)};
      }
    }
  }

  Step prepare(Card &c, Digits<FALL_BITS> weights, const i8 *values) const {
    const i64 head = 2 * s.size * s.positions, first = s.firstKey(span);
    return ints::Contraction<Mix>::prepare(c, *this, {{s.spanRows(), 3}, 2 * s.size, {32, span + 1 - (int)first}, {s.heads, s.slots}},
                                           (i8 *)weights.p + 32 * s.band(0, span, first, 0),
                                           {{32, weights.n}, {{}, 32 * s.band(0, 0, 1, 0)}, {32 * s.band(0, 0, 0, 1), 32 * s.band(1, 0, 0, 0)}},
                                           values + 32 * first, {s.positions, {}, {head, s.heads * head}});
  }
};

template <int BITS> constexpr int FACTOR_BITS = AVERAGE + BITS - FALL_BITS + 2;
template <int BITS> using Words = Table<GAP + BITS + FACTOR_BITS<BITS> + 2 * (FALL_BITS + BITS + 1)>;

// A warp has one head of one span.
template <int BITS> __global__ void rowWords(int heads, const i32 *tops, const Total *totals, Words<BITS> table, u32 *factors) {
  const int at = blockIdx.x * blockDim.x + threadIdx.x, run = at / 32, word = (run / heads * 32 + at % 32) * heads + run % heads;
  const u64 total = totals[word], ties = total >> TIES_AT;
  u64 factor;
  table.store(at, field<GAP>(tops[word]) + field<BITS>(ties - 1) + nearest<FACTOR_BITS<BITS>, FALL_BITS + BITS>(1ull << (AVERAGE + BITS), total - (ties << TIES_AT), factor));
  factors[word] = factor;
}

template <int BITS> __global__ void average(Sums<BITS> sums, const i32 *factors, int size, Table<AVERAGE + BITS - FINER> table, Digits<15> out) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x), factor = factors[at / size];
  i64 sum[4];
  i32 o[4];
  Bits<AVERAGE + BITS - FINER> entries[4];
  sums.load(at, sum);
  UNROLL for (int i = 0; i < 4; i++) entries[i] = shifted<AVERAGE + BITS - FINER>(factor * sum[i], o[i]);
  if (table.p) table.store(at, entries);
  if (out.p) out.store(at, o);
}

}  // namespace

CALL(gained_tops) {
  const Json &b = j["bufs"];
  i32 *tops = c.at<i32>(b["tops"]);
  i64 words = c.buffer(b["tops"]).n;
  Step find = withScores(c, j, FindTops{tops});
  return [=, &c] {
    CUDA(cudaMemsetAsync(tops, 0, 4 * words, c.stream));
    find();
  };
}

CALL(gained_scores) {
  const Json &b = j["bufs"];
  REQUIRE(b.has("table"));
  const Sizes s(c, j);
  return withScores(c, j, LayScores{{c, b}, {c, b["table"], 32ll * s.word(s.slots, 0, 0) * s.folds}, optional<FALL_BITS>(c, b, "weights"),
                                    optional<15>(c, b, "coarse"), optional<7>(c, b, "fine")});
}

CALL(gained_attend) {
  return byLength(c, [&](auto bits) -> Step {
    const Json &b = j["bufs"];
    const Sizes s(c, j);
    const int words = s.word(s.slots, 0, 0);
    const i64 entries = 32 * s.band(s.slots, 0, 0, 0);
    Weigh weigh{{c, b}, {(u8 *)c.scratchApart(3 * entries), entries}, c.scratch<Total>(words)};
    Digits<13> v(c, b["v"]);
    Words<bits> table(c, b["words"], words);
    u32 *factors = c.at<u32>(b["factors"]);
    i8 *values = c.scratch<i8>(2 * v.n);
    std::vector<Step> steps{withScores(c, j, weigh)};
    for (int span = 0; span < s.spans(); span++) steps.push_back(Mix<Sums<bits>>{s, {c, b["sums"]}, span}.prepare(c, weigh.weights, values));
    return [=, &c] {
      CUDA(cudaMemsetAsync(weigh.totals, 0, sizeof(Total) * words, c.stream));
      turnValues<<<dim3(s.spans(), s.heads * s.size / PART, s.slots), 256, 0, c.stream>>>(s, v, values);
      for (const Step &step : steps) step();
      rowWords<bits><<<words / 128, 128, 0, c.stream>>>(s.queries * s.heads, weigh.falling.tops, weigh.totals, table, factors);
    };
  });
}

CALL(gained_average) {
  return byLength(c, [&](auto bits) -> Step {
    const Json &b = j["bufs"];
    Sums<bits> sums(c, b["sums"]);
    const Table<AVERAGE + bits - FINER> table(c, b["table"], sums.n);
    return [=, &c, factors = c.at<i32>(b["factors"]), size = int(sums.n / c.buffer(b["factors"]).n), out = optional<15>(c, b, "o")] {
      average<bits><<<sums.n / 1024, 256, 0, c.stream>>>(sums, factors, size, table, out);
    };
  });
}

}  // namespace gained
