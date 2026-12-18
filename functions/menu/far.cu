// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls ints_joined and ints_piece, for requests whose chunks lie in several slots (far.py).
// The products and the folded table are from ../ints/attend.cu, and the join is from ../planes/whole.cu.
#include "../ints/attend.cuh"
#include "../ints/wide.cuh"
#include "../planes/common.cuh"
#include "deal.h"

namespace ints::dealt {
namespace {

using spread::paddingAfter;

constexpr int CLOSE_AT = 36, TOPS_AT = 50;  // Above a sum of P: the keys within a step of the top, and those at it.
constexpr int M_BITS = 48, BITS = 40;
constexpr u64 BIAS_64 = (u64)BIAS << 32 | BIAS;

// A meeting is a chunk of queries with a segment of keys. Head h has the key head h % keyHeads.
struct Chunks {
  int positions, heads, keyHeads;
  int stored, depth;  // the heads in a row of k and v, which may repeat, and a head's coordinates in a product

  HD int bands() const { return positions / 128; }
  HD int spans() const { return positions / 32; }
  HD int word(int meeting, int head, int position) const { return (meeting * heads + head) * positions + position; }
};

// Both slots with their own keys, or one slot with two earlier segments. A strip has some bands of their queries.
struct Strip {
  Digits q, k, v;
  bool own;
  int meeting, side;      // the first one's number, and how many lie side by side in a row of the stores
  int segment[2], ahead;  // a segment's bands, by slot, and the distance from the first key to the first query
  int first, end, keyBands;

  HD int count() const { return 1 + own; }
  HD int which(int slot, int band) const { return slot * side + band / (slot ? segment[1] : segment[0]); }
};

// A thread's 32 scores are those of one position and head with one span of keys. Its warp has eight positions and four spans.
struct Run {
  int block, place, turn, head;  // A position's heads come in turns, as the slots of one of its places.
  int row, keys;                 // the warp's first row in the table, and its first span of keys there
  int word, distance;            // to the first key
};

struct ScoreRule {
  Chunks size;
  Cells cells;
  i64 bound;
  u32 boost;
  const i64 *far;  // what a score loses by the key's distance, or null
  Word *tops;  // by meeting, plus the bound
};

// q k on both digits of each. A tile is 64 positions by 128 keys. Every thread gives "use" its run and a way to look
// its scores up in a list of the curve's cells, or without a list the scores.
template <class Gap, class Use> struct Scores : ScoreRule {
  using Shape = tuple<tuple<int, int, int>, tuple<int, int, int>, int, tuple<tuple<int, int>, int>>;
  using Tile = tuple<tuple<_8, _2, _8>, tuple<_2, _4, _32>, _128>;
  using Cluster = tuple<_2, _1, _1>;
  using StrideA = tuple<tuple<i64, i64, i64>, _1, tuple<tuple<i64, i64>, i64>>;
  using StrideB = tuple<tuple<i64, i64, i64>, _1, tuple<tuple<i64, _0>, i64>>;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = ListedTiles;
  static constexpr bool LISTED = requires(Use use) { use.list; }, WEIGHS = requires(Use use) { use.totals; };
  using Shared = Use::Shared;

  struct Own {
    ListedTiles::Walk walk;
    Run run;
    Word top;
    bool begun = false;
  };

  Use use;
  Strip strip;
  ListedTiles::List tiles{};

  DEVICE void advance(Own &own, int thread) const {
    Run &run = own.run;
    if ((run.turn = own.walk.next(tiles))) {
      run.word += size.word(0, tiles.step, 0);
    } else {
      const int4 tile = own.walk.tile;
      const int slot = min(own.walk.slot, tiles.slots - 1), which = strip.which(slot, tile.y), position = 64 * tile.x + thread / 4;
      run.block = (slot * strip.keyBands + tile.y) * (strip.end - strip.first) + position / 128 - strip.first;
      run.place = tile.w, run.word = size.word(strip.meeting + which, tile.z, position);
      run.row = which / strip.side * size.positions + (position & ~7), run.keys = 4 * (strip.own ? tile.y : tile.y % strip.segment[0]);
      run.distance = strip.ahead + position - 32 * (4 * tile.y + thread % 4);
    }
    run.head = own.walk.tile.z;
    if constexpr (LISTED) {
      own.top = __ldg(tops + run.word);
    }
  }

  template <class S> DEVICE void operator()(const S &sums, auto, int thread, Shared &shared, Own &own) const {
    if (!own.begun) {
      own.begun = true, advance(own, thread);
      if constexpr (LISTED) {
        for (int i = thread; i <= cells.count + cells.past; i += 256) shared.list[MOST_CELLS - cells.count + i] = use.list[i];
        cutlass::arch::NamedBarrier::sync(256, cutlass::arch::ReservedNamedBarriers::EpilogueBarrier);
      }
    }
    const Run run = own.run;
    const Gap highest = own.top - bound;
    advance(own, thread);
    auto loss = [&](int i) { return Gap(sizeof(Gap) > 4 && far ? __ldg(far + (run.distance < size.positions ? max(run.distance - i, 0) : size.positions - 1)) : 0); };
    auto product = [&](int i) { return (sums(4 * i) + (Gap)(sums(4 * i + 1) + sums(4 * i + 2) + 256 * sums(4 * i + 3)) * 256) * boost - loss(i); };
    auto work = [&](auto hides) {
      if constexpr (LISTED) {
        const Gap window = cells.count << cells.shift, top = highest - window - 1;
        use(run, thread, shared, [&](int i) {  // The second result is the curve's argument less one window.
          const bool hidden = hides && i > run.distance;
          const Gap lowered = (hidden ? (Gap)bound : top) - product(i);
          int cell = (int)lowered >> cells.shift;
          if (hidden || lowered < ~window) cell &= cells.past - 1;
          if constexpr (WEIGHS) {  // No cell past the window has a weight.
            const Gap end = window + (1 << cells.shift), raised = min(top + end - product(i), end);
            cell = hidden ? 0 : ((u32)raised >> cells.shift) - cells.count - 1;
          }
          return std::pair{shared.list[MOST_CELLS + 1 + cell], lowered};
        });
      } else {
        using Score = std::make_signed_t<Gap>;
        Score best = -bound;
        UNROLL for (int i = 0; i < 32; i++) best = hides && i > run.distance ? best : max(best, Score(product(i)));
        UNROLL for (int i = 1; i < 4; i *= 2) best = max(best, __shfl_xor_sync(~0u, best, i));
        if (thread % 4 == 0) atomicMax(tops + run.word, Gap(best + bound));
      }
    };
    if (__any_sync(~0u, run.distance < 31)) work(std::true_type{});
    else work(std::false_type{});
  }

  // P is also written, as 0, for the strip's blocks of later keys.
  Step prepare(Card &c, int turns) {
    const Chunks &s = size;
    const Digits &q = strip.q, &k = strip.k;
    std::vector<int4> all;
    for (int band = strip.first; band < strip.end; band++)
      for (int keys = 0; keys < (strip.own && !WEIGHS ? band + 1 : strip.keyBands); keys++)
        for (int place = 0; place < s.heads / turns; place++)
          for (int half : {0, 1}) all.push_back({2 * band + half, keys, place * turns, place});
    tiles = {c.constant(all), (u32)all.size(), (u32)strip.count(), (u32)turns, 1};
    const i64 line = s.heads * s.depth, keys = s.stored * s.depth;
    return Contraction<Scores>::prepare(c, *this, {{8, 2, 16 * strip.end}, {2, 4 * strip.keyBands, 32}, s.depth, {{s.keyHeads, s.heads / s.keyHeads}, strip.count()}},
                                        q.p, {{line, q.n, 8 * line}, {}, {{s.depth, s.keyHeads * s.depth}, line * s.positions}},
                                        k.p, {{k.n, 32 * keys, keys}, {}, {{s.depth, {}}, keys * s.positions}}, {{}, tiles});
  }
};

struct FindTops {
  using Shared = char;
};

// Writes a piece of P, in unsigned digits. A position has the first halves of its four spans and then the second.
struct Weigh {
  struct Shared {
    u32 list[2 * MOST_CELLS + 1];
  };
  const u32 *list;  // P, and in the fourth byte 1 within a step of the top, and 64 more at it
  u8 *pieces;
  int heads;
  Word *totals;

  DEVICE void operator()(const Run &run, u32 thread, Shared &, auto look) const {
    uint4 *out = (uint4 *)(pieces + (2ll * DIGITS * (run.block * heads + run.head) + run.row / 64 % 2 * DIGITS) * PIECE) + thread / 4 * 8 + thread % 4;
    u32 sums[4] = {};
    UNROLL for (int half = 0; half < 2; half++) {
      u32 w[4][4];
      UNROLL for (int i = 0; i < 16; i++) w[i / 4][i % 4] = look(16 * half + i).first;
      UNROLL for (auto &four : w) turnBytes(four);
      UNROLL for (int d = 0; d < DIGITS; d++) out[512 * d + 4 * half] = {w[0][d], w[1][d], w[2][d], w[3][d]};
      UNROLL for (int i = 0; i < 16; i++) sums[i % 4] = __dp4a(w[i / 4][i % 4], 0x01010101u, sums[i % 4]);
    }
    Word total = sums[0] + 256 * (sums[1] + 256 * sums[2]) + ((Word)(sums[3] % 64) << CLOSE_AT) + ((Word)(sums[3] / 64) << TOPS_AT);
    UNROLL for (int i = 1; i < 4; i *= 2) total += __shfl_xor_sync(~0u, total, i);
    if (thread % 4 == 0) atomicAdd(totals + run.word, total);
  }
};

// Writes the table and the codes (spec/MACHINE.md). Up to seven planes wait for the next turn.
template <bool CELLS> struct LayScores {
  struct Shared {
    u64 list[2 * MOST_CELLS + 1];
    u32 runs[256][81];
  };
  const u64 *list;
  Table table;
  u32 *codes;
  int places, low, later, gates;  // a position's; and the planes of "above", of what the ceiling sets and of the first gate
                                  // In cells: the first pinned plane, the code's end in a list, and its first plane.
  int spans, folds;               // of a chunk, and a position's tiles
  bool own;                       // Then the triangle is folded, and a plane tells later keys.
  u64 lift;                       // what the table's bound has over the rule's

  DEVICE void operator()(const Run &run, u32 thread, Shared &shared, auto look) const {
    const u32 lane = thread % 32, start = run.turn * table.width, waiting = start % 8;
    u32(*runs)[81] = shared.runs + (thread - lane), *planes = runs[lane] + waiting, words[2][32], listed[32];
    // Four threads store 16 words of a run, for four positions.
    const int span = run.row / 32 % spans, keys = run.keys + lane / 4 % 4;
    Fold at(spans, span, keys);
    if (!own) at.row = span, at.fold = keys;
    const u32 row = (run.row + 32 * (at.row - span) + lane / 16 * 4) * folds + at.fold;
    auto store = [&](u32 *to, u32 pitch, u32 first, u32 end) {
      const u32 word = first + lane % 4 * 4, *from = runs[lane / 16 * 16 + lane / 4 % 4] + word;
      uint4 got[4];
      UNROLL for (int i = 0; i < 4; i++, from += 4 * 81) got[i] = {from[0], from[1], from[2], from[3]};
      to += (u64)row * pitch + word;
      if (word < end && at.row >= 0) {
        UNROLL for (int i = 0; i < 4; i++) __stcs((uint4 *)(to + i * folds * pitch), got[i]);
      }
    };

    u32 code[32];
    UNROLL for (int i = 0; i < 32; i++) {
      const auto [entry, lowered] = look(i);
      const u64 laid = lowered + (i > run.distance ? lift : 0);
      listed[i] = entry >> 32, code[i] = entry, words[0][i] = laid, words[1][i] = laid >> 32;
    }
    UNROLL for (int i = 0; i < 8; i++) {
      const u32 *four = code + 4 * i, even = __byte_perm(four[0], four[2], 0x4051), odd = __byte_perm(four[1], four[3], 0x4051);
      runs[lane][8 + i] = __byte_perm(even, odd, 0x7362);
      runs[lane][16 + i] = (__byte_perm(even, even >> 4, 0x5410) & 0x0f0f0f0f) | (__byte_perm(16 * odd, odd, 0x5410) & 0xf0f0f0f0);
    }
    __syncwarp();
    store(codes + 16 * run.head - 8, 16 * places * table.slots, 8, 24);
    __syncwarp();

    sortBytes(words[0]), sortBytes(words[1]), sortBytes(listed), toPlanes(listed);
    const u32 hidden = __funnelshift_lc(0, ~0u, max(run.distance + 1, 0));
    if constexpr (CELLS) {
      toPlanes(listed + 8), toPlanes(listed + 16);
      u32 near = 0;
      UNROLL for (int i = Lists::PINS; i < 24; i++) near |= i < later ? listed[i] : 0;
      UNROLL for (int i = 0; i < BITS; i++) {
        if (i % 8 == 0) toPlanes(words[i / 32] + i % 32);
        planes[i] = words[i / 32][i % 32] & ~(i < low ? 0 : near);
      }
      UNROLL for (int i = 0; i < 24; i++) {
        if (i < Lists::PINS) planes[low + i] |= listed[i];
        else planes[gates + i - Lists::PINS] = listed[i];
      }
      if (own) planes[gates - 1] = hidden;
    } else {
      UNROLL for (int i = 0; i < BITS; i++) {
        if (i % 8 == 0) toPlanes(words[i / 32] + i % 32);
        planes[i < low ? i : i + 2] = words[i / 32][i % 32] & (i < low ? ~0u : listed[0]);
      }
      UNROLL for (int i = 0; i < 6; i++) planes[later + i] = i ? 0 : hidden;
      UNROLL for (int i = 0; i < 32; i++) {
        if (i % 8 == 0 && i > 8 && gates + i - 2 >= table.width) break;
        if (i % 8 == 0 && i) toPlanes(listed + i);
        planes[i < 2 ? low + i : gates + i - 2] = listed[i];
      }
    }
    if (run.turn + 1 == table.slots) {
      UNROLL for (int i = 0; i < 7; i++) planes[table.width + i] = 0;
    }
    __syncwarp();

    const u32 first = start - waiting, count = (run.turn + 1 < table.slots ? (start + table.width) / 8 * 8 : table.rows) - first;
    UNROLL for (u32 k = 0; k < 80; k += 16) {
      if (k >= 48 && k >= count) break;
      store(table.p + (run.place * table.rows + first), places * table.rows, k, count);
    }
    UNROLL for (int i = 0; i < 7; i++) code[i] = runs[lane][count + i];
    __syncwarp();
    UNROLL for (int i = 0; i < 7; i++) runs[lane][i] = code[i];
  }
};

// Gives each of two neighbouring heads the coordinates of both, with the other's under a mask.
__global__ void joinHeads(const u32 *in, u32 *out, u32 mask) {
  const bool own = threadIdx.x / (HEAD / 4) % 3 == 0;
  out[(i64)blockIdx.x * HEAD + threadIdx.x] = in[(i64)blockIdx.x * HEAD / 2 + threadIdx.x % (HEAD / 2)] & (own ? ~0u : mask);
}

// v with the keys last: (slot, head, line, key). The lines are in the order that Mix wants, and the keys as in a piece.
__global__ void __launch_bounds__(256) turnValues(Digits v, int stored, i8 *out) {
  __shared__ u32 turned[2 * HEAD][33];
  const int slot = blockIdx.z, head = blockIdx.y, heads = gridDim.y, keys = 128 * gridDim.x, lane = threadIdx.x % 32, warp = threadIdx.x / 32, first = 128 * blockIdx.x;
  UNROLL for (int i = warp; i < 64; i += 8) {
    u32 w[4];
    const int key = first + i / 8 % 4 * 32 + i / 32 * 16 + i / 2 % 4 * 4;
    const i8 *in = v.p + i % 2 * v.n + (((i64)slot * keys + key) * stored + head) * HEAD + 4 * lane;
    UNROLL for (int k = 0; k < 4; k++) w[k] = *(const u32 *)(in + k * stored * HEAD);
    turnBytes(w);
    UNROLL for (int k = 0; k < 4; k++) turned[i % 2 * HEAD + 32 * k + lane][i / 2] = w[k];
  }
  __syncthreads();
  for (int line = warp; line < 2 * HEAD; line += 8) {
    const int coordinate = line / 128 * 64 + line / 2 % 4 * 16 + line / 8 % 16;
    i8 *to = out + (((i64)slot * heads + head) * 2 * HEAD + line) * keys + first;
    ((u32 *)to)[lane] = turned[line % 2 * HEAD + coordinate % 4 * 32 + coordinate / 4][lane];
  }
}

using Sum = ulonglong2;

// The sums over v, for two runs of so many rows from "first" on. A row has so many lines. A head's coordinate 16 g + i lies at 8 i + g.
struct Sums {
  Sum *p;
  int first, rows, lines;

  HD i64 size() const { return 2ll * rows * lines * HEAD; }
};

// Adds G P v for one segment of keys. A tile is 64 positions with all of P's digits, by 64 coordinates with both of v's.
// A warp has 16 positions, and a thread 16 coordinates of two of them.
struct Mix {
  using Shape = tuple<tuple<int, int>, int, tuple<int, int>, tuple<int, int>>;
  using Tile = tuple<tuple<Int<64 * DIGITS>, _1>, _128, tuple<_128, _1>>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64>, tuple<_1, i64>, tuple<i64, i64>>;
  using StrideB = tuple<i64, tuple<_1, i64>, tuple<i64, i64>>;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedPingpong;
  using Order = void;

  Chunks size;
  int first;  // the strip's first band
  Sums sums;
  int line[2];      // by slot: where its sums begin
  const u32 *G[2];  // and its meeting's weights, or null for 1

  template <class S, class T> DEVICE void operator()(const S &products, T tile, u32 thread) const {
    const u32 queries = size.heads / size.keyHeads, head = get<0, 1>(tile) % queries * size.keyHeads + get<3, 0>(tile), slot = get<3, 1>(tile);
    i64 whole[32];
    UNROLL for (int i = 0; i < 32; i++) {
      auto part = [&](int d, int ofV) { return products(64 * d + i % 16 * 4 + i / 16 * 2 + ofV); };
      whole[i] = part(0, 0) + 256ll * (part(0, 1) + part(1, 0)) + 65536ll * (part(1, 1) + part(2, 0)) + 16777216ll * part(2, 1);
    }
    UNROLL for (int e = 0; e < 2; e++) {
      const u32 position = 128 * (first + get<0, 1>(tile) / queries) + 64 * get<0, 0>(tile) + thread / 32 * 16 + 8 * e + thread % 32 / 4;
      const i64 times = G[0] ? __ldg((slot ? G[1] : G[0]) + size.word(0, head, position)) : 1;
      Sum *out = sums.p + (i64)((slot ? line[1] : line[0]) + (position - sums.first) * sums.lines + head) * HEAD + 4 * get<1>(tile) + thread % 4;
      UNROLL for (int i = 0; i < 16; i++) {
        const i64 sum = whole[16 * e + i];
        Sum all = out[8 * i];
        const u64 low = (u64)sum * times;
        all.x += low, all.y += __mul64hi(sum, times) + (all.x < low);
        out[8 * i] = all;
      }
    }
  }

  // For so many bands of the strip's keys from that one on.
  Step prepare(Card &c, const Strip &strip, int from, int depth, const u8 *pieces, const i8 *values) const {
    const Chunks &s = size;
    const i64 piece = 2 * DIGITS * PIECE, blocks = piece * s.heads * (strip.end - first), keys = strip.v.n / strip.count() / s.stored / HEAD, head = 2 * HEAD * keys;
    return Contraction<Mix, u8>::prepare(c, *this, {{128 * DIGITS, (strip.end - first) * s.heads / s.keyHeads}, 2 * HEAD, {128, depth}, {s.keyHeads, strip.count()}},
                                         pieces + from * blocks, {{128, piece * s.keyHeads}, {{}, blocks}, {piece, strip.keyBands * blocks}},
                                         values + 128 * from, {keys, {{}, 128}, {head, s.keyHeads * head}});
  }
};

DEVICE void layWide(u32 *out, Field field, u128 value) {
  lay(out, {field.first, min(field.planes, 64)}, value), lay(out, {field.first + 64, field.planes - 64}, value >> 64);
}

// Where a piece has its words.
struct Home {
  Table words;
  Digits top;
};

// What joins a row's meetings. Each slot has so many of its own, and then each piece has two.
struct Joining {
  Chunks size;
  menu::Deal deal;
  int own, pieces;  // none of the latter, if the layer isn't far
  i64 bound;
  u64 lift;
  Word *tops, *totals, *rowTops, *multipliers;  // The first two are by meeting, and the others by slot.
  u32 *G;
  int step, fall, live, finer;  // A step is that power of two, and halves a weight so often.
  const Home *homes;
  Field hot, over, atTop, more;
  Table heads;
  Field top, ties, m, rest, room;
  Digits rowTop;
  const u128 *scale;
  bool down;

  HD int meetings() const { return 2 * (own + pieces); }
  DEVICE bool meets(int slot, int meeting) const { return slot == (meeting < 2 * own ? meeting / own : deal.asks(meeting / 2 - own)); }
  DEVICE int segmentOf(int slot, int position) const { return deal.late(slot) * (position / (size.positions / own)); }
  DEVICE bool sees(int slot, int position, int meeting) const { return meeting >= 2 * own || meeting % own <= segmentOf(slot, position); }
};

// Each meeting's top becomes the row's, less whole steps.
__global__ void lowerTops(Joining j) {
  const int head = blockIdx.x, position = 128 * blockIdx.y + threadIdx.x, slot = blockIdx.z;
  Word top = 0;
  for (int i = 0; i < j.meetings(); i++) {
    if (j.meets(slot, i)) top = max(top, j.tops[j.size.word(i, head, position)]);
  }
  for (int i = 0; i < j.meetings(); i++) {
    if (!j.meets(slot, i)) continue;
    const int word = j.size.word(i, head, position);
    const Word steps = j.sees(slot, position, i) ? (max(top - j.tops[word], 1ull) - 1) >> j.step : 0;
    j.tops[word] = top - (steps << j.step), j.G[word] = (1ull << j.live) >> min(j.fall * steps, 63ull);
  }
  j.rowTops[j.size.word(slot, head, position)] = top;
}

// A warp has one head of one span.
__global__ void layRowWords(Joining j) {
  const Chunks &s = j.size;
  const int head = blockIdx.x, span = blockIdx.y, slot = blockIdx.z, position = 32 * span + threadIdx.x;
  const int coarser = (j.pieces && j.deal.late(slot)) || j.segmentOf(slot, position) ? 0 : j.finer;
  const Word top = j.rowTops[s.word(slot, head, position)];
  u128 total = 0;
  u32 atTop = 0;
  for (int i = 0; i < j.meetings(); i++) {
    if (!j.meets(slot, i)) continue;
    const bool near = i < 2 * j.own, seen = j.sees(slot, position, i);
    const int side = near ? j.own : 1, part = near ? slot : i % 2, line = i % side * s.heads + head;
    const int word = s.word(i, head, position), run = (part * s.spans() + span) * side * s.heads + line;
    const Word found = j.totals[word], steps = (top - j.tops[word]) >> j.step, counted = min(steps, (Word)j.hot.planes);
    total += (u128)(found % (1ull << CLOSE_AT)) * j.G[word], atTop += found >> TOPS_AT;
    const Home &home = j.homes[near ? 0 : i / 2 - j.own + 1];
    home.top.set(((i64)part * s.positions + position) * side * s.heads + line, j.tops[word] - j.bound);
    u32 *out = home.words.p + home.words.offset<i64>(run);
    lay(out, {j.hot.first, j.hot.planes + 1}, (u64)seen << counted), lay(out, j.over, steps - counted), lay(out, j.atTop, found >> TOPS_AT);
    lay(out, {j.more.first, j.more.planes + paddingAfter(home.words, run)}, (found >> CLOSE_AT) % (1 << (TOPS_AT - CLOSE_AT)) - seen);
  }
  total *= 2u << coarser;
  u128 rest = 2 * j.scale[head] + (j.down ? 0 : total / 2), part = total << M_BITS;
  u64 m = 0;
  for (int i = 0; i < M_BITS; i++) {  // in steps that don't follow the values
    const bool fits = rest >= (part /= 2);
    m = 2 * m + fits, rest -= part & -(u128)fits;
  }
  j.multipliers[s.word(slot, head, position)] = m << coarser;
  j.rowTop.set(((i64)slot * s.positions + position) * s.heads + head, top - j.bound);
  const int run = (slot * s.spans() + span) * s.heads + head;
  u32 *out = j.heads.p + j.heads.offset<i64>(run);
  lay(out, j.top, top + j.lift), lay(out, j.ties, atTop - 1), lay(out, j.m, m), layWide(out, j.rest, rest);
  layWide(out, {j.room.first, j.room.planes + paddingAfter(j.heads, run)}, total - 1 - rest);
}

struct Averaging {
  Chunks size;
  Sums sums;
  Digits mix, o;
  Table rest, code;
  const Word *multipliers;  // or null, for the sums alone
  int shift;
  u128 offset;
};

// From the sums to o. A thread has 16 coordinates, and two neighbours a run.
__global__ void __launch_bounds__(128) average(Averaging a) {
  const u32 own = blockIdx.x * 16 + threadIdx.x / 8, line = (blockIdx.y * a.size.positions + a.sums.first) * a.sums.lines + own;
  const i64 at = (i64)line * HEAD + threadIdx.x % 8 * 16, run = at / 32;
  const Sum *in = a.sums.p + ((i64)blockIdx.y * a.sums.rows * a.sums.lines + own) * HEAD + threadIdx.x % 8;
  u128 sums[16];
  u32 w[3][16], codes[16];
  UNROLL for (int i = 0; i < 16; i++) {
    const Sum x = __ldcs(in + 8 * i);
    const u128 biased = (sums[i] = (u128)x.y << 64 | x.x) + ((u128)BIAS_64 << 64 | BIAS_64);
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = biased >> 32 * k;
  }
  UNROLL for (int k = 0; k < 3; k++) storeBytes(a.mix.p + at + 4 * k * a.mix.n, a.mix.n, a.mix.count - 4 * k, w[k]);
  if (!a.multipliers) return;
  const Word m = __ldg(a.multipliers + a.size.word(blockIdx.y, own % a.size.heads, own / a.size.heads));
  UNROLL for (int i = 0; i < 16; i++) {
    const u128 y = sums[i] * m + a.offset;
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = y >> 32 * k;
    codes[i] = __funnelshift_r(a.shift < 64 ? w[1][i] : w[2][i], a.shift < 64 ? w[2][i] : 0, a.shift);
  }
  storeBytes(a.o.p + at, a.o.n, a.o.count, codes);
  auto start = [&](const Table &t) {
    u32 *out = t.p + t.offset(run);
    for (int i = threadIdx.x % 2, n = paddingAfter(t, run); i < n; i += 2) out[t.width + i] = 0;
    return out;
  };
  u32 *rest = start(a.rest), *code = start(a.code);
  UNROLL for (int k = 0; k < 3; k++) layRun(rest + 32 * k, a.rest.width - 32 * k, w[k]);
  layRun(code, a.code.width, codes);
}

// Between words by meeting and stores by token.
DEVICE i64 byToken(const Chunks &s) {
  const int side = gridDim.z / 2;
  return (((i64)(blockIdx.z / side) * s.positions + 128 * blockIdx.y + threadIdx.x) * side + blockIdx.z % side) * s.heads + blockIdx.x;
}
DEVICE int byMeeting(const Chunks &s) { return s.word(blockIdx.z, blockIdx.x, 128 * blockIdx.y + threadIdx.x); }

__global__ void raiseTops(ScoreRule rule, Digits tops) { rule.tops[byMeeting(rule.size)] = tops[byToken(rule.size)] + rule.bound; }

__global__ void storeTotals(Chunks s, const Word *totals, Digits out) { out.set(byToken(s), totals[byMeeting(s)] % (1ull << CLOSE_AT)); }

int ownSegments(const Card &c) { return c.config()["join"]["own"].num(1); }

// What both calls share.
struct Attention {
  Card &c;
  const Json &j;
  const int meetings, heads;
  const Json &args = j["args"];
  const menu::Deal deal{c};
  const bool joined = args["joined"].flag(), blind = args.has("joined") && !skipsPadding(c);  // Then every model takes the long paths.
  const int stored = c.config()["key_heads"].num();
  const Chunks size{(int)c.config()["positions"].num(), heads, keyHeadsOf(c, j, stored), stored, HEAD << (joined || blind)};
  const int own = ownSegments(c), segment = size.bands() / (2 * deal.parts), down = c.toy() ? 1 : 8;  // in bands
  const int cell = args["exp"]["cell"].num(), step = cell ? cell + 1 : args["exp"]["fields"]["low"].num() - 3;
  const std::vector<i64> coarse = j["coded"]["coarse"]["steps"].nums();
  const Lists lists = cell ? Lists(args["exp"], coarse, cell) : Lists(Curve(args["exp"]), coarse);
  const i64 *far = blind || args["far"].size() ? losses() : nullptr;
  // A model's own bound may allow short sums. The lift leaves the planes that the lists read as they are.
  const i64 bound = args["bound"].num(), period = (i64)lists.cells.past << lists.cells.shift, spare = (bound - args["own"].num(bound)) / period * period;
  const i64 lift = far || bound - spare >= 1ll << 31 ? 0 : spare;
  const ScoreRule rule{size, lists.cells, bound - lift, (u32)args["boost"].num(1), far, c.scratch<Word>(size.word(meetings, 0, 0))};
  std::vector<Step> steps;
  Weigh weigh{};
  i8 *values = nullptr;

  const Digits q = forProducts("q");

  const i64 *losses() const {
    std::vector<i64> all = args["far"].nums();
    all.resize(size.positions);
    REQUIRE(!all[0]);
    return c.constant(all);
  }

  Digits forProducts(const std::string &role) {
    Digits x(c, j, role), single = x;
    REQUIRE(x.count == 2);
    if (size.depth == HEAD) return x;
    x.n *= 2, x.p = c.scratch<i8>(2 * x.n);
    steps.push_back([=, &c = c, mask = -joined] { joinHeads<<<single.n / HEAD, HEAD, 0, c.stream>>>((u32 *)single.p, (u32 *)x.p, mask); });
    return x;
  }

  // The slots with their own keys, or a piece.
  Strip strip(int piece, int meeting, const std::string &number) {
    Strip made{q, forProducts("k" + number), {c, j, "v" + number}, true, meeting, own, {}, 0, 0, size.bands(), size.bands()};
    for (int slot : {0, 1}) made.segment[slot] = size.bands() / (deal.late(slot) ? own : 1);
    if (piece >= 0) {
      made.own = false, made.side = 1, made.segment[0] = segment, made.keyBands = 2 * segment, made.q.p += (i64)deal.asks(piece) * q.n / 2;
      made.ahead = size.positions * (deal.chunk(deal.asks(piece)) - deal.keys(piece)) - 256 * segment * deal.part(piece);
    }
    const i64 keys = 128ll * made.count() * made.keyBands * stored;
    REQUIRE(c.config()["slots"].num() == 2 && size.positions % (256 * deal.parts) == 0 && size.bands() % own == 0 && size.positions <= 8192 && bound < 1ll << 39);
    REQUIRE((i64)meetings * heads * size.positions < 1ll << 31);
    REQUIRE(q.n == 2ll * size.positions * heads * size.depth && made.k.n == keys * size.depth && made.v.n == keys * HEAD && made.v.count == 2);
    return made;
  }

  template <class Use> void multiply(Use use, const Strip &strip, int turns) {
    if (rule.bound >= 1ll << 31 || far) steps.push_back(Scores<u64, Use>{rule, use, strip}.prepare(c, turns));
    else steps.push_back(Scores<u32, Use>{rule, use, strip}.prepare(c, turns));
  }

  template <class T> void clear(T *p, i64 n) {
    steps.push_back([=, &c = c] { CUDA(cudaMemsetAsync(p, 0, n * sizeof(T), c.stream)); });
  }

  Sums roomFor(int rows, int side) {
    Sums sums{nullptr, 0, rows, side * heads};
    sums.p = (Sum *)c.scratchApart(sizeof(Sum) * sums.size());
    return sums;
  }

  void beginMixing() {
    std::vector<u32> list;
    for (size_t i = 0; i < lists.weights.size(); i++) list.push_back(lists.weights[i] % (1 << Lists::TOP_AT) + (((i << lists.cells.shift <= 1u << step) + 64 * !i) << 24));
    weigh = {c.constant(list), (u8 *)c.scratchApart(2ll * DIGITS * PIECE * heads * 2 * down * size.bands()), heads, c.scratch<Word>(size.word(meetings, 0, 0))};
    values = c.scratch<i8>(4ll * size.positions * size.keyHeads * HEAD);
    clear(weigh.totals, size.word(meetings, 0, 0));
  }

  // The totals of P, and the sums of P v. With G these are added to those of the rows, which for a piece are that slot's.
  // Otherwise each meeting has its own, which are stored.
  void mix(Strip strip, Sums sums, const u32 *G, int asks, const Digits &out) {
    const int cut = strip.own ? size.bands() / own : segment;
    steps.push_back([=, &c = c, to = values, stored = stored, blocks = dim3(strip.keyBands, size.keyHeads, strip.count())] { turnValues<<<blocks, 256, 0, c.stream>>>(strip.v, stored, to); });
    for (; strip.first < size.bands(); strip.first = strip.end) {
      strip.end = std::min(strip.first + down * (2 - strip.own), size.bands());
      if (strip.own) strip.keyBands = strip.end;
      if (!G) sums.first = 128 * strip.first, sums.rows = 128 * (strip.end - strip.first), clear(sums.p, sums.size());
      multiply(weigh, strip, size.keyHeads);
      for (int from = 0; from < strip.keyBands; from += cut) {
        Mix some{size, strip.first, sums};
        for (int slot = 0; slot < strip.count(); slot++) {
          const int which = strip.which(slot, from);
          some.line[slot] = G ? (strip.own ? slot : asks) * sums.rows * sums.lines : which / strip.side * sums.rows * sums.lines + which % strip.side * heads;
          some.G[slot] = G ? G + size.word(strip.meeting + which, 0, 0) : nullptr;
        }
        steps.push_back(some.prepare(c, strip, from, std::min(cut, strip.keyBands - from), weigh.pieces, values));
      }
      if (!G) finish({size, sums, out});
    }
  }

  void finish(const Averaging &a) {
    REQUIRE(a.mix.count <= 12 && (!a.mix.count || a.mix.n == 2ll * size.positions * a.sums.lines * HEAD));
    steps.push_back([=, &c = c] { average<<<dim3(a.sums.rows / 16 * a.sums.lines, 2), 128, 0, c.stream>>>(a); });
  }

  Step all() {
    return [steps = steps] { for (const Step &step : steps) step(); };
  }
};

// The pass.
CALL(ints_joined) {
  const Json &args = j["args"], &join = c.config()["join"];
  const int pieces = Digits(c, j, "k0").n ? menu::Deal(c).pieces() : 0, own = ownSegments(c), shift = args["shift"].num();
  Attention a{c, j, 2 * (own + pieces), (int)args["scale"].size()};
  const Chunks &s = a.size;
  std::vector<Strip> strips{a.strip(-1, 0, "")};
  std::vector<Home> homes{{{c, j, "near_tops"}, {c, j, "near_top"}}};
  for (int i = 0; i < pieces; i++) {
    const std::string number = std::to_string(i);
    strips.push_back(a.strip(i, 2 * (own + i), number)), homes.push_back({{c, j, "tops" + number}, {c, j, "top" + number}});
  }
  std::vector<u128> scale;
  for (const Json &x : args["scale"]) {
    scale.push_back(0);
    for (char digit : x.text) scale.back() = 10 * scale.back() + (digit - '0');
  }
  auto word = [&](const char *name) { return fieldOf(j, "near_tops", name); };
  auto field = [&](const char *name) { return fieldOf(j, "heads", name); };
  a.beginMixing();
  const Joining joining{s, a.deal, own, pieces, a.rule.bound, (u64)a.lift, a.rule.tops, a.weigh.totals, c.scratch<Word>(s.word(2, 0, 0)), c.scratch<Word>(s.word(2, 0, 0)),
                        c.scratch<u32>(s.word(a.meetings, 0, 0)), a.step, a.cell ? 1 : 2, (int)join["live"].num(), (int)join["finer"].num(), c.constant(homes),
                        word("hot"), word("over"), word("tops"), word("more"), {c, j, "heads"}, field("top"), field("ties"), field("m"), field("rest"), field("room"),
                        {c, j, "row_top"}, c.constant(scale), args["down"].flag()};
  REQUIRE(joining.live < 31 && joining.m.planes <= M_BITS && joining.finer <= 16 && joining.room.planes + M_BITS <= 128 && shift >= 32 && shift <= 80 && !args.has("signed"));
  REQUIRE(joining.room.first + joining.room.planes == joining.heads.width && joining.hot.planes == joining.live / joining.fall + 1 && joining.more.first + joining.more.planes == homes[0].words.width);

  const Sums sums = a.roomFor(s.positions, 1);
  a.clear(joining.tops, s.word(a.meetings, 0, 0)), a.clear(sums.p, sums.size());
  for (const Strip &strip : strips) a.multiply(FindTops{}, strip, s.keyHeads);
  a.steps.push_back([=, &c] { lowerTops<<<dim3(s.heads, s.bands(), 2), 128, 0, c.stream>>>(joining); });
  for (int i = -1; i < pieces; i++) a.mix(strips[i + 1], sums, joining.G, i < 0 ? 0 : a.deal.asks(i), {});
  a.steps.push_back([=, &c] { layRowWords<<<dim3(s.heads, s.spans(), 2), 32, 0, c.stream>>>(joining); });
  a.finish({s, sums, {c, j, "mix"}, {c, j, "o"}, {c, j, "table"}, {c, j, "code"}, joining.multipliers, shift, (u128)65537 << (shift - 1)});
  return a.all();
}

// Lays a piece's scores, or with -1 those of the own chunks.
CALL(ints_piece) {
  const Digits top(c, j, "top"), total(c, j, "total"), mix(c, j, "mix");
  const int piece = j["args"]["piece"].num(), side = piece < 0 ? ownSegments(c) : 1;
  Attention a{c, j, 2 * side, int(top.n / tokensOf(c) / side)};
  const Chunks &s = a.size;
  const Strip strip = a.strip(piece, 0, "");
  const dim3 rows(s.heads, s.bands(), a.meetings);
  a.steps.push_back([=, &c, rule = a.rule] { raiseTops<<<rows, 128, 0, c.stream>>>(rule, top); });
  if (mix.count || total.count) {
    a.beginMixing(), a.mix(strip, a.roomFor(128 * a.down * (2 - strip.own), side), nullptr, 0, mix);
    a.steps.push_back([=, &c, totals = a.weigh.totals] { storeTotals<<<rows, 128, 0, c.stream>>>(s, totals, total); });
  }
  if (const Table table(c, j, "scores"); table.width) {
    const int folds = strip.own ? s.spans() / 2 + 1 : 4 * a.segment, places = s.heads / table.slots;
    const i64 runs = 2ll * s.positions * folds * s.heads;
    REQUIRE(table.width <= 64 && table.rows < table.slots * table.width + 8 && table.skip == 1);
    REQUIRE(c.buffer(j["bufs"]["scores"]).bytes >= runs / table.slots * table.rows * 4 && c.buffer(j["bufs"]["codes"]).bytes >= 64 * runs);
    const u64 *list = c.constant(a.lists.planes);
    u32 *codes = c.at<u32>(j["bufs"]["codes"]);
    if (a.cell) {
      const int gap = fieldOf(j, "scores", "gap").planes, code = fieldOf(j, "scores", "code").planes;
      REQUIRE(table.width - gap + Lists::PINS <= 24 && gap <= BITS + strip.own);
      a.multiply(LayScores<true>{list, table, codes, places, a.cell, Lists::PINS + code, gap, s.spans(), folds, strip.own, (u64)a.lift}, strip, table.slots);
    } else {
      const int low = fieldOf(j, "scores", "low").planes, gates = table.width - fieldOf(j, "scores", "gates").planes;
      const int later = strip.own ? ceilLog2(a.args["ceiling"].num() - a.bound - (1 << low) - 1) + 2 : BITS + 2;
      REQUIRE(gates <= later + 6);
      a.multiply(LayScores<false>{list, table, codes, places, low, later, gates, s.spans(), folds, strip.own, (u64)a.lift}, strip, table.slots);
    }
  }
  return a.all();
}

}  // namespace
}  // namespace ints::dealt
