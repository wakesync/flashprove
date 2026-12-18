// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls ints_attend and ints_scores for long requests whose keys are all weighed as in short ones (whole.py).
// It follows ../ints/attend.cu, and joins segments.
#include "../ints/attend.cuh"
#include "common.cuh"

namespace ints::spread {
namespace {

constexpr int CLOSE_AT = 36, TOPS_AT = 50;  // Above a sum of P: the keys within an octave of the top, and those at it.
constexpr int M_BITS = 48, MOST_WEIGHTS = 32;
constexpr u64 BIAS_64 = (u64)BIAS << 32 | BIAS;

// A meeting is a segment of queries with a segment of keys, its own or an earlier one. Head h has the key head h % keyHeads.
struct Segments {
  int slots, segments, positions, heads, keyHeads;  // the segments of a slot, and the positions of a segment

  HD int bands() const { return positions / 128; }
  HD int spans() const { return positions / 32; }
  HD int word(int meeting, int head, int position) const { return (meeting * heads + head) * positions + position; }
};

// Bands of queries with bands of keys, each counted from a segment's start. Both may reach into further segments.
struct Strip {
  int count, step, apart;  // It comes so often, so many segments further each time, and with numbers that are so much higher.
  int queries, keys, number, place;  // the first meeting, and how many segments its queries see before their own
  int first, end, keyBands;

  HD bool own() const { return queries == keys; }
  HD int meeting(int which, int down, int across) const { return number + which * apart + down * (2 * place + down + 1) / 2 + across; }
};

// A thread's 32 scores are those of one position and head with one span of keys. Its warp has eight positions and four spans.
struct Run {
  int block, place, turn, head;  // A position's heads come in turns, as the slots of one of its places.
  u32 row;                       // the warp's first among all tiles' rows
  int spans, word, last;         // how many of its spans exist, and the last key that it sees
};

struct ScoreRule {
  Segments size;
  Cells cells;
  i64 bound;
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
      const u32 which = min(own.walk.slot, strip.count - 1), position = 64 * tile.x + thread / 4u, span = position / 32, n = size.spans();
      const u32 down = span / n, across = 4 * tile.y / n, meeting = strip.meeting(which, down, across);
      const int distance = (strip.queries - strip.keys) * size.positions + position - 128 * tile.y;
      run.block = (which * strip.keyBands + tile.y) * (strip.end - strip.first) + position / 128 - strip.first;
      run.place = tile.w, run.word = size.word(meeting, tile.z, position - 32 * n * down);
      run.row = 32 * (strip.own() ? meeting * (n * (n + 1) / 2) + span * (span + 1) / 2 + 4 * tile.y : ((meeting - across) * n + 4 * tile.y) * n + span) + (position & 24);
      run.spans = (distance >> 5) + 1, run.last = max(distance - thread % 4 * 32, -1);
    }
    run.head = own.walk.tile.z;
    if (LISTED) own.top = __ldg(tops + run.word);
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
    advance(own, thread);  // now, since the next product waits for any load that is under way
    auto product = [&](int i) { return sums(4 * i) + (Gap)(sums(4 * i + 1) + sums(4 * i + 2) + 256 * sums(4 * i + 3)) * 256; };
    auto work = [&](auto hides) {
      if constexpr (LISTED) {
        const Gap window = cells.count << cells.shift, top = highest - window - 1;
        use(run, thread, shared, [&](int i) {  // The second result is the curve's argument less one window.
          const bool hidden = hides && i > run.last;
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
        UNROLL for (int i = 0; i < 32; i++) best = hides && i > run.last ? best : max(best, Score(product(i)));
        UNROLL for (int i = 1; i < 4; i *= 2) best = max(best, __shfl_xor_sync(~0u, best, i));
        if (thread % 4 == 0) atomicMax(tops + run.word, Gap(best + bound));
      }
    };
    if (__any_sync(~0u, run.last < 31)) work(std::true_type{});
    else work(std::false_type{});
  }

  // The heads of a place lie "skip" apart. P is also written, as 0, for the strip's blocks of later keys.
  Step prepare(Card &c, const Digits &q, const Digits &k, int turns, int skip) {
    const Segments &s = size;
    std::vector<int4> all;
    for (int band = strip.first; band < strip.end; band++)
      for (int keys = 0; keys < (strip.own() && !WEIGHS ? band + 1 : strip.keyBands); keys++)
        for (int place = 0; place < s.heads / turns; place++)
          for (int half : {0, 1}) all.push_back({2 * band + half, keys, place / skip * turns * skip + place % skip, place});
    tiles = {c.constant(all), (u32)all.size(), (u32)strip.count, (u32)turns, (u32)skip};
    const i64 line = s.heads * HEAD, keys = s.keyHeads * HEAD;
    return Contraction<Scores>::prepare(c, *this, {{8, 2, 16 * strip.end}, {2, 4 * strip.keyBands, 32}, HEAD, {{s.keyHeads, s.heads / s.keyHeads}, strip.count}},
                                        q.p + line * s.positions * strip.queries, {{line, q.n, 8 * line}, {}, {{HEAD, keys}, line * s.positions * strip.step}},
                                        k.p + keys * s.positions * strip.keys, {{k.n, 32 * keys, keys}, {}, {{HEAD, {}}, keys * s.positions * strip.step}}, {{}, tiles});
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
  const u32 *list;  // P, and in the fourth byte 1 within an octave of the top, and 64 more at it
  u8 *pieces;
  int heads;
  Word *totals;

  DEVICE void operator()(const Run &run, u32 thread, Shared &, auto look) const {
    uint4 *out = (uint4 *)(pieces + (2ll * DIGITS * (run.block * heads + run.head) + run.word / 64u % 2 * DIGITS) * PIECE) + thread / 4 * 8 + thread % 4;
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

// Writes the table, the codes (spec/MACHINE.md) or both. Stores fill whole sectors, so up to seven planes wait for the next turn.
struct LayScores {
  struct Shared {
    u64 list[2 * MOST_CELLS + 1];
    u32 runs[256][81];
  };
  const u64 *list;
  Table table;
  u32 *codes;
  int places, pinned, codeEnd, gap;  // a position's; the first pinned plane, the code's end in the list, and the gap's planes
  u32 apart;                         // tiles from one span of keys to the next
  bool later;                        // whether the gap's last plane tells later keys

  DEVICE void operator()(const Run &run, u32 thread, Shared &shared, auto look) const {
    constexpr int BITS = sizeof(look(0).second) > 4 ? 40 : 32;
    const u32 lane = thread % 32, start = run.turn * table.width, waiting = start % 8;
    u32(*runs)[81] = shared.runs + (thread - lane), *planes = runs[lane] + waiting, words[2][32], listed[32];
    // Four threads store 16 words of a run, for four positions.
    const u32 row = run.row + lane / 4 % 4 * 32 * apart + lane / 16 * 4;
    const bool wanted = int(lane / 4 % 4) < run.spans;
    auto store = [&](u32 *to, u32 pitch, u32 first, u32 end) {
      const u32 word = first + lane % 4 * 4, span = lane / 4 % 4, position = lane / 16 * 4, *from = runs[4 * position + span] + word;
      uint4 got[4];
      UNROLL for (int i = 0; i < 4; i++, from += 4 * 81) got[i] = {from[0], from[1], from[2], from[3]};
      to += (u64)row * pitch + word;
      if (word < end && wanted) {
        UNROLL for (int i = 0; i < 4; i++) __stcs((uint4 *)(to + i * pitch), got[i]);
      }
    };

    u32 code[32];
    UNROLL for (int i = 0; i < 32; i++) {
      const auto [entry, lowered] = look(i);
      const u64 laid = lowered;
      listed[i] = entry >> 32, code[i] = entry, words[0][i] = laid, words[1][i] = laid >> 32;
    }
    UNROLL for (int i = 0; i < 8; i++) {
      const u32 *four = code + 4 * i, even = __byte_perm(four[0], four[2], 0x4051), odd = __byte_perm(four[1], four[3], 0x4051);
      runs[lane][8 + i] = __byte_perm(even, odd, 0x7362);
      runs[lane][16 + i] = (__byte_perm(even, even >> 4, 0x5410) & 0x0f0f0f0f) | (__byte_perm(16 * odd, odd, 0x5410) & 0xf0f0f0f0);
    }
    __syncwarp();
    if (codes) store(codes + 16 * run.head - 8, 16 * places * table.slots, 8, 24);
    __syncwarp();
    if (!table.p) return;

    sortBytes(words[0]), sortBytes(words[1]), sortBytes(listed), toPlanes(listed), toPlanes(listed + 8), toPlanes(listed + 16);
    u32 near = 0;
    UNROLL for (int i = Lists::PINS; i < 24; i++) near |= i < codeEnd ? listed[i] : 0;
    UNROLL for (int i = 0; i < BITS; i++) {
      if (i % 8 == 0) toPlanes(words[i / 32] + i % 32);
      planes[i] = words[i / 32][i % 32] & ~(i < pinned ? 0 : near);
    }
    UNROLL for (int i = 0; i < 24; i++) {
      if (i < Lists::PINS) planes[pinned + i] |= listed[i];
      else planes[gap + i - Lists::PINS] = listed[i];
    }
    if (later) planes[gap - 1] = __funnelshift_lc(0, ~0u, run.last + 1);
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

// v with the keys last: (segment, head, line, band, key). The lines are in the order that Mix wants, and the keys as in a piece.
__global__ void __launch_bounds__(256) turnValues(Segments size, Digits v, i8 *out) {
  __shared__ u32 turned[2 * HEAD][33];
  int segment = blockIdx.z, head = blockIdx.y, lane = threadIdx.x % 32, warp = threadIdx.x / 32, first = 128 * blockIdx.x;
  UNROLL for (int i = warp; i < 64; i += 8) {
    u32 w[4];
    int key = first + i / 8 % 4 * 32 + i / 32 * 16 + i / 2 % 4 * 4;
    const i8 *in = v.p + i % 2 * v.n + (((i64)segment * size.positions + key) * size.keyHeads + head) * HEAD + 4 * lane;
    UNROLL for (int k = 0; k < 4; k++) w[k] = *(const u32 *)(in + k * size.keyHeads * HEAD);
    turnBytes(w);
    UNROLL for (int k = 0; k < 4; k++) turned[i % 2 * HEAD + 32 * k + lane][i / 2] = w[k];
  }
  __syncthreads();
  for (int line = warp; line < 2 * HEAD; line += 8) {
    int coordinate = line / 128 * 64 + line / 2 % 4 * 16 + line / 8 % 16;
    i8 *to = out + (((i64)segment * size.keyHeads + head) * 2 * HEAD + line) * size.positions + first;
    ((u32 *)to)[lane] = turned[line % 2 * HEAD + coordinate % 4 * 32 + coordinate / 4][lane];
  }
}

// The sums over v of a strip's bands from "first" on. A head's coordinate 16 g + i lies at 8 i + g.
struct Mixed {
  ulonglong2 *p;
  int first, bands;

  DEVICE ulonglong2 *at(const Segments &s, u32 which, u32 position, u32 head) const { return p + ((i64)(128 * (which * bands - first) + position) * s.heads + head) * HEAD; }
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

  Segments size;
  Strip strip;
  Mixed mixed;
  const u32 *G;  // by word, or null for 1
  bool begins;   // Then there is nothing yet to add to.
  int across;    // which of the strip's segments of keys

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread) const {
    const u32 queries = size.heads / size.keyHeads, head = get<0, 1>(tile) % queries * size.keyHeads + get<3, 0>(tile), which = get<3, 1>(tile);
    i64 whole[32];
    UNROLL for (int i = 0; i < 32; i++) {
      auto part = [&](int d, int ofV) { return sums(64 * d + i % 16 * 4 + i / 16 * 2 + ofV); };
      whole[i] = part(0, 0) + 256ll * (part(0, 1) + part(1, 0)) + 65536ll * (part(1, 1) + part(2, 0)) + 16777216ll * part(2, 1);
    }
    UNROLL for (int e = 0; e < 2; e++) {
      const u32 position = 128 * (strip.first + get<0, 1>(tile) / queries) + 64 * get<0, 0>(tile) + thread / 32 * 16 + 8 * e + thread % 32 / 4;
      const i64 times = G ? __ldg(G + size.word(strip.meeting(which, position / size.positions, across), head, position % size.positions)) : 1;
      ulonglong2 *out = mixed.at(size, which, position, head) + 4 * get<1>(tile) + thread % 4;
      UNROLL for (int i = 0; i < 16; i++) {
        const i64 sum = whole[16 * e + i];
        ulonglong2 all{0, 0};
        if (!begins) all = out[8 * i];
        const u64 low = (u64)sum * times;
        all.x += low, all.y += __mul64hi(sum, times) + (all.x < low);
        out[8 * i] = all;
      }
    }
  }

  Step prepare(Card &c, const u8 *pieces, const i8 *values) const {
    const Segments &s = size;
    const i64 piece = 2 * DIGITS * PIECE, blocks = piece * s.heads * (strip.end - strip.first), head = 2ll * HEAD * s.positions, segment = s.keyHeads * head;
    const int depth = std::min(s.bands(), strip.keyBands - across * s.bands());
    return Contraction<Mix, u8>::prepare(c, *this, {{128 * DIGITS, (strip.end - strip.first) * s.heads / s.keyHeads}, 2 * HEAD, {128, depth}, {s.keyHeads, strip.count}},
                                         pieces + across * s.bands() * blocks, {{128, piece * s.keyHeads}, {{}, blocks}, {piece, strip.keyBands * blocks}},
                                         values + (strip.keys + across) * segment, {s.positions, {{}, 128}, {head, strip.step * segment}});
  }
};

DEVICE void layWide(u32 *out, Field field, u128 value) {
  lay(out, {field.first, min(field.planes, 64)}, value), lay(out, {field.first + 64, field.planes - 64}, value >> 64);
}

// Where a meeting has its words: its piece's tables, the piece's meetings a slot, and its place among them.
struct Home {
  Table words;
  Digits top;
  int count, place;
};

// What joins a row's meetings. Its slots are runs of segments that see one another.
struct Joining {
  Segments size;
  i64 bound;
  Word *tops, *totals, *rowTops, *multipliers;  // The first two are by meeting, and the others by segment.
  u32 *G, weights[MOST_WEIGHTS];                // the latter by octaves under the row's top
  u32 octave, live, finer, runs;
  u32 from;           // A request's segments before this one have all their keys under the row's top, and no words.
  const Home *homes;  // for a request's runs, or null
  Field hot, over, atTop, more;
  Table heads;
  Field top, ties, m, rest, room;
  Digits rowTop;
  const u128 *scale;
  bool down;

  DEVICE bool plain(u32 place) const { return blockIdx.z % runs * size.segments + place < from; }
};

// Each meeting's top becomes the row's, less whole octaves.
__global__ void lowerTops(Joining j, Strip strip) {
  const Segments &s = j.size;
  const int head = blockIdx.x, row = 128 * (strip.first + blockIdx.y) + threadIdx.x, down = row / s.positions, position = row % s.positions;
  const int word = s.word(strip.meeting(blockIdx.z, down, 0), head, position), step = s.word(1, 0, 0);
  Word top = 0;
  for (int i = 0; i <= strip.place + down; i++) top = max(top, j.tops[word + i * step]);
  for (int i = 0; i <= strip.place + down; i++) {
    const Word gap = top - j.tops[word + i * step], octaves = j.plain(strip.place + down) ? 0 : (max(gap, 1ull) - 1) / j.octave;
    u32 G = 0;
    UNROLL for (int e = 0; e < MOST_WEIGHTS; e++) G |= octaves == e ? j.weights[e] : 0;
    j.tops[word + i * step] = top - octaves * j.octave, j.G[word + i * step] = G;
  }
  j.rowTops[s.word(strip.queries + blockIdx.z * strip.step + down, head, position)] = top;
}

// A warp has one head of one span.
__global__ void layRowWords(Joining j, Strip strip) {
  const Segments &s = j.size;
  const int head = blockIdx.x, down = (4 * strip.first + blockIdx.y) / s.spans(), span = (4 * strip.first + blockIdx.y) % s.spans(), position = 32 * span + threadIdx.x;
  const int own = strip.place + down, segment = strip.queries + blockIdx.z * strip.step + down, coarser = own && !j.plain(own) ? 0 : j.finer;
  const Word top = j.rowTops[s.word(segment, head, position)];
  u128 total = 0;
  u32 atTop = 0;
  for (int i = 0; i <= own; i++) {
    const int word = s.word(strip.meeting(blockIdx.z, down, i), head, position);
    const Word found = j.totals[word], octaves = (top - j.tops[word]) / j.octave, counted = min(octaves, j.live + 1ull);
    total += (u128)(found % (1ull << CLOSE_AT)) * j.G[word], atTop += found >> TOPS_AT;
    if (!j.homes || j.plain(own)) continue;
    const Home &home = j.homes[blockIdx.z % j.runs * (s.segments * (s.segments + 1) / 2) + own * (own + 1) / 2 + i];
    const int run = ((blockIdx.z / j.runs * home.count + home.place) * s.spans() + span) * s.heads + head;
    home.top.set(32ll * run + threadIdx.x, j.tops[word] - j.bound);
    if (!home.words.width) continue;
    u32 *out = home.words.p + home.words.offset<i64>(run);
    lay(out, {j.hot.first, (int)j.live + 2}, 1ull << counted), lay(out, j.over, octaves - counted), lay(out, j.atTop, found >> TOPS_AT);
    lay(out, {j.more.first, j.more.planes + paddingAfter(home.words, run)}, (found >> CLOSE_AT) % (1 << (TOPS_AT - CLOSE_AT)) - 1);
  }
  total *= 2u << coarser;
  u128 rest = 2 * j.scale[head] + (j.down ? 0 : total / 2), part = total << M_BITS;
  u64 m = 0;
  for (int i = 0; i < M_BITS; i++) {  // in steps that don't follow the values
    const bool fits = rest >= (part /= 2);
    m = 2 * m + fits, rest -= part & -(u128)fits;
  }
  j.multipliers[s.word(segment, head, position)] = m << coarser;
  j.rowTop.set(((i64)segment * s.positions + position) * s.heads + head, top - j.bound);
  if (!j.heads.width) return;
  const int run = (segment * s.spans() + span) * s.heads + head;
  u32 *out = j.heads.p + j.heads.offset<i64>(run);
  lay(out, j.top, top), lay(out, j.ties, atTop - 1), lay(out, j.m, m), layWide(out, j.rest, rest);
  layWide(out, {j.room.first, j.room.planes + paddingAfter(j.heads, run)}, total - 1 - rest);
}

struct Averaging {
  Segments size;
  Mixed mixed;
  Digits mix, o;
  Table rest, code;
  const Word *multipliers;  // or null, for the sums alone
  int shift;
  u128 offset;
};

// From the sums to o, counted from the segments first, first + step and so on. A thread has 16 coordinates, and two neighbours a run.
__global__ void __launch_bounds__(128) average(Averaging a, int first, int step) {
  const u32 row = blockIdx.x * 16 + threadIdx.x / 8, head = row % a.size.heads, position = 128 * a.mixed.first + row / a.size.heads, segment = first + blockIdx.y * step;
  const i64 line = ((i64)segment * a.size.positions + position) * a.size.heads + head, at = line * HEAD + threadIdx.x % 8 * 16, run = at / 32;
  const ulonglong2 *in = a.mixed.at(a.size, blockIdx.y, position, head) + threadIdx.x % 8;
  u128 sums[16];
  u32 w[3][16], codes[16];
  UNROLL for (int i = 0; i < 16; i++) {
    const ulonglong2 x = __ldcs(in + 8 * i);
    const u128 biased = (sums[i] = (u128)x.y << 64 | x.x) + ((u128)BIAS_64 << 64 | BIAS_64);
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = biased >> 32 * k;
  }
  UNROLL for (int k = 0; k < 3; k++) storeBytes(a.mix.p + at + 4 * k * a.mix.n, a.mix.n, a.mix.count - 4 * k, w[k]);
  if (!a.multipliers) return;
  const Word m = __ldg(a.multipliers + a.size.word(segment + position / a.size.positions, head, position % a.size.positions));
  UNROLL for (int i = 0; i < 16; i++) {
    const u128 y = sums[i] * m + a.offset;
    UNROLL for (int k = 0; k < 3; k++) w[k][i] = y >> 32 * k;
    codes[i] = __funnelshift_r(a.shift < 64 ? w[1][i] : w[2][i], a.shift < 64 ? w[2][i] : 0, a.shift);
    if (a.shift < 32) codes[i] = __funnelshift_r(w[0][i], w[1][i], a.shift);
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

// A piece's tops come by meeting, or from the rows' by token. Its meetings are then the segments from "first" on, so many a slot.
__global__ void raiseTops(ScoreRule rule, Digits tops, Digits rowTops, int first, int count) {
  const Segments &s = rule.size;
  const int head = blockIdx.x, position = 128 * blockIdx.y + threadIdx.x, meeting = blockIdx.z, segment = meeting / count * s.segments + first + meeting % count;
  const i64 top = tops.count ? tops[((meeting * s.spans() + position / 32) * s.heads + head) * 32 + position % 32] : rowTops[(segment * s.positions + position) * s.heads + head];
  rule.tops[s.word(meeting, head, position)] = top + rule.bound;
}

__global__ void storeTotals(Segments s, const Word *totals, Digits out) {
  const int head = blockIdx.x, position = 128 * blockIdx.y + threadIdx.x, meeting = blockIdx.z;
  out.set(((meeting * s.spans() + position / 32) * s.heads + head) * 32 + position % 32, totals[s.word(meeting, head, position)] % (1ull << CLOSE_AT));
}

// What both calls share. The setting "chunk" is a segment's length, and so many are "within" a run.
struct Attention {
  Card &c;
  const Json &j, &args = j["args"];
  const Share share{c, j};
  const Digits q{c, j, "q"}, k{c, j, "k"}, v{c, j, "v"};
  const int length = args["chunk"].num(), cell = args["exp"]["cell"].num(), atOnce = c.toy() ? 8 : 64;  // bands, down and across
  ScoreRule rule{{share.slots, share.positions / length, length, int(q.n / HEAD / share.tokens()), int(k.n / HEAD / share.tokens())}, {}, args["bound"].num()};
  Segments &size = rule.size;
  const int within = args["within"].num(args.has("join") ? size.segments : 1);
  std::vector<Step> steps;
  Weigh weigh{};
  i8 *values = nullptr;
  ulonglong2 *sums = nullptr;

  Lists begin(int meetings) {
    REQUIRE(cell && length % 128 == 0 && length <= 8192 && share.positions % (length * within) == 0 && q.count == 2 && k.count == 2 && rule.bound < 1ll << 39);
    REQUIRE(args["boost"].num(1) == 1 && !j["bufs"].has("layout") && (i64)std::max(meetings, size.slots * size.segments) * size.word(1, 0, 0) < 1ll << 31);
    const Lists lists(args["exp"], j["coded"]["coarse"]["steps"].nums(), cell);
    rule.cells = lists.cells, rule.tops = c.scratch<Word>(size.word(meetings, 0, 0));
    return lists;
  }

  // A piece's meetings: each one's run, and the places of both segments in it.
  std::vector<int3> meetingsOf(const Json &piece) const {
    const bool own = piece.has("own");
    const Json &ends = piece[own ? "own" : "pairs"];
    std::vector<int3> all;
    for (int run = 0, n = 0; run < share.positions / length / within; run++)
      for (int queries = 0; queries < within; queries++)
        for (int keys = own ? queries : 0; keys < queries + own; keys++, n++)
          if (n >= ends[0].num() && n < ends[1].num()) all.push_back({run, queries, keys});
    REQUIRE(all.size() && (i64)all.size() == ends[1].num() - ends[0].num());
    return all;
  }

  template <class Use> void multiply(Use use, const Strip &strip, int turns, int skip) {
    if (rule.bound >= 1ll << 31) steps.push_back(Scores<u64, Use>{rule, use, strip}.prepare(c, q, k, turns, skip));
    else steps.push_back(Scores<u32, Use>{rule, use, strip}.prepare(c, q, k, turns, skip));
  }

  // With room for so many blocks of P, and bands of sums.
  void beginMixing(const Lists &lists, int meetings, i64 blocks, i64 bands) {
    REQUIRE(v.count == 2);
    std::vector<u32> list;
    const int mark = 32 + Lists::PINS + args["join"]["mark"].num(args["exp"]["fields"]["code"].num() - 1);
    for (size_t i = 0; i < lists.weights.size(); i++) list.push_back(lists.weights[i] % (1 << Lists::TOP_AT) + (((lists.planes[i] >> mark & 1) + 64 * !i) << 24));
    weigh = {c.constant(list), (u8 *)c.scratchApart(2ll * DIGITS * PIECE * size.heads * blocks), size.heads, c.scratch<Word>(size.word(meetings, 0, 0))};
    values = c.scratch<i8>(2 * v.n), sums = c.scratch<ulonglong2>(128 * bands * size.heads * HEAD);
    steps.push_back([&c = c, s = size, v = v, values = values] { turnValues<<<dim3(s.bands(), s.keyHeads, s.slots * s.segments), 256, 0, c.stream>>>(s, v, values); });
  }

  void clear(Word *words, int meetings) {
    steps.push_back([=, &c = c, bytes = 8ll * size.word(meetings, 0, 0)] { CUDA(cudaMemsetAsync(words, 0, bytes, c.stream)); });
  }

  // Cuts a strip that begins with its own keys into thin ones, which have few later keys.
  void thinly(Strip strip, std::vector<Strip> &out) const {
    for (const int end = strip.end; strip.first < end; strip.first = strip.end) {
      strip.keyBands = strip.end = std::min({strip.first + (c.toy() ? 3 : 8), (strip.first / size.bands() + 1) * size.bands(), end});
      out.push_back(strip);
    }
  }

  void mix(const Strip &strip, const Mixed &mixed, const u32 *G = nullptr, bool begins = true) {
    for (int across = 0; across * size.bands() < strip.keyBands; across++)
      steps.push_back(Mix{size, strip, mixed, G, begins && !across, across}.prepare(c, weigh.pieces, values));
  }

  void finish(const Averaging &a, int count, int first, int step) {
    REQUIRE(a.mix.count <= 12);
    steps.push_back([=, &c = c] { average<<<dim3(8 * a.mixed.bands * a.size.heads, count), 128, 0, c.stream>>>(a, first, step); });
  }

  Step all() {
    return [steps = steps] { for (const Step &step : steps) step(); };
  }
};

// Lays a piece: some segments of each slot with their own keys, or some pairs of segments.
CALL(ints_scores) {
  Attention a{c, j};
  const Segments &s = a.size;
  const std::vector<int3> piece = a.meetingsOf(a.args);
  const bool own = a.args.has("own");
  const int first = own ? a.args["own"][0].num() : 0, count = piece.size(), meetings = s.slots * count, bands = s.bands();
  const int abreast = std::max(std::min(a.atOnce * a.atOnce / bands, 4 * a.atOnce) / bands, 1);  // segments of keys
  const Lists lists = a.begin(meetings);
  std::vector<Strip> together;
  if (own && count == s.segments) {
    together.push_back({meetings, 1, 1, 0, 0, 0, 0, 0, bands, bands});
  } else if (own && count > s.slots) {
    for (int slot = 0; slot < s.slots; slot++) together.push_back({count, 1, 1, slot * s.segments + first, slot * s.segments + first, slot * count, 0, 0, bands, bands});
  } else {
    for (int i = 0; i < count; i++) {
      const int queries = piece[i].x * a.within + piece[i].y;
      if (i && together.back().queries == queries && together.back().keyBands < abreast * bands) together.back().keyBands += bands;
      else together.push_back({s.slots, s.segments, count, queries, piece[i].x * a.within + piece[i].z, i, 0, 0, bands, bands});
    }
  }
  REQUIRE(32ll * meetings * s.spans() * s.spans() < 1ll << 32 && meetings < 1 << 16);
  const dim3 rows(s.heads, s.bands(), meetings);
  const Digits tops(c, j, "top"), rowTops(c, j, "row_top"), total(c, j, "total"), mix(c, j, "mix");
  REQUIRE(tops.count || own);
  a.steps.push_back([=, &c, rule = a.rule] { raiseTops<<<rows, 128, 0, c.stream>>>(rule, tops, rowTops, first, count); });

  if (mix.count || total.count) {
    const int down = std::clamp(a.atOnce / together[0].count, 1, bands), room = own ? down * together[0].count : abreast * bands;
    a.beginMixing(lists, meetings, room * bands, room);
    a.clear(a.weigh.totals, meetings);
    for (Strip some : together) {
      for (; own && some.first < bands; some.first = some.end) {
        some.end = std::min(some.first + down, bands);
        const Mixed mixed{a.sums, some.first, some.end - some.first};
        std::vector<Strip> thin;
        a.thinly(some, thin);
        for (const Strip &strip : thin) a.multiply(a.weigh, strip, s.heads, 1), a.mix(strip, mixed);
        a.finish({s, mixed, mix}, some.count, some.number, some.apart);
      }
      for (int slot = 0; !own && slot < s.slots; slot++) {  // Each segment of keys has sums of its own.
        Strip strip{1, 1, 1, some.queries + slot * some.step, some.keys + slot * some.step, some.meeting(slot, 0, 0), 0, 0, bands, some.keyBands};
        a.multiply(a.weigh, strip, s.heads, 1);
        strip.count = std::exchange(strip.keyBands, bands) / bands;
        a.mix(strip, {a.sums, 0, bands});
        a.finish({s, {a.sums, 0, bands}, mix}, strip.count, strip.number, 1);
      }
    }
    a.steps.push_back([=, &c, totals = a.weigh.totals] { storeTotals<<<rows, 128, 0, c.stream>>>(s, totals, total); });
  }
  Table table(c, j, "scores");
  if (u32 *codes = j["bufs"].has("codes") ? c.at<u32>(j["bufs"]["codes"]) : nullptr; j["bufs"].has("codes") || table.width) {
    if (!table.width) table.slots = s.heads;
    const int gap = fieldOf(j, "scores", "gap").planes, bits = a.rule.bound < 1ll << 31 ? 32 : 40;
    REQUIRE(table.width <= 64 && table.rows < table.slots * table.width + 8 && table.width - gap + Lists::PINS <= 24 && gap <= bits + 1);
    const i64 runs = 32ll * meetings * s.spans() * (s.spans() + own) / (1 + own) * s.heads;
    REQUIRE(!table.width || c.buffer(j["bufs"]["scores"]).bytes >= runs / table.slots * table.rows * 4);
    REQUIRE(!j["bufs"].has("codes") || c.buffer(j["bufs"]["codes"]).bytes >= 64 * runs);
    const LayScores lay{c.constant(lists.planes), table, codes, s.heads / table.slots, a.cell, Lists::PINS + fieldOf(j, "scores", "code").planes,
                        gap, own ? 1u : s.spans(), own || gap > bits};
    for (const Strip &some : together) a.multiply(lay, some, table.slots, table.skip);
  }
  return a.all();
}

}  // namespace

// The pass. Each run of segments is taken for a slot.
Step attend(Card &c, const Json &j) {
  REQUIRE(j["args"].has("whole"));
  Attention a{c, j};
  const Json &args = a.args, &join = args["join"];
  Segments &s = a.size;
  const int runs = s.segments / a.within, ofRun = a.within * (a.within + 1) / 2, bands = s.bands(), shift = args["shift"].num();
  s.slots *= runs, s.segments = a.within;
  // A strip has whole segments of queries, or a part of one.
  const int fit = std::clamp(a.atOnce / s.slots, 1, s.segments * bands), down = fit < bands ? fit : fit / bands * bands, abreast = std::clamp(a.atOnce / bands, 1, s.segments);
  const int apart = ceilDiv(down, bands) * s.segments, meetings = s.slots * apart;
  const Lists lists = a.begin(meetings);
  a.beginMixing(lists, meetings, (i64)s.slots * down * abreast * bands, s.slots * down);

  std::vector<Home> homes(runs * ofRun);
  for (int i = 0; const Json &piece : args["pieces"]) {
    const std::string number = std::to_string(i++);
    const std::vector<int3> all = a.meetingsOf(piece);
    Home home{{c, j, "tops" + number}, {c, j, "top" + number}, (int)all.size(), 0};
    for (const int3 at : all) homes[at.x * ofRun + at.y * (at.y + 1) / 2 + at.z] = home, home.place++;
  }
  std::vector<u128> scale;
  for (size_t i = 0; i < args["scale"].size(); i++) {
    if (i / s.keyHeads % a.share.parts != (size_t)a.share.own) continue;
    scale.push_back(0);
    for (char digit : args["scale"][i].text) scale.back() = 10 * scale.back() + (digit - '0');
  }
  auto word = [&](const char *name) { return fieldOf(j, "tops0", name); };
  auto field = [&](const char *name) { return fieldOf(j, "heads", name); };
  const i64 rows = s.word(s.slots * s.segments, 0, 0);
  Joining joining{s, a.rule.bound, a.rule.tops, a.weigh.totals, c.scratch<Word>(rows), c.scratch<Word>(rows), c.scratch<u32>(s.word(meetings, 0, 0)), {},
                        (u32)join["octave"].num(2 << a.cell), u32(join.has("weights") ? join["weights"].size() - 1 : join["live"].num()), (u32)join["finer"].num(), (u32)runs, u32(args["from"].num(join["from"].num()) / a.length), args.has("pieces") ? c.constant(homes) : nullptr,
                        word("hot"), word("over"), word("tops"), word("more"), {c, j, "heads"}, field("top"), field("ties"), field("m"), field("rest"), field("room"),
                        {c, j, "row_top"}, c.constant(scale), args["down"].flag()};
  Averaging averaging{s, {}, {c, j, "mix"}, {c, j, "o"}, {c, j, "table"}, {c, j, "code"}, joining.multipliers, shift, (u128)65537 << (shift - 1)};
  REQUIRE((int)scale.size() == s.heads && joining.live < 31 && joining.m.planes <= M_BITS && joining.finer <= 16 && joining.room.planes + M_BITS <= 128 && shift <= 80 && !args.has("signed"));
  REQUIRE(joining.room.first + joining.room.planes == joining.heads.width || !joining.heads.width);

  REQUIRE((args.has("pieces") || s.segments == 1) && s.slots < 1 << 16);
  REQUIRE(s.segments == 1 || a.rule.bound < 1ll << 31 || c.toy());  // Gaps stay under 2^32.
  for (u32 e = 0; e <= joining.live; e++) joining.weights[e] = join.has("weights") ? join["weights"][e].num() : 1 << (joining.live - e);

  for (int row = 0, n; row < s.segments * bands; row += n) {
    const int own = row / bands, first = row % bands;
    n = std::min(down, (down < bands ? own + 1 : s.segments) * bands - row);
    auto from = [&](int keys) { return Strip{s.slots, s.segments, apart, own, keys, keys, own, first, first + n, std::min(abreast, own - keys) * bands}; };
    std::vector<Strip> strips;
    for (int keys = 0; keys < own; keys += abreast) strips.push_back(from(keys));
    a.thinly(from(own), strips);
    a.clear(joining.tops, meetings), a.clear(joining.totals, meetings);
    for (const Strip &strip : strips) a.multiply(FindTops{}, strip, s.heads, 1);
    a.steps.push_back([=, &c, strip = from(0)] { lowerTops<<<dim3(s.heads, n, s.slots), 128, 0, c.stream>>>(joining, strip); });
    averaging.mixed = {a.sums, first, n};
    for (const Strip &strip : strips) a.multiply(a.weigh, strip, s.heads, 1), a.mix(strip, averaging.mixed, joining.G, !strip.keys);
    a.steps.push_back([=, &c, strip = from(0)] { layRowWords<<<dim3(s.heads, 4 * n, s.slots), 32, 0, c.stream>>>(joining, strip); });
    a.finish(averaging, s.slots, own, s.segments);
  }
  return a.all();
}

}  // namespace ints::spread
