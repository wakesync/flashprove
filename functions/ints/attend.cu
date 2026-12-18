// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call ints_attend. No score is ever stored: q k is multiplied for the rows' tops, again for the weights that mix
// the values, and a third time for the table. The call may lack the table. A second call, which reads the tops, then lays it.
#include "attend.cuh"
#include "wide.cuh"

namespace ints {
namespace {

// A thread's 32 scores are those of one position and head with one span of keys. Its warp has eight positions and four spans.
struct Run {
  int block, place, turn, head;  // A position's heads come in turns, as the slots of one of its places.
  int row, spans;                // the warp's first among all tiles' rows, and how many of its spans exist
  int word, distance, last;      // the last key that it sees
};

struct ScoreRule {
  Sizes size;
  Cells cells;
  i64 bound;
  u32 boost;
  const i64 *far;  // what a score loses by the key's distance, from -127 on, or null
  Seen seen;
  Word *tops;  // plus the bound
  bool folded;  // Then a run's row is the number of its warp's first position.
  int slotTiles = size.tiles.before(size.tiles.spans);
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
  static constexpr bool LISTED = requires(Use use) { use.list; };
  using Shared = Use::Shared;

  struct Own {
    ListedTiles::Walk walk;
    Run run;
    Word top;
    bool begun = false;
  };

  Use use;
  ListedTiles::List tiles{};

  DEVICE void advance(Own &own, int thread) const {
    Run &run = own.run;
    constexpr bool PLAIN = requires { requires Use::IS_PLAIN; };
    if ((run.turn = own.walk.next(tiles))) {
      run.word += size.word(0, tiles.step, 0);
    } else {
      const int4 tile = own.walk.tile;
      const u32 slot = min(own.walk.slot, size.slots - 1), position = 64 * tile.x + thread / 4u, span = position / 32, keySpan = 4 * tile.y + thread % 4u;
      run.block = size.block(slot, position / 128, tile.y), run.place = tile.w, run.word = size.word(slot, tile.z, position);
      run.row = 32 * (slot * slotTiles + size.tiles.before(span) + 4 * (tile.y - size.firstKeys(position / 128))) + (position & 24);
      if (!PLAIN && folded) run.row = slot * size.positions + (position & ~7);
      run.spans = position < size.positions ? span + 1 - 4 * tile.y : 0, run.distance = position - 32 * keySpan;
      run.last = thread % 4 < run.spans && seen(slot * size.tiles.spans, span, keySpan) ? run.distance : -1;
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
    auto loss = [&](int i) { return Gap(sizeof(Gap) > 4 && far ? __ldg(far + run.distance - i) : 0); };
    auto work = [&](auto hides) {
      if constexpr (LISTED) {
        const Gap window = cells.count << cells.shift, top = highest - window - 1, factor = -(Gap)boost;
        use(run, thread, shared, [&](int i) {  // The second result is the curve's argument less one window.
          const bool hidden = hides && i > run.last;
          const Gap lowered = product(i) * factor + (hidden ? (Gap)bound : top) + loss(i);
          int cell = (int)lowered >> cells.shift;
          if (hidden || lowered < ~window) cell &= cells.past - 1;
          if constexpr (requires { use.totals; }) {  // No cell past the window has a weight.
            const Gap end = window + (1 << cells.shift), raised = min(product(i) * factor + (top + end) + loss(i), end);
            cell = hidden ? 0 : ((u32)raised >> cells.shift) - cells.count - 1;
          }
          return std::pair{shared.list[MOST_CELLS + 1 + cell], lowered};
        });
      } else {
        using Score = std::make_signed_t<Gap>;
        Score best = -bound;
        UNROLL for (int i = 0; i < 32; i++) best = hides && i > run.last ? best : max(best, Score(hides ? product(i) * boost - loss(i) : product(i)));
        if (!hides) best *= boost;
        UNROLL for (int i = 1; i < 4; i *= 2) best = max(best, __shfl_xor_sync(~0u, best, i));
        if (thread % 4 == 0) atomicMax(tops + run.word, Gap(best + bound));
      }
    };
    if (sizeof(Gap) > 4 || __any_sync(~0u, run.last < 31)) work(std::true_type{});
    else work(std::false_type{});
  }

  // The heads of a place lie "skip" apart.
  Step prepare(Card &c, const Digits &q, const Digits &k, int depth, int turns, int skip) {
    const Sizes &s = size;
    std::vector<int4> all;
    for (int band = 0; band < s.bands(); band++)
      for (int keys = s.firstKeys(band); keys <= band; keys++)
        for (int place = 0; place < s.heads / turns; place++)
          for (int half : {0, 1}) all.push_back({2 * band + half, keys, place / skip * turns * skip + place % skip, place});
    tiles = {c.constant(all), (u32)all.size(), (u32)s.slots, (u32)turns, (u32)skip};
    const i64 line = s.heads * depth, keys = s.stored * depth;
    const int spans = k.n / s.slots / keys / 32;
    return Contraction<Scores>::prepare(c, *this, {{8, 2, s.positions / 8}, {2, spans, 32}, depth, {{s.keyHeads, s.heads / s.keyHeads}, s.slots}},
                                        q.p, {{line, q.n, 8 * line}, {}, {{depth, s.keyHeads * depth}, s.positions * line}},
                                        k.p, {{k.n, 32 * keys, keys}, {}, {{depth, {}}, 32 * spans * keys}}, {{}, tiles});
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
  const u32 *list;
  u8 *pieces;
  int heads;
  Word *totals;  // the sum of P, and from bit TIES_AT the number of scores at the top

  DEVICE void operator()(const Run &run, u32 thread, Shared &, auto look) const {
    uint4 *out = (uint4 *)(pieces + (2ll * DIGITS * (run.block * heads + run.head) + run.word / 64u % 2 * DIGITS) * PIECE) + thread / 4 * 8 + thread % 4;
    Word total = 0;
    UNROLL for (int half = 0; half < 2; half++) {
      u32 w[4][4], sum = 0;
      UNROLL for (int i = 0; i < 16; i++) sum += w[i / 4][i % 4] = look(16 * half + i).first;
      UNROLL for (auto &four : w) turnBytes(four);
      UNROLL for (int d = 0; d < DIGITS; d++) out[512 * d + 4 * half] = {w[0][d], w[1][d], w[2][d], w[3][d]};
      total += sum % (1 << Lists::TOP_AT) + ((Word)(sum >> Lists::TOP_AT) << TIES_AT);
    }
    UNROLL for (int i = 1; i < 4; i *= 2) total += __shfl_xor_sync(~0u, total, i);
    if (thread % 4 == 0) atomicAdd(totals + run.word, total);
  }
};

// Writes the table and the codes (spec/MACHINE.md). Stores fill whole sectors, so up to seven planes wait for the next turn.
template <bool CELLS, bool LIFTED = false, bool PLAIN = false> struct LayScores {
  static constexpr bool IS_LIFTED = LIFTED, IS_PLAIN = PLAIN;  // the latter: nothing is folded
  struct Shared {
    u64 list[2 * MOST_CELLS + 1];
    u32 runs[256][81];
  };
  const u64 *list;
  Table table;
  u32 *codes;
  int places, low, later, gates;  // a position's; and the planes of "above", of what the ceiling sets and of the first gate
                                  // In cells: the first pinned plane, the code's end in a list, and its first plane.
  int folded;                     // a slot's spans, if the triangle is folded
  u64 lift = 0;                   // what the table's bound has over the rule's

  DEVICE void operator()(const Run &run, u32 thread, Shared &shared, auto look) const {
    constexpr int BITS = sizeof(look(0).second) > 4 || LIFTED ? 40 : 32;
    const int folded = PLAIN ? 0 : this->folded;
    const u32 lane = thread % 32, start = run.turn * table.width, waiting = start % 8;
    u32(*runs)[81] = shared.runs + (thread - lane), *planes = runs[lane] + waiting, words[2][32], listed[32];
    // Four threads store 16 words of a run, for four positions.
    u32 row = run.row + lane / 4 % 4 * 32 + lane / 16 * 4, step = 1;
    bool wanted = int(lane / 4 % 4) < run.spans;
    if (folded) {
      const int span = run.row / 32 % folded;
      const Fold at(folded, span, span - (run.distance >> 5) - lane % 4 + lane / 4 % 4);
      step = folded / 2 + 1, row = (run.row + 32 * (at.row - span) + lane / 16 * 4) * step + at.fold, wanted = at.row >= 0 && run.spans > 0;
    }
    auto store = [&](u32 *to, u32 pitch, u32 first, u32 end) {
      const u32 word = first + lane % 4 * 4, span = lane / 4 % 4, position = lane / 16 * 4, *from = runs[4 * position + span] + word;
      uint4 got[4];
      UNROLL for (int i = 0; i < 4; i++, from += 4 * 81) got[i] = {from[0], from[1], from[2], from[3]};
      to += (u64)row * pitch + word;
      if (word < end && wanted) {
        UNROLL for (int i = 0; i < 4; i++) __stcs((uint4 *)(to + i * step * pitch), got[i]);
      }
    };

    u32 code[32];
    UNROLL for (int i = 0; i < 32; i++) {
      const auto [entry, lowered] = look(i);
      const u64 laid = lowered + (LIFTED && i > run.last ? lift : 0);
      listed[i] = entry >> 32, code[i] = entry, words[0][i] = laid, words[1][i] = laid >> 32;
    }
    UNROLL for (int i = 0; i < 8; i++) {
      const u32 *four = code + 4 * i, even = __byte_perm(four[0], four[2], 0x4051), odd = __byte_perm(four[1], four[3], 0x4051);
      runs[lane][8 + i] = __byte_perm(even, odd, 0x7362);
      runs[lane][16 + i] = (__byte_perm(even, even >> 4, 0x5410) & 0x0f0f0f0f) | (__byte_perm(16 * odd, odd, 0x5410) & 0xf0f0f0f0);
    }
    __syncwarp();
    store(codes + 16 * run.head - 8, 16 * places * table.slots, 8, 24);

    sortBytes(words[0]), sortBytes(words[1]), sortBytes(listed), toPlanes(listed);
    __syncwarp();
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
      planes[gates - 1] = __funnelshift_lc(0, ~0u, max(run.last + 1, 0));
    } else {
      UNROLL for (int i = 0; i < BITS; i++) {
        if (i % 8 == 0) toPlanes(words[i / 32] + i % 32);
        if (i < 20 || i / 4 * 4 < low) planes[i] = words[i / 32][i % 32];
      }
      UNROLL for (int i = BITS - 1; i >= 0; i--) {
        if (i % 4 == 3 && i < low) break;
        if (i >= low) planes[i + 2] = words[i / 32][i % 32] & listed[0];
      }
      UNROLL for (int i = 0; i < 6; i++) planes[later + i] = i ? 0 : __funnelshift_lc(0, ~0u, max(run.last + 1, 0));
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
  bool own = threadIdx.x / (HEAD / 4) % 3 == 0;
  out[(i64)blockIdx.x * HEAD + threadIdx.x] = in[(i64)blockIdx.x * HEAD / 2 + threadIdx.x % (HEAD / 2)] & (own ? ~0u : mask);
}

// v with the keys last: (slot, head, line, band, key).
// The lines are in the order that Mix wants, and the keys as in a piece.
__global__ void __launch_bounds__(256) turnValues(Sizes size, Digits v, i8 *out) {
  __shared__ u32 turned[2 * HEAD][33];
  int slot = blockIdx.z, head = blockIdx.y, lane = threadIdx.x % 32, warp = threadIdx.x / 32, first = 128 * blockIdx.x;
  UNROLL for (int i = warp; i < 64; i += 8) {
    u32 w[4];
    int key = min(first + i / 8 % 4 * 32 + i / 32 * 16 + i / 2 % 4 * 4, size.positions - 4);
    const i8 *in = v.p + i % 2 * v.n + (((i64)slot * size.positions + key) * size.stored + head) * HEAD + 4 * lane;
    UNROLL for (int k = 0; k < 4; k++) w[k] = *(const u32 *)(in + k * size.stored * HEAD);
    turnBytes(w);
    UNROLL for (int k = 0; k < 4; k++) turned[i % 2 * HEAD + 32 * k + lane][i / 2] = w[k];
  }
  __syncthreads();
  for (int line = warp; line < 2 * HEAD; line += 8) {
    int coordinate = line / 128 * 64 + line / 2 % 4 * 16 + line / 8 % 16;
    i8 *to = out + ((i64)slot * size.keyHeads + head) * 2 * HEAD * 128 * gridDim.x + line * 128 * gridDim.x + first;
    ((u32 *)to)[lane] = turned[line % 2 * HEAD + coordinate % 4 * 32 + coordinate / 4][lane];
  }
}

// P v for one band, and from that o. A tile is 64 positions with all of P's digits, by 64 coordinates with both of v's.
struct Mix : Average {
  using Shape = tuple<tuple<int, int>, int, tuple<int, int>, tuple<int, int>>;
  using Tile = tuple<tuple<Int<64 * DIGITS>, _1>, _128, tuple<_128, _1>>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64>, tuple<_1, i64>, tuple<i64, i64>>;
  using StrideB = tuple<i64, tuple<_1, i64>, tuple<i64, i64>>;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedPingpong;
  using Order = void;
  using Shared = Room[128];  // for the group of warps whose turn it is
  struct Own {};

  int band;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread, Shared &shared, Own &) const {
    const u32 position = 128 * band + 64 * get<0, 0>(tile) + thread / 32 * 16;
    if (__any_sync(~0u, position >= size.positions)) return;
    finish(get<3, 1>(tile), get<0, 1>(tile) * size.keyHeads + get<3, 0>(tile), get<1>(tile), position, thread, shared, [&](int i) {
      auto part = [&](int d, int ofV) { return sums(64 * d + i % 16 * 4 + i / 16 * 2 + ofV); };
      return WIDE_BIAS + part(0, 0) + 256ll * (part(0, 1) + part(1, 0)) + 65536ll * (part(1, 1) + part(2, 0)) + 16777216ll * part(2, 1);
    });
  }

  Step prepare(Card &c, const u8 *pieces, const i8 *values) const {
    const Sizes &s = size;
    const i64 block = 2ll * DIGITS * PIECE * s.heads, line = 128 * s.bands(), head = 2 * HEAD * line;
    return Contraction<Mix, u8>::prepare(c, *this, {{128 * DIGITS, s.heads / s.keyHeads}, 2 * HEAD, {128, band + 1 - s.firstKeys(band)}, {s.keyHeads, s.slots}},
                                         pieces + s.before(band) * block, {{128, 2 * DIGITS * PIECE * s.keyHeads}, {{}, block}, {2 * DIGITS * PIECE, s.before(s.bands()) * block}},
                                         values + 128 * s.firstKeys(band), {line, {{}, 128}, {head, s.keyHeads * head}});
  }
};

struct WordFields {
  Field top, ties, m, rest, room;
};

// A warp has one head of one span. The totals become the multipliers m.
__global__ void layRowWords(Sizes size, Table table, WordFields f, const Word *tops, u64 lift, Word *totals, const i64 *scale, bool down) {
  int head = blockIdx.x, span = blockIdx.y, run = (blockIdx.z * size.tiles.spans + span) * size.heads + head;
  int word = size.word(blockIdx.z, head, 32 * span + threadIdx.x);
  u64 total = 2 * (totals[word] % (1ull << TIES_AT));
  u64 above = 2 * scale[head] + (down ? 0 : total / 2), m = above / total, rest = above - m * total;
  u32 *out = table.p + table.offset<i64>(run);
  if (run / table.skip % table.slots == table.slots - 1) f.room.planes += table.rows - table.slots * table.width;
  lay(out, f.top, tops[word] + lift), lay(out, f.ties, (totals[word] >> TIES_AT) - 1);
  lay(out, f.m, m), lay(out, f.rest, rest), lay(out, f.room, total - 1 - rest);
  totals[word] = m;
}

CALL(ints_attend) {
#ifdef LONG
  if (j["args"].has("chunk")) return spread::attend(c, j);
#endif
  const Json &args = j["args"], &bufs = j["bufs"], &config = c.config();
  Digits q(c, j, "q"), k(c, j, "k"), v(c, j, "v"), mix(c, j, "mix");
  std::vector<i64> far = args["far"].nums();
  const bool joined = args["joined"].flag(), blind = args.has("joined") && !skipsPadding(c);  // Then every model takes the long paths.
  const int tokens = tokensOf(c), stored = k.n / HEAD / tokens, depth = HEAD << (joined || blind);
  const Sizes size{(int)config["slots"].num(), (int)config["positions"].num(), int(q.n / HEAD / tokens), keyHeadsOf(c, j, stored), stored, Tiles(config)};
  if (blind || far.size()) far.resize(128 * size.bands()), far.insert(far.begin(), 127, 0);
  const int cell = args["exp"]["cell"].num();
  const std::vector<i64> coarse = j["coded"]["coarse"]["steps"].nums();
  const Lists lists = cell ? Lists(args["exp"], coarse, cell) : Lists(Curve(args["exp"]), coarse);
  // A model's own bound may allow short sums. The lift leaves the planes that the lists read as they are.
  const i64 bound = args["bound"].num(), period = (i64)lists.cells.past << lists.cells.shift, spare = (bound - args["own"].num(bound)) / period * period;
  const i64 lift = far.size() || bound - spare >= 1ll << 31 ? 0 : spare, words = size.word(size.slots, 0, 0);
  Word *tops = bufs.has("tops") ? c.at<Word>(bufs["tops"]) : c.scratch<Word>(words);
  ScoreRule rule{size, lists.cells, bound - lift, (u32)args["boost"].num(1), far.size() ? c.constant(far) + 127 : nullptr, Seen(c, bufs), tops, config["folded"].flag()};
  REQUIRE(q.count == 2 && k.count == 2 && bound < 1ll << 39 && (!bufs.has("tops") || c.buffer(bufs["tops"]).n >= 8 * words));

  std::vector<Step> steps;
  for (Digits *x : {&q, &k}) {
    if (depth == HEAD) break;
    Digits single = *x;
    x->n *= 2, x->p = c.scratch<i8>(2 * x->n);
    steps.push_back([=, &c, out = x->p] { joinHeads<<<single.n / HEAD, HEAD, 0, c.stream>>>((u32 *)single.p, (u32 *)out, -joined); });
  }
  auto multiply = [&]<class Use>(Use use, int turns, int skip) {
    if constexpr (!requires { requires Use::IS_LIFTED; }) {
      if (rule.bound >= 1ll << 31 || rule.far) return steps.push_back(Scores<u64, Use>{rule, use}.prepare(c, q, k, depth, turns, skip));
    }
    steps.push_back(Scores<u32, Use>{rule, use}.prepare(c, q, k, depth, turns, skip));
  };

  if (mix.count) {
    Word *totals = c.scratch<Word>(words);
    const int bands = size.bands();
    i8 *values = c.scratch<i8>(2ll * HEAD * 128 * bands * size.keyHeads * size.slots);
    steps.push_back([=, &c] {
      for (Word *x : {tops, totals}) CUDA(cudaMemsetAsync(x, 0, 8 * words, c.stream));
      turnValues<<<dim3(bands, size.keyHeads, size.slots), 256, 0, c.stream>>>(size, v, values);
    });
    multiply(FindTops{}, size.keyHeads, 1);

    auto field = [&](const char *name) { return fieldOf(j, "heads", name); };
    WordFields fields{field("top"), field("ties"), field("m"), field("rest"), field("room")};
    auto planes = [&](const char *role) {
      Table table(c, j, role);
      std::vector<int2> runs;
      for (int i = 0; i < 4 * size.heads; i++) {
        const bool last = i / table.skip % table.slots == table.slots - 1;
        runs.push_back({table.offset(i), table.width + last * (table.rows - table.slots * table.width)});
      }
      return Mix::Planes{table, (const uint4 *)c.constant(runs), (u32)table.offset(4 * size.heads)};
    };
    const Average average{size, totals, mix, {c, j, "o"}, planes("table"), planes("code")};
    REQUIRE(v.count == 2 && mix.count <= 7 && average.rest.width <= 48);
    u8 *pieces = (u8 *)c.scratchApart(2ll * DIGITS * PIECE * size.heads * size.block(size.slots, 0, 0));
    multiply(Weigh{c.constant(lists.weights), pieces, size.heads, totals}, size.keyHeads, 1);
    steps.push_back([=, &c, heads = Table(c, j, "heads"), scale = c.constant(args["scale"].nums()), down = args["down"].flag()] {
      layRowWords<<<dim3(size.heads, size.tiles.spans, size.slots), 32, 0, c.stream>>>(size, heads, fields, tops, lift, totals, scale, down);
    });
    for (int band = 0; band < bands; band++) steps.push_back(Mix{average, band}.prepare(c, pieces, values));
  }
  auto lay = [&]<bool CELLS>(LayScores<CELLS> x, int turns, int skip) {
    auto as = [&](auto lifted, auto plain) { multiply(LayScores<CELLS, lifted, plain>{x.list, x.table, x.codes, x.places, x.low, x.later, x.gates, x.folded, u64(lift)}, turns, skip); };
    constexpr std::true_type yes;
    constexpr std::false_type no;
    if (x.folded) lift ? as(yes, no) : as(no, no);
    else lift ? as(yes, yes) : as(no, yes);
  };
  if (Table table(c, j, "scores"); table.width && cell) {
    const int gap = fieldOf(j, "scores", "gap").planes;
    REQUIRE(table.width <= 64 && table.rows < table.slots * table.width + 8 && table.width - gap + Lists::PINS <= 24);
    lay(LayScores<true>{c.constant(lists.planes), table, c.at<u32>(bufs["codes"]), size.heads / table.slots, cell, Lists::PINS + fieldOf(j, "scores", "code").planes, gap, rule.folded * size.tiles.spans}, table.slots, table.skip);
  } else if (table.width) {
    const int low = fieldOf(j, "scores", "low").planes, gates = table.width - fieldOf(j, "scores", "gates").planes;
    const int later = ceilLog2(args["ceiling"].num() - bound - (1 << low) - 1) + 2;
    REQUIRE(table.width <= 64 && table.rows < table.slots * table.width + 8 && gates <= later + 6);
    lay(LayScores<false>{c.constant(lists.planes), table, c.at<u32>(bufs["codes"]), size.heads / table.slots, low, later, gates, rule.folded * size.tiles.spans}, table.slots, table.skip);
  }
  return [=] { for (const Step &step : steps) step(); };
}

}  // namespace
}  // namespace ints
