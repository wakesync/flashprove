// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// bitcommit (spec/MACHINE.md, section 11).
//
// The transform takes three passes: down to spans, down to tiles, and down to leaves, which are hashed at once. Only
// the last levels mix the cards, so a span may move to the card that hashes it in any pass.
// All passes use the links: the first writes group 0 across, the second group 2, and the third reads the other two.
//
//
#include "binary.h"
#include "runtime.h"
#ifdef CHAIN
#include "chain/units.h"
#endif

namespace binary {
namespace {

struct Piece {
  const u32 *words;
  u32 *lastPage;
  i64 size, first, pages;  // the words before its zeros, and its pages
#ifdef CHAIN
  Runs32 runs;  // of pages
  i64 ones;     // the page that stands for a dead one
#endif
};
constexpr int PAGE_WORDS = 2 * ROWS * PAGE;

__global__ void listPages(const Piece *pieces, const u32 *arena, u64 *pages) {
  const Piece piece = pieces[blockIdx.y];
  const i64 own = blockIdx.x * blockDim.x + threadIdx.x, whole = piece.size / PAGE_WORDS, rest = piece.size % PAGE_WORDS;
  for (i64 i = own; i < piece.pages; i += PAGE_WORDS) {
    i64 place = i;
#ifdef CHAIN
    if (const u32 found = piece.runs.find(i); place = found, !~found) place = piece.ones;
#endif
    pages[piece.first + i] = i >= whole + !!rest ? 0 : Message::entry(((i < whole ? piece.words + place * PAGE_WORDS : piece.lastPage) - arena) / 4);
  }
  if (rest) piece.lastPage[own] = own < rest ? piece.words[whole * PAGE_WORDS + own] : 0;
}

// A cut's blocks of one size. Its pairs from "plain" on are copied: all of short or narrow blocks, and a page that may pass the table's end.
struct Region {
  const Pair *table;
  Pair *copies;
  i64 inTable, plain, pairs;  // inTable counts those before its zeros
  Cut cut;
  u32 size;
  bool alone;  // in its pages
#ifdef CHAIN
  Runs32 runs;  // of pairs
  u32 live;
#endif

  ON_CARD const Pair *at(i64 pair) const {
#ifdef CHAIN
    if (const u32 place = runs.find(pair); runs.before) return table + (~place ? place : live * runs.size + pair % runs.size);
#endif
    return table + pair;
  }
  ON_CARD i64 source(i64 pair) const {
    const u32 slot = pair >> cut.bits - 1, block = slot >> size, each = cut.blocks(size), slice = block / each, from = size == cut.most ? 0 : cut.A >> size + 1 << size + 1;
    const i64 line = (i64)(slice / cut.slices()) * cut.A + from + (block % each << size) + slot % (1 << size);
    return (line * cut.S + cut.first + (slice % cut.slices() << cut.bits)) / 2 + pair % (1 << cut.bits - 1);
  }
};

__global__ void listCuts(const Region *regions, const Pair *arena, u64 *pages, const Islands islands) {
  constexpr i64 IN_PAGE = 32 * PAGE;
  const Region &region = regions[blockIdx.y];
  const i64 own = blockIdx.x * blockDim.x + threadIdx.x, all = gridDim.x * blockDim.x, first = region.cut.at[region.size] / 2;
  auto page = [&](i64 pair) -> u64 & { return pages[islands.past((first + pair) / 32) / PAGE]; };
  for (i64 i = IN_PAGE * own; i < region.plain; i += IN_PAGE * all)
    if (const i64 from = region.source(i); from < region.inTable) page(i) = Message::entry(region.at(from) - arena, region.cut.S / 2);
  for (i64 i = region.plain + own; i < region.pairs; i += all) {
    if (region.alone && region.source(i / IN_PAGE * IN_PAGE) >= region.inTable) continue;
    const i64 from = region.source(i);
    Pair *to = region.copies + (i - region.plain);
    *to = from < region.inTable ? *region.at(from) : Pair{};
    if ((first + i) % IN_PAGE == 0) page(i) = Message::entry(to - arena);
  }
}

__global__ void secretBlocks(Secrets secrets, Blake *out, i64 n) {
  if (i64 i = blockIdx.x * blockDim.x + threadIdx.x; i < n) out[i] = secrets.block(i);
}

struct Job {
  Message message;
  Points points;
  Pair *rooms[GROUPS + 1];  // group 2 moves to the last
  i64 toPeer[MAX_CARDS];
  Digest *fours;           // the tree's level 2
  u32 card, first, count;  // the spans at hand
  bool summed;             // Then the message is what toRuns made of it.

  // One card's share of a span. It lies on that card until it has crossed.
  template <u32 CARDS> ON_CARD Pair *share(int room, bool crossed, u32 span, u32 of) const {
    return rooms[room] + toPeer[crossed ? span % CARDS : of] + (crossed ? span - span % CARDS + of : span) * (8l * SPAN / CARDS);
  }
};

// Eight levels for a group of rows, in the shared memory of 128 threads.
struct Pass {
  Pair heap[256], values[16][128];

  ON_CARD void begin(Points points, u32 run) {
    const Pair lower = points.heap(run, threadIdx.x), upper = points.heap(run, threadIdx.x + 128);
    heap[threadIdx.x] = lower, heap[threadIdx.x + 128] = upper;
  }
  // Thread 8 g + r brings two rows' coefficients g, g + 16, ..., and gets their values from 16 g on.
  ON_CARD void transform(Pair (&x)[16], bool wanted = true) {
    fourLevels(x, heap, 1);
#pragma unroll
    for (int i = 0; i < 16; i++) values[i][threadIdx.x] = x[i];
    __syncthreads();
    if (!wanted) return;
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = values[threadIdx.x / 8][8 * i + threadIdx.x % 8];
    fourLevels(x, heap, 16 + threadIdx.x / 8);
  }
};

// A long message takes three levels first. Its parts, of so many pages, add up to one for each run of this eight.
__global__ void __launch_bounds__(256) toRuns(Message in, Message out, Points points, u32 eight, u32 part) {
  __shared__ Pair heap[8], onEight[4];
  if (threadIdx.x < 8) heap[threadIdx.x] = points.heap(eight, threadIdx.x);
  if (threadIdx.x < 4) onEight[threadIdx.x] = factor(points.basis(threadIdx.x, eight));
  __syncthreads();
  for (u32 within = threadIdx.x; within < PAGE * ROWS / 2; within += 256) {
    Pair x[8] = {};
    auto forParts = [&](const Message &m, u32 first, auto use) {
#pragma unroll
      for (int i = 0; i < 8; i++)
        if (u64 found = m.find(blockIdx.x + (first + i) * part)) use(x[i], (Pair &)m.at(found, within / 32)[within % 32]);
    };
    forParts(in, 0, [](Pair &x, Pair y) { x = y; });
    for (u32 k = 1; __clz(k) >= __clz(eight); k++)
      forParts(in, 8 * k, [w = onEight[k]](Pair &x, Pair y) { x = {timesPlus(y.a, w, x.a), timesPlus(y.b, w, x.b)}; });
#pragma unroll
    for (int k = 0; k < 12; k++) {
      const int half = 4 >> k / 4, run = k % 4 / half, i = 2 * half * run + k % half;
      butterfly(x[i], x[i + half], heap[(1 << k / 4) + run]);
    }
    forParts(out, 0, [](Pair x, Pair &y) { y = x; });
  }
}

// For a run of 256 spans, the message's parts of that length are added up first. The runs' blocks share their reads.
template <u32 CARDS> __global__ void __launch_bounds__(128, 4) toSpans(const Job job, u32 runs) {
  __shared__ Pass pass;
  constexpr u32 STEP = 16 * SPAN / CARDS / PAGE, PART = 16 * STEP;
  const u32 g = threadIdx.x / 8, r = threadIdx.x % 8, group = blockIdx.x / runs % GROUPS, column = blockIdx.x / runs / GROUPS;
  const u32 run = job.first / 256 + blockIdx.x % runs, span = blockIdx.x % runs * 256 + 16 * g;
  const u32 page = (g * SPAN / CARDS + column) / PAGE, pages = job.summed ? 0 : job.message.len / PAGE, within = group * 8 + r;
  Pair x[16] = {};
  auto one = [&](u32 page) {
    const u64 found = job.message.find(page);
    return found ? (u64)job.message.at(found, column % PAGE) : 0;
  };
  auto find = [&](u32 part) { return Pair{one(page + part * PART + r * STEP), one(page + part * PART + (r + 8) * STEP)}; };
  auto forPart = [&](Pair found, auto use) {
#pragma unroll
    for (int i = 0; i < 16; i++)
      if (u64 from = __shfl_sync(~0u, i < 8 ? found.a : found.b, i % 8, 8)) use(i, (const Pair *)from + within);
  };
  auto add = [&](int i, Pair y, Pair w) { x[i] = {timesPlus(y.a, w, x[i].a), timesPlus(y.b, w, x[i].b)}; };

  const Pair first = find(job.summed * run % 8), second = find(1);
  const bool more = run && PART < pages;
  Pair w = factor(job.points.even(run / 2).a ^ run % 2);
  pass.begin(job.points, run);
  forPart(first, [&](int i, const Pair *from) { x[i] = *from; });
  if (more) forPart(second, [&](int i, const Pair *from) { startCopy(&pass.values[i][threadIdx.x], from); });
  awaitCopies();
  if (more) forPart(second, [&](int i, const Pair *) { add(i, pass.values[i][threadIdx.x], w); });
#pragma unroll 1
  for (u32 part = 2; part * PART < pages && __clz(part) >= __clz(run); part++) {
    w = factor(job.points.basis(part, run));
    forPart(find(part), [&](int i, const Pair *from) { add(i, *from, w); });
  }
  pass.transform(x, span < job.count);
#pragma unroll
  for (int i = 0; i < 16; i++)
    if (span + i < job.count) job.share<CARDS>(group, group == 0, span + i, job.card)[8 * column + r] = x[i];
}

template <u32 CARDS> __global__ void __launch_bounds__(128, 4) toTiles(const Job job) {
  __shared__ Pass pass;
  constexpr u32 STEP = 8 * TILE / CARDS;
  const u32 g = threadIdx.x / 8, within = (8 * blockIdx.y + blockIdx.x % 8) * 8 + threadIdx.x % 8;
  const u32 group = blockIdx.x / 8 % GROUPS, other = (blockIdx.x / 8 / GROUPS + job.card) % CARDS;
  const u32 span = CARDS * blockIdx.z + (group ? other : job.card), of = group ? job.card : other;
  const Pair *in = job.share<CARDS>(group, group == 0, span, of) + g * STEP + within;
  Pair x[16];
#pragma unroll
  for (int i = 0; i < 16; i++) x[i] = in[16 * i * STEP];
  pass.begin(job.points, job.first + span);
  __syncthreads();
  pass.transform(x);
  Pair *out = job.share<CARDS>(group == 2 ? GROUPS : group, group % 2 == 0, span, of) + 16 * g * STEP + within;
#pragma unroll
  for (int i = 0; i < 16; i++) out[i * STEP] = x[i];
}

// Four tiles' leaves wait, so that every thread has a node to hash.
struct Leaves : Tile {
  struct {
    Digest leaves[4];
    Pair gap;
  } fours[TILE];
};

template <u32 CARDS> __global__ void __launch_bounds__(TILE, 2) toLeaves(const Job job) {
  extern __shared__ Leaves held[];
  const u32 t = threadIdx.x, g = t / 16, tiles = job.count / CARDS * 256;
  auto spanOf = [&](u32 tile) { return tile / 256 * CARDS + job.card; };
  u64 x[16];
  auto fetch = [&](u32 tile, u32 group) {
    const u64 *from = (u64 *)job.share<CARDS>(group == 2 ? GROUPS : group, group % 2 == 0, spanOf(tile), g % CARDS) + (tile % 256 * TILE + g) / CARDS * 16 + t % 16;
#pragma unroll
    for (int i = 0; i < 16; i++) asm volatile("ld.global.L1::no_allocate.u64 %0, [%1];" : "=l"(x[i]) : "l"(from + 256 / CARDS * i));
  };
  fetch(blockIdx.x, 0);
#pragma unroll 1
  for (u32 tile = blockIdx.x, waiting = 0; tile < tiles; tile += gridDim.x, waiting = (waiting + 1) % 4) {
    const Pair w = job.points.heap((job.first + spanOf(tile)) * 256 + tile % 256, t);
    __syncthreads();
    held->heap[t] = w;
    Blake hash;
#pragma unroll 1
    for (int group = 0; group < GROUPS; group++) {
      const bool last = group == GROUPS - 1;
      held->transform(x);
      fetch(last ? min(tile + gridDim.x, tiles - 1) : tile, last ? 0 : group + 1);  // arrives during the hash
      __syncwarp();
      hash = absorbed(held->values[t], hash, group, last);
    }
    held->fours[64 * waiting + t / 4].leaves[t % 4] = hash.digest();
    if (waiting < 3 && tile + gridDim.x < tiles) continue;
    __syncthreads();
    if (t / 64 <= waiting) job.fours[(job.first / CARDS * 256 + tile - (waiting - t / 64) * gridDim.x) * 64 + t % 64] = absorbed(held->fours + t).digest();
  }
}

template <u32 CARDS = MAX_CARDS> Step prepareLeaves(Card &c, const Job &job) {
  if constexpr (CARDS > 1) {
    if (c.cards < CARDS) return prepareLeaves<CARDS / 2>(c, job);
  }
  CUDA(cudaFuncSetAttribute(toLeaves<CARDS>, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Leaves)));
  return [=, &c] {
    const u32 runs = ceilDiv(job.count, 256), own = job.count / CARDS;
    c.barrier();
    toSpans<CARDS><<<SPAN / CARDS * GROUPS * runs, 128, 0, c.stream>>>(job, runs);
    c.barrier();
    toTiles<CARDS><<<dim3(8 * GROUPS * CARDS, TILE / CARDS / 8, own), 128, 0, c.stream>>>(job);
    c.barrier();
    toLeaves<CARDS><<<std::min<u32>(2 * c.sms, 256 * own), TILE, sizeof(Leaves), c.stream>>>(job);
  };
}

ON_CARD Digest parent(const Digest *two, int level, u32 i, u32 n) { return 2 * i + 1 << level - 1 < n ? hashNode(two[0], two[1]) : two[0]; }

__global__ void __launch_bounds__(128) climb(Nodes nodes, u32 card, int level, const Digest *in, Digest *out) {
  const u32 i = blockIdx.x * 128 + threadIdx.x, each = SPAN >> level, span = i >> 16 - level;
  if (span < nodes.spans) out[i] = parent(in + 2 * i, level, i + (span * (nodes.cards - 1) + card) * each, nodes.n);
}

__global__ void __launch_bounds__(256) climbCrown(const Nodes nodes) {
  for (u32 i = threadIdx.x; i < nodes.width; i += 256) nodes.crown[nodes.width + i] = i * SPAN < nodes.n ? nodes.ofSpan(16, i) : Digest{};
  for (u32 width = nodes.width / 2, level = 17; width; width /= 2, level++) {
    __syncthreads();
    for (u32 i = threadIdx.x; i < width; i += 256) nodes.crown[width + i] = parent(nodes.crown + 2 * (width + i), level, i, nodes.n);
  }
}

// Adds this card's part of the answers, but for the factor X_card. A warp takes a page.
template <int M> __global__ void __launch_bounds__(256, 2) answer(Message message, const Bases bases, u32 cards, Ext *out) {
  __shared__ Ext weights[5][64][M], totals[M][ROWS];  // for each six bits of a column's number
  const u32 t = threadIdx.x;
  for (u32 i = t; i < 5 * 64 * M; i += 256) weights[i / M / 64][i / M % 64][i % M] = bases.of[i % M][i / M % 64 * cards << i / M / 64 * 6];
  for (u32 i = t; i < M * ROWS; i += 256) totals[i / ROWS][i % ROWS] = {};
  __syncthreads();
  for (u32 page = 8 * blockIdx.x + t / 32; page < message.len / PAGE; page += 8 * gridDim.x) {
    const u64 found = message.find(page);
    if (!found) continue;
    const Pair *from = message.at(found) + t % 32;
    const u32 step = found >> 40;
    Sum sums[2][M][WORDS];
#pragma unroll 1
    for (int first = 0; first < PAGE; first += 4) {
      const Pair x[] = {from[step * first], from[step * (first + 1)], from[step * (first + 2)], from[step * (first + 3)]};
#pragma unroll
      for (int i = 0; i < 4 * M; i++) {
        const Ext w = weights[0][first + i / M][i % M];
#pragma unroll
        for (int h = 0; h < WORDS; h++) sums[0][i % M][h].add(x[i / M].a, w.w[h]), sums[1][i % M][h].add(x[i / M].b, w.w[h]);
      }
    }
#pragma unroll
    for (int s = 0; s < M; s++) {
      Ext w = weights[1][page % 64][s];
      for (u32 rest = page / 64, i = 2; rest; rest /= 64) w = w * weights[i++][rest % 64][s];
#pragma unroll
      for (int r = 0; r < 2; r++) {
        const Ext part = w * Ext{sums[r][s][0].value(), sums[r][s][1].value()};
        addInShared(totals[s][t % 32 * 2 + r].w[0], part.w[0]), addInShared(totals[s][t % 32 * 2 + r].w[1], part.w[1]);
      }
    }
  }
  __syncthreads();
  for (u32 i = t; i < M * ROWS * WORDS; i += 256) addAtomically(out[i / WORDS].w[i % WORDS], totals[0][i / WORDS].w[i % WORDS]);
}

}  // namespace

Exts extsAt(const Card &c, const Json &where) {
  REQUIRE(c.buffer(where).kind == Buffer::Ext);
  return {c.at<u64>(where), c.buffer(where).n};
}

Exts phiOf(const Card &c, const Json &j) { return given("check") ? extsAt(c, j["phi"]) : Exts{}; }

Points pointsOf(Card &c) {
  Points &points = c.state<Points>();
  if (points.table) return points;
  u64 beta[29];
  beta[28] = 0xb0f502e4cd60039a;
  for (int l = 28; l; l--) beta[l - 1] = times(beta[l], beta[l] ^ 1);
  std::vector<Pair> table(2 * Points::HALF);
  for (u32 i = 0; i < table.size(); i++)
    if (i % Points::HALF) table[i] = factor(table[i & i - 1].a ^ beta[1 + __builtin_ctz(i) + i / Points::HALF * 14]);
  return points = {c.constant(table)};
}

Step prepareSecretBytes(Card &c, void *out, i64 bytes, const std::string &key, u64 label, u64 card) {
  return [=, &c, n = ceilDiv(bytes, sizeof(Blake))] { secretBlocks<<<n / 128 + 1, 128, 0, c.stream>>>(c.secrets(key, label, card), (Blake *)out, n); };
}

std::pair<Message, Step> prepareMessage(Card &c, const Json &j) {
  i64 count = j["tails"].num() / PAGE;
  u32 *tail = c.scratch<u32>(count * PAGE_WORDS), *arena = (u32 *)c.arenas[c.id];
  std::vector<Step> fills{prepareSecretBytes(c, tail, count * PAGE_WORDS * sizeof(u32), "proof", j["label"].num(), c.id)};
  drawnOnCard(c, tail, count * PAGE_WORDS * sizeof(u32), j["label"].num());
  std::vector<Piece> pieces{{tail, nullptr, count * PAGE_WORDS, 0, count}};
  REQUIRE(j["tails"].num() % PAGE == 0 && j["len"].num() % PAGE == 0);
  const Islands islands(j);
  std::vector<Region> regions;
  i64 shortFirst = INT64_MAX, shortEnd = 0;  // in pairs
  for (size_t k = 0, tables = j["pieces"].items.size() - islands.count / 2; const Json &name : j["pieces"]) {
    const Block &b = (const Block &)c.buffer(name);
    REQUIRE(b.kind == Buffer::Planes || b.kind == Buffer::Ext || b.kind == Buffer::G127);
    if (!j.has("islands")) {
      const i64 size = b.whole * b.digits * b.entryBytes() / 4, pages = ceilDiv(size, PAGE_WORDS);
      pieces.push_back({c.at<u32>(name), c.scratch<u32>(PAGE_WORDS), b.kind == Buffer::Planes && !b.units ? b.n : size, count, pages});
#ifdef CHAIN
      if (b.units) pieces.back().runs = Runs32(c, b, PAGE_WORDS / 4), pieces.back().ones = b.units->live() * pieces.back().runs.size, fills.push_back(fillOnes(c, b));
#endif
      count += pages;
    } else if (k >= tables) {
      const auto at = j["islands"].items[k - tables]["at"].nums();
      for (int h = 0; h < WORDS; h++) pieces.push_back({c.at<u32>(name) + 2 * h * b.n, c.scratch<u32>(PAGE_WORDS), 2 * b.n, at[h] / PAGE, ceilDiv(2 * b.n, PAGE_WORDS)});
    }
    k++;
  }
  for (const Json &sizes : j["cuts"]) {
    const auto x = sizes.nums();
    const Json &name = j["pieces"].items.at(x[0]);
    const Cut cut(x[1], x[2], x[3], x[4], x[5], std::span(x).subspan(6));
    const Block &b = (const Block &)c.buffer(name);
    const i64 n = b.whole * b.entryBytes() / 4, held = b.kind == Buffer::Planes && !b.units ? b.n : n;
    REQUIRE(n % (2l * cut.S * cut.A) == 0);
#ifdef CHAIN
    const Runs32 runs(c, b, 16 / b.entryBytes());
    REQUIRE(!b.units || (cut.S == ROWS && runs.size % (32 * PAGE) == 0 && (cut.A % PAGE == 0 || n == 2l * ROWS * cut.A)));  // A page lies in one run.
    if (b.units) fills.push_back(fillOnes(c, b));
#endif
    for (u32 i = 0; i <= cut.most; i++)
      if (const i64 pairs = n / (2l * cut.S * cut.A) * cut.slices() * cut.blocks(i) << i + cut.bits - 1) {
        const i64 first = cut.at[i] / 2, plain = cut.bits == 6 && 1 << i >= PAGE ? pairs - 32 * PAGE : 0;
        const bool whole = 1 << i + cut.bits >= PAGE * ROWS;
        REQUIRE(islands.past((first + pairs - 1) / 32) < j["len"].num());
        if (!whole) shortFirst = std::min(shortFirst, first), shortEnd = std::max(shortEnd, first + pairs);
        regions.push_back({c.at<Pair>(name), whole ? c.scratch<Pair>(pairs - plain) : nullptr, ceilDiv(held, 4), plain, pairs, cut, i, whole});
#ifdef CHAIN
        if (b.units) regions.back().runs = runs, regions.back().live = b.units->live();
#endif
      }
  }
  const i64 shortPairs = shortEnd ? roundUp(shortEnd - shortFirst, 32 * PAGE) : 0;
  Pair *copies = c.scratch<Pair>(shortPairs);
  for (Region &region : regions)
    if (!region.copies) region.copies = copies + (region.cut.at[region.size] / 2 - shortFirst);
  REQUIRE(j.has("islands") ? !shortEnd || shortFirst % (32 * PAGE) == 0 : count * PAGE == j["len"].num());
  count = j["len"].num() / PAGE;
  u64 *pages = c.scratch<u64>(count);
  return {{(Pair *)arena, pages, u32(count * PAGE)}, [=, &c, list = c.constant(pieces), blocks = dim3(PAGE_WORDS / 512, pieces.size()), sliced = c.constant(regions), many = regions.size(), gaps = j.has("islands")] {
            for (const Step &fill : fills) fill();
            if (gaps) CUDA(cudaMemsetAsync(pages, 0, count * sizeof(u64), c.stream));
            listPages<<<blocks, 512, 0, c.stream>>>(list, arena, pages);
            if (shortPairs) CUDA(cudaMemsetAsync(copies, 0, shortPairs * sizeof(Pair), c.stream));
            if (many) listCuts<<<dim3(c.sms, many), 256, 0, c.stream>>>(sliced, (Pair *)arena, pages, islands);
          }};
}

INSTRUCTION(bitcommit) {
  const auto [message, lay] = prepareMessage(c, j);
  const i64 n = j["n"].num(), own = ceilDiv(n, SPAN * c.cards), spans = own * c.cards, width = 1 << ceilLog2(spans);
  const i64 atOnce = std::min<i64>(j["block"].num(1 << 29) / SPAN * std::stoi(c.option("binary-runs", "1")), spans);
  REQUIRE(n % TILE == 0 && n <= 1 << 29 && n > (i64)message.len * c.cards && atOnce > 0 && (atOnce == spans || atOnce % 256 == 0));
  Digest *kept = (Digest *)c.hold(j["tree"], (512 * own + 2 * width) * sizeof(Digest)), *dropped = c.scratch<Digest>(own * SPAN / 2);
  auto level = [=](int l) { return (l < 8 ? dropped : kept) + (own * SPAN >> l); };
  Root &root = c.attached<Root>(j["tree"]);
  root.nodes = {c.peers(kept), kept + 512 * own, (u32)n, (u32)c.cards, (u32)own, (u32)width};

  Job job{.message = message, .points = pointsOf(c), .fours = level(2), .card = (u32)c.id};
  for (Pair *&room : job.rooms) room = (Pair *)c.scratchApart(atOnce * SPAN / c.cards * 128);
  for (int k = 0; k < c.cards; k++) job.toPeer[k] = (Pair *)c.arenas[k] - (Pair *)c.arenas[c.id];
  std::vector<Step> steps{lay};
  const u32 part = 256 * SPAN / PAGE / c.cards;
  if (const std::string from = c.option("long-roots"); (job.summed = spans > 256 && from != "" && 512e-9 * message.len >= std::stod(from))) {
    std::vector<u64> pages;
    for (i64 run = 0; run < 8 && 256 * run < spans; run++) {
      const i64 first = (Pair *)c.scratchApart(4ul * part * PAGE_WORDS) - message.arena;
      for (u32 i = 0; i < part; i++) pages.push_back(Message::entry(first + i * (PAGE_WORDS / 4)));
    }
    job.message = {message.arena, c.constant(pages), u32(PAGE * pages.size())};
  }
  for (constexpr i64 EIGHT = 8 * 256; job.first < spans; job.first += job.count) {
    if (job.summed && job.first % EIGHT == 0)
      steps.push_back([=, &c, in = message] { toRuns<<<part, 256, 0, c.stream>>>(in, job.message, job.points, job.first / EIGHT, part); });
    job.count = std::min({atOnce, spans - job.first, EIGHT - job.first % EIGHT}), steps.push_back(prepareLeaves(c, job));
  }
  job.message = message;
  const int m = j["points"].num();
  REQUIRE(m >= 3 && m <= MOST_POINTS);
  Ext *answers = c.scratch<Ext>(m * ROWS);

  return [=, &c, &root] {
    for (const Step &step : steps) step();
    CUDA(cudaMemsetAsync(answers, 0, m * ROWS * sizeof(Ext), c.stream));
    for (int l = 3; l <= 16; l++) climb<<<ceilDiv(own * SPAN >> l, 128), 128, 0, c.stream>>>(root.nodes, c.id, l, level(l - 1), level(l));
    c.barrier();
    climbCrown<<<1, 256, 0, c.stream>>>(root.nodes);
    const Digest top = *(const Digest *)c.fetch(root.nodes.crown + 1, sizeof(Digest), false);
    c.write(&top, sizeof top), c.transcript.root(octets(top));
    c.work(0);

    std::vector<Basis> all;
    root.z.clear(), root.answers.assign(m * ROWS, Ext{});
    for (int s = 0; s < m; s++) all.emplace_back(root.z.emplace_back(coinOf(c.coins().string(s))));
    for (int first = 0, some; first < m; first += some) {
      Bases bases{};
      std::copy_n(&all[first], some = m <= 5 || first ? m - first : m / 2, bases.of);
      (some == 3 ? answer<3> : some == 4 ? answer<4> : answer<5>)<<<std::min<i64>(2 * c.sms, ceilDiv(job.message.len, 8 * PAGE)), 256, 0, c.stream>>>(job.message, bases, c.cards, answers + first * ROWS);
    }
    const Ext *parts = (const Ext *)c.fetch(answers, m * ROWS * sizeof(Ext), true);
    for (int k = 0; k < c.cards; k++)
      for (int i = 0; i < m * ROWS; i++) root.answers[i] += all[i / ROWS][k] * *parts++;
    c.send(root.answers.data(), m * ROWS * sizeof(Ext));
  };
}

}  // namespace binary
