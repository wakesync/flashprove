// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// exponents, foldcommit, foldopen, foldweigh and bitfold's term on folded trees (spec/LONG.md, section 1).
//
// Row j is f(x^j Y). It changes to the basis X_i by XORs, and the transform of binary roots then takes it to a card's own run of
// leaves. Rows go four at a time through the first two passes, so that they stay in the cache.
// Basis and transform: cf. Lin, Chung and Han, and Cantor. The code: cf. Guruswami and Rudra (CREDITS.md).
//
#include "binary.h"
#include "runtime.h"

namespace binary {
namespace {

constexpr int FOLD = 16, SKIP = 352, TAIL = 384, OUTSIDE = 7, FOURS = 4, KEPT = 8, LOW = 3;
constexpr u64 BETA_31 = 0xb66864e6ec14b4d2;

struct Folded {
  std::vector<Digest> crown;  // a heap over the cards' nodes
  Ext z[OUTSIDE], answers[OUTSIDE], alpha;
  std::shared_ptr<std::vector<std::pair<Ext, Ext>>> drawn;  // the opening's points and their etas; the last etas are the z's
  const u64 *leaves;                                        // in the proof
};

// Entry e stands for number first + step x e. Divides by s^(2^l) for l < LEVELS, where that moves 2^l entries down from bit + l.
template <int LEVELS, int N> ON_CARD void expand(u64 (&x)[N], u32 first, u32 step, int bit) {
#pragma unroll
  for (int k = 0; k < LEVELS * N; k++) {
    const int l = LEVELS - 1 - k / N, e = N - 1 - k % N;
    if (e >= 1 << l) x[e - (1 << l)] ^= (first + step * e) >> bit + l & 1 ? x[e] : 0;
  }
}

// From powers to the X_i, on 16 entries.
ON_CARD void changeBasis(u64 (&x)[16]) {
#pragma unroll
  for (int k = 0; k < 64; k++) {
    const int bit = k < 32 ? 8 >> k / 16 : k < 48 ? 8 : 2, step = k < 32 ? 6 >> k / 16 : bit / 2, i = 15 - k % 16;
    if (i & bit) x[i - step] ^= x[i];
  }
}

template <int LEVELS> ON_CARD void topLevels(u64 (&x)[16], const Pair *heap) {
#pragma unroll
  for (int level = 0; level < LEVELS; level++) {
#pragma unroll
    for (int k = 0, half = (1 << LEVELS - 1) >> level; k < 1 << LEVELS - 1; k++) {
      const int run = k / half, i = 2 * half * run + k % half;
      butterfly(x[i], x[i + half], heap[(1 << level) + run]);
    }
  }
}

struct Job {
  Peers<const Pair> tails, tables;
  u32 cards, count, length, top;  // length in words; a run has 2^(16 + top) leaves
  Pair *message;
  const u64 *powers;  // x^(i j), x^(256 i j) and x^(65,535 j)
  u64 *rows, *code;   // [number][4] and [four][own leaf][4]
  const Pair *heaps;  // for each own run, the factors of all levels but the last eight
  Points points;
  Pair shifts[20];  // s_l(beta_31)
  u32 firstTile, tiles;

  HD u32 firstRun() const { return firstTile >> 8 + top; }
  HD u32 runs() const { return tiles ? (firstTile + tiles - 1 >> 8 + top) + 1 - firstRun() : 0; }
};
constexpr int HIGH_POWERS = 256 * FOLD, STEPS = HIGH_POWERS + 258 * FOLD;

__global__ void gatherMessage(const Job job) {
  const u32 i = blockIdx.x * blockDim.x + threadIdx.x, skip = SKIP / 2 / job.cards, pad = (TAIL - SKIP) / 2 / job.cards, e = i - SKIP / 2, j = i - TAIL / 2;
  if (i >= job.length / 2) return;
  const u64 *from = (const u64 *)(i < SKIP / 2 ? job.tails.p[i / skip] + i % skip : i < TAIL / 2 ? job.tails.p[e / pad] + skip + e % pad : job.tables.p[j / job.count] + j % job.count);
  job.message[i] = {__ldcv(from), __ldcv(from + 1)};
}

// A block takes the numbers r + 255 e.
constexpr int TEAMS = 136;
template <int TOP> __global__ void __launch_bounds__(4 * TEAMS, 2) toRows(const Job job, int four) {
  extern __shared__ u64 held[];
  constexpr u32 size = 65536 << TOP, N = (1 << TOP) + 1;
  const u32 r = blockIdx.x, word = threadIdx.x % 4, j = 4 * (four + blockIdx.y) + word;
  u64 *rows = job.rows + blockIdx.y * 4 * size;
  auto at = [&](u32 e) -> u64 & { return held[4 * (e + e / 16) + word]; };
  const Pair step = factor(job.powers[STEPS + j]);
  for (u32 u = threadIdx.x / 4; u < 257; u += TEAMS) {
    const u32 first = r + 255 * u;
    u64 x[N], power = times(job.powers[first % 256 * FOLD + j], job.powers[HIGH_POWERS + first / 256 * FOLD + j]);
#pragma unroll
    for (int e = 0; e < N; e++) x[e] = first + 65535 * e < job.length ? ((const u64 *)job.message)[first + 65535 * e] : 0;
#pragma unroll
    for (int e = 0; e < N; e++) x[e] = times(x[e], power), power = timesPlus(power, step, 0);
    expand<TOP>(x, first, 65535, 16);
#pragma unroll
    for (int e = 0; e < N; e++)
      if (first + 65535 * e < size) at(u + 257 * e) = x[e];
  }
  u64 x[17];
  __syncthreads();
  for (u32 u = threadIdx.x / 4; u < size >> 12; u += TEAMS) {
    const u32 e0 = (u / 16 * 65536 + 254 - r) / 255 + u % 16, first = r + 255 * e0;
#pragma unroll
    for (int e = 0; e < 17; e++) x[e] = first + 4080 * e >> 16 == u / 16 ? at(e0 + 16 * e) : 0;
    expand<4>(x, first, 4080, 12);
#pragma unroll
    for (int e = 0; e < 17; e++)
      if (first + 4080 * e >> 16 == u / 16) at(e0 + 16 * e) = x[e];
  }
  __syncthreads();
  for (u32 u = threadIdx.x / 4; u < size >> 12; u += TEAMS) {
    const u32 e0 = (u * 4096 + 254 - r) / 255, first = r + 255 * e0;
#pragma unroll
    for (int e = 0; e < 17; e++) x[e] = first + 255 * e >> 12 == u ? at(e0 + e) : 0;
    expand<4>(x, first, 255, 8);
#pragma unroll
    for (int e = 0; e < 17; e++)
      if (first + 255 * e >> 12 == u) rows[4 * (first + 255 * e) + word] = x[e];
  }
}

// Brings 256 entries, which lie so many words apart, and divides by s_4.
//
ON_CARD void bring(const u64 *from, u32 apart, u32 r, auto put) {
  u64 x[18];
#pragma unroll
  for (int e = 0; e < 18; e++) x[e] = e < 17 || !r ? from[(r + 15 * e) * apart] : 0;
  expand<4>(x, r, 15, 4);
#pragma unroll
  for (int e = 0; e < 18; e++)
    if (e < 17 || !r) put(r + 15 * e, x[e]);
}

// A block takes the numbers with equal low bytes, for one run of leaves. With DRAWS it makes only the tiles of some draws,
// and "heaps" has the basis at their first points.
template <int TOP, bool DRAWS> __global__ void __launch_bounds__(512, 2) toTiles(const Job job, int four) {
  extern __shared__ u64 held[];
  constexpr u32 N = 256 << TOP;
  const u32 word = threadIdx.x % 4, run = job.firstRun() + blockIdx.y;
  const Pair *heap = job.heaps + blockIdx.y * N;
  auto at = [&](u32 h) -> u64 & { return held[4 * (h + h / 16) + word]; };
  for (u32 u = threadIdx.x / 4; u < 15 << TOP; u += 128)
    bring(job.rows + 4 * ((blockIdx.z * N + u / 15 * 256) * 256 + blockIdx.x) + word, 1024, u % 15, [&](u32 h, u64 y) { at(u / 15 * 256 + h) = y; });
  u64 x[16] = {};
  if constexpr (TOP > 0) {
    __syncthreads();
    for (u32 u = threadIdx.x / 4; u < 256; u += 128) {
#pragma unroll
      for (int i = 0; i < 16; i++) x[i] = i < 1 << TOP ? at(u + 256 * i) : 0;
      changeBasis(x);
      if constexpr (!DRAWS) topLevels<TOP>(x, heap);
#pragma unroll
      for (int i = 0; i < 1 << TOP; i++) at(u + 256 * i) = x[i];
    }
  }
  __syncthreads();
  for (u32 u = threadIdx.x / 4; u < N / 16; u += 128) {
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = at(u / 16 * 256 + u % 16 + 16 * i);
    changeBasis(x);
    if constexpr (!DRAWS) fourLevels(x, heap, (1 << TOP) + u / 16);
#pragma unroll
    for (int i = 0; i < 16; i++) at(u / 16 * 256 + u % 16 + 16 * i) = x[i];
  }
  __syncthreads();
  for (u32 u = threadIdx.x / 4; u < N / 16; u += 128) {
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = at(16 * u + i);
    changeBasis(x);
    if constexpr (!DRAWS) fourLevels(x, heap, N / 16 + u);
#pragma unroll
    for (int i = 0; i < 16; i++) {
      if constexpr (DRAWS) {
        at(16 * u + i) = x[i];
      } else {
        if (u32 tile = run * N + 16 * u + i - job.firstTile; tile < job.tiles) job.code[((i64(four + blockIdx.z) * job.tiles + tile) * TILE + blockIdx.x) * 4 + word] = x[i];
      }
    }
  }
  if constexpr (DRAWS) {
    __syncthreads();
    for (u32 draw = threadIdx.x / 32; draw < job.tiles; draw += 16) {
      Sum sum;
#pragma unroll 8
      for (u32 h = threadIdx.x % 32 / 4; h < N; h += 8) sum.add(at(h), ((const u64 *)job.heaps)[draw * N + h]);
      u64 total = sum.value();
      for (int across = 4; across < 32; across *= 2) total ^= __shfl_xor_sync(~0u, total, across);
      if (threadIdx.x % 32 < 4) job.code[((i64(four + blockIdx.z) * job.tiles + draw) * TILE + blockIdx.x) * 4 + word] = total;
    }
  }
}

// Thread i gets the digest of the tile's leaf i, whose values stay in the tile.
ON_CARD Digest finishTile(const Job &job, Tile &tile, u32 own, u32 number) {
  const u32 t = threadIdx.x, g = t / 16, r = t % 16;
  if (g < 15) bring(job.code + (i64(r / 4) * job.tiles + own) * TILE * 4 + r % 4, 4, g, [&](u32 i, u64 y) { tile.values[i][r] = y; });
  const Pair w = job.points.heap(number, t), shift = job.shifts[__clz(t | 1) - 24];
  tile.heap[t] = {w.a ^ shift.a, w.b ^ shift.b};
  u64 x[16];
#pragma unroll
  for (int stage = 0; stage < 2; stage++) {
    __syncthreads();
#pragma unroll
    for (int i = 0; i < 16; i++) x[i] = tile.values[stage ? 16 * g + i : 16 * i + g][r];
    changeBasis(x), fourLevels(x, tile.heap, stage ? 16 + g : 1);
#pragma unroll
    for (int i = 0; i < 16; i++) tile.values[stage ? 16 * g + i : 16 * i + g][r] = x[i];
  }
  __syncwarp();
  return absorbed(tile.values[t]).digest();
}

// Climbs from a heap's 2 x width nodes, for so many levels.
ON_CARD void climbIn(Digest *heap, u32 width, int levels, auto made) {
#pragma unroll 1
  for (const u32 t = threadIdx.x; levels--; width /= 2) {
    __syncthreads();
    if (t < width) made(width, heap[width + t] = hashNode(heap[2 * (width + t)], heap[2 * (width + t) + 1]));
  }
}

__global__ void __launch_bounds__(TILE, 3) toLeaves(const Job job, Digest *low) {
  __shared__ Tile tile;
  const Digest leaf = finishTile(job, tile, blockIdx.x, job.firstTile + blockIdx.x);
  Digest *heap = (Digest *)tile.values;
  __syncthreads();
  heap[TILE + threadIdx.x] = leaf;
  climbIn(heap, TILE / 2, LOW, [&](u32 width, Digest d) {
    if (width == TILE >> LOW) low[blockIdx.x * width + threadIdx.x] = d;
  });
}

// The card's nodes form a heap, of which the levels from KEPT on are kept. A block climbs from 2 x width of so many nodes.
__global__ void __launch_bounds__(256) climb(const Digest *in, u32 nodes, u32 width, Digest *kept, u32 tiles) {
  __shared__ Digest heap[1024];
  for (u32 i = threadIdx.x; i < 2 * width; i += 256) heap[2 * width + i] = in[blockIdx.x * 2 * width + i];
  climbIn(heap, width, 32 - __clz(width), [&](u32 now, Digest d) {
    if (u32 all = now * gridDim.x; all <= tiles) kept[all + blockIdx.x * now + threadIdx.x] = d;
  });
}

ON_CARD Ext powerOf(const Ext *squares, u32 e) {
  Ext x{1};
  for (int b = 0; e; b++, e /= 2)
    if (e % 2) x = x * squares[b];
  return x;
}

struct Squares {
  Ext of[OUTSIDE][21];
};

// Each card adds up an equal share of the message. A thread takes 16 words.
__global__ void __launch_bounds__(128) answer(const Job job, const Squares squares, u32 first, u32 end, Ext *out) {
  __shared__ Ext square[21], low[16];
  if (threadIdx.x < 21) square[threadIdx.x] = squares.of[blockIdx.y][threadIdx.x];
  __syncthreads();
  if (threadIdx.x < 16) low[threadIdx.x] = powerOf(square, threadIdx.x);
  __syncthreads();
  const u32 run = first + blockIdx.x * 128 + threadIdx.x;
  Sum sums[WORDS];
#pragma unroll
  for (int i = 0; i < 16; i++) {
    const u64 x = run < end && 16 * run + i < job.length ? ((const u64 *)job.message)[16 * run + i] : 0;
    for (int h = 0; h < WORDS; h++) sums[h].add(x, low[i].w[h]);
  }
  const Ext part = powerOf(square + 4, run) * Ext{sums[0].value(), sums[1].value()};
  for (int h = 0; h < WORDS; h++)
    if (u64 total = warpTotal(part.w[h]); threadIdx.x % 32 == 0) addAtomically(out[blockIdx.y].w[h], total);
}

// Where a draw's bytes go, counted in words from its tree's first.
struct Draw {
  u32 leaf, place;
  int siblings[32];  // by level, or -1
};

// X_(256 h) at the first point of a draw's tile.
__global__ void weighDraws(const Job job, const Draw *draws, u64 *out) {
  const u32 h = blockIdx.x * blockDim.x + threadIdx.x, tile = draws[blockIdx.y].leaf / TILE;
  u64 x = 1;
  for (int l = 0; h >> l; l++)
    if (const Pair w = job.points.even(tile >> l + 1); h >> l & 1) x = times(x, w.a ^ (tile >> l & 1) ^ job.shifts[8 + l].a);
  out[blockIdx.y * gridDim.x * blockDim.x + h] = x;
}

// The leaf, and its siblings within the tile.
__global__ void __launch_bounds__(TILE) writeLeaves(const Job job, const Draw *draws, u64 *proof) {
  __shared__ Tile tile;
  const Draw &draw = draws[blockIdx.x];
  const u32 t = threadIdx.x, within = draw.leaf % TILE;
  const Digest leaf = finishTile(job, tile, blockIdx.x, draw.leaf / TILE);
  Digest *heap = (Digest *)tile.values;
  __syncthreads();
  if (t < FOLD) proof[draw.place + t] = tile.values[within][t];
  __syncthreads();
  heap[TILE + t] = leaf;
  climbIn(heap, TILE / 2, KEPT - 1, [](u32, Digest) {});
  __syncthreads();
  if (u32 l = t / 4; l < KEPT && draw.siblings[l] >= 0) proof[draw.siblings[l] + t % 4] = heap[TILE + within >> l ^ 1].w[t % 4];
}

// The siblings among a card's kept nodes. It has so many leaves, from the first on.
__global__ void __launch_bounds__(128) writeKept(const Draw *draws, const Digest *const *kept, u32 first, u32 leaves, u64 *proof, u32 words) {
  const Draw &draw = draws[blockIdx.x];
  const u32 l = threadIdx.x / 4, own = draw.leaf - first;
  if (own < leaves && l >= KEPT && draw.siblings[l] >= 0) proof[i64(blockIdx.y) * words + draw.siblings[l] + threadIdx.x % 4] = kept[blockIdx.y][leaves + own >> l ^ 1].w[threadIdx.x % 4];
}

__global__ void exponentsKernel(Stream strings, Fe *out, i64 n) {
  const i64 i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= n) return;
  // 2^127 is 2 modulo 2^127 - 2.
  const Digest x = strings.string(i);
  const u128 M = ((u128)1 << 127) - 2;
  auto add = [=](u128 a, u128 b) { return a + b >= M ? a + b - M : a + b; };
  auto small = [&](u64 lo, u64 hi) { return add(wide({lo, hi << 1 >> 1}), 2 * (hi >> 63)); };
  const u128 high = small(x.w[2], x.w[3]), twice = add(high, high), t = 1 + add(small(x.w[0], x.w[1]), add(twice, twice));
  out[2 * i] = Fe{u64(t)}, out[2 * i + 1] = Fe{u64(t >> 64)};
}

u64 pointOf(u64 i) {
  u64 sum = 0;
  for (u64 l = 32, beta = BETA_31; l--; beta = times(beta, beta ^ 1)) sum ^= i >> l & 1 ? beta : 0;
  return sum;
}

int partsOf(const Card &c, i64 n) { return std::min<i64>(c.cards, n / TILE); }

struct Powers {
  const u64 *table = nullptr;

  const u64 *of(Card &c) {
    if (table) return table;
    std::vector<u64> powers(STEPS + FOLD, 1);
    for (int j = 0; j < FOLD; j++) {
      for (int i = 1; i < 256; i++) powers[i * FOLD + j] = times(powers[(i - 1) * FOLD + j], 1ull << j);
      const u64 step = times(powers[255 * FOLD + j], 1ull << j);
      for (int i = 1; i < 258; i++) powers[HIGH_POWERS + i * FOLD + j] = times(powers[HIGH_POWERS + (i - 1) * FOLD + j], step);
      powers[STEPS + j] = times(powers[255 * FOLD + j], powers[HIGH_POWERS + 255 * FOLD + j]);
    }
    return table = c.constant(powers);
  }
};

// All but the message's place. The step makes the card's tiles, or those of so many draws, but for their last eight levels.
struct Coder {
  Job job{};
  void (*first)(Job, int), (*second)(Job, int);
  int room, together;  // fours of rows

  Coder(Card &c, i64 n, i64 count, int draws = 0) {
    job.cards = c.cards, job.count = count, job.length = TAIL + 2 * c.cards * count, job.top = std::max(ceilLog2(job.length), 16) - 16;
    REQUIRE(n >= TILE && !(n & n - 1) && n <= 1 << 29 && job.top <= 4);
    const i64 size = 65536 << job.top, most = draws ? draws : n / TILE / partsOf(c, n);
    job.tiles = draws || c.id < partsOf(c, n) ? most : 0, job.firstTile = draws ? 0 : c.id * most, job.points = pointsOf(c);
    job.message = c.scratch<Pair>(job.length / 2), together = std::clamp(std::stoi(c.option("fours", "16")) >> job.top, 1, FOURS), job.rows = c.scratch<u64>(4 * size * together), job.code = c.scratch<u64>(most * TILE * FOLD);
    for (int l = 0; l < 20; l++) job.shifts[l] = factor(pointOf(1u << 31 >> l));
    job.powers = c.state<Powers>().of(c);
    auto &known = c.state<std::map<std::pair<i64, u32>, const Pair *>>()[{n, job.top}];
    if (!known && !draws) {
      std::vector<Pair> heaps(job.runs() * size / TILE + 1);
      for (u32 i = 0; i + 1 < heaps.size(); i++)
        if (u32 node = i % (size / TILE), depth = 31 - __builtin_clz(node | 1); node)
          heaps[i] = factor(pointOf(2 * ((((1u << 15 - job.top) + job.firstRun() + i / (size / TILE) - 1) << depth) + node)));
      known = c.constant(heaps);
    }
    job.heaps = draws ? c.scratch<Pair>(draws * size / TILE / 2) : known, room = 34 * (size / 255 + 16);
    second = draws ? std::array{toTiles<0, true>, toTiles<1, true>, toTiles<2, true>, toTiles<3, true>, toTiles<4, true>}[job.top]
                   : std::array{toTiles<0, false>, toTiles<1, false>, toTiles<2, false>, toTiles<3, false>, toTiles<4, false>}[job.top];
    first = std::array{toRows<0>, toRows<1>, toRows<2>, toRows<3>, toRows<4>}[job.top];
    for (auto kernel : {first, second}) CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, room));
  }

  Job of(const Card &c, const Json &message) const {
    Job own = job;
    const View tail = c.view(message["tail"]), in = c.view(message["in"]);
    REQUIRE(tail.b->each && in.b->each && !tail.c && !in.c && tail.o % 2 == 0 && message["count"].num() == job.count);
    return own.tails = c.peers((const Pair *)tail.p), own.tables = c.peers((const Pair *)in.p), own;
  }

  void run(const Card &c, const Job &own) const {
    gatherMessage<<<ceilDiv(own.length / 2, 256), 256, 0, c.stream>>>(own);
    for (int four = 0; four < FOURS && own.tiles; four += together) {
      first<<<dim3(255, together), 4 * TEAMS, room, c.stream>>>(own, four);
      second<<<dim3(TILE, own.runs(), together), 512, room, c.stream>>>(own, four);
    }
  }
};

// A point with its weight on some of a term's trees.
struct Column {
  Ext point, eta;
  u32 trees;
};

struct Term {
  const Column *columns;
  const Ext *alphas;
  const u64 *words;
  u32 count, first, columnCount;  // first: the exponent of this card's first word
  Dense dense;
  Exts folded;
  Columns places;
};
constexpr int BATCH = 16, STRETCH = 1024;

ON_CARD Ext raised(Ext x, u32 e) {
  Ext out{1};
  for (; e; e /= 2, x = x * x)
    if (e % 2) out = out * x;
  return out;
}

__global__ void __launch_bounds__(ROWS) weighColumns(const Term term) {
  const Column column = term.columns[blockIdx.x];
  const u32 r = threadIdx.x;
  const Ext w = column.trees >> r / 2 & 1 ? term.alphas[r / 2] * column.eta : Ext{};
  term.dense.weights.set(blockIdx.x * ROWS + r, r % 2 ? w * column.point : w), term.dense.values.set(blockIdx.x * ROWS + r, {});
}

// A block adds a stretch of the piece's columns under the powers of some points.
__global__ void __launch_bounds__(256) sumColumns(const Term term) {
  __shared__ Ext weights[BATCH][BATCH];
  __shared__ u64 words[BATCH][ROWS];
  const u32 p = threadIdx.x / 16, k = threadIdx.x % 16, number = blockIdx.y * BATCH + p, start = blockIdx.x * STRETCH;
  const Ext point = term.columns[min(number, term.columnCount - 1)].point, step = raised(point, 2 * BATCH);
  Ext w = raised(point, term.first + 2 * (start + k));
  Sum sums[4][WORDS];
#pragma unroll 1
  for (u32 i = start; i < min(start + STRETCH, term.count); i += BATCH, w = w * step) {
    __syncthreads();
    weights[p][k] = w;
    for (int r = k; r < ROWS; r += 16) words[p][r] = i + p < term.count ? term.words[i64(i + p) * ROWS + r] : 0;
    __syncthreads();
#pragma unroll 4
    for (int e = 0; e < BATCH; e++) {
      const Ext y = weights[p][e];
#pragma unroll
      for (int h = 0; h < 8; h++) sums[h / 2][h % 2].add(words[e][k + h / 2 * 16], y.w[h % 2]);
    }
  }
  for (int h = 0; h < 8 && number < term.columnCount; h++)
    addAtomically(term.dense.values.p[h % 2 * term.dense.values.n + number * ROWS + k + h / 2 * 16], sums[h / 2][h % 2].value());
}

// A thread takes one point through a stretch, and a warp adds up.
__global__ void __launch_bounds__(128) spreadColumns(const Term term, const Bound bound) {
  const u32 number = blockIdx.y * 128 + threadIdx.x, start = blockIdx.x * 64;
  const Ext point = term.columns[min(number, term.columnCount - 1)].point, step = point * point;
  Ext w = number < term.columnCount ? raised(point, term.first + 2 * start) * bound[number] : Ext{};
#pragma unroll 1
  for (u32 i = start; i < min(start + 64, term.count); i++, w = w * step) {
    const u64 totals[] = {warpTotal(w.w[0]), warpTotal(w.w[1])};
    if (u32 h = threadIdx.x % 32; h < WORDS) addAtomically(term.folded.p[h * term.folded.n + term.places(i)], h ? totals[1] : totals[0]);
  }
}

}  // namespace

INSTRUCTION(exponents) {
  return [&c, out = c.at<Fe>(j["out"]), n = j["n"].num(), first = j["first"].num()] {
    exponentsKernel<<<n / 32 + 1, 32, 0, c.stream>>>(c.coins(first), out, n);
  };
}

INSTRUCTION(foldcommit) {
  const i64 n = j["n"].num(), parts = partsOf(c, n), most = n / TILE / parts;
  const Coder coder(c, n, j["count"].num());
  const Job job = coder.of(c, j);
  Digest *kept = (Digest *)c.hold(j["tree"], 2 * most * sizeof(Digest)), *low = c.scratch<Digest>(most * TILE >> LOW);
  Ext *answers = c.scratch<Ext>(OUTSIDE);
  Folded &tree = c.attached<Folded>(j["tree"]);

  return [=, &c, &tree] {
    c.barrier();
    coder.run(c, job);
    CUDA(cudaMemsetAsync(answers, 0, OUTSIDE * sizeof(Ext), c.stream));
    if (job.tiles) toLeaves<<<job.tiles, TILE, 0, c.stream>>>(job, low);
    for (u32 nodes = job.tiles * TILE >> LOW, width; nodes > 1; nodes /= 2 * width) {
      width = std::min(nodes / 2, 256u);
      climb<<<nodes / 2 / width, 256, 0, c.stream>>>(nodes > job.tiles ? low : kept + nodes, nodes, width, kept, job.tiles);
    }
    const Digest *tops = (const Digest *)c.fetch(kept + 1, sizeof(Digest), true);
    tree.crown.resize(2 * parts), std::copy_n(tops, parts, &tree.crown[parts]);
    for (int i = parts; --i;) tree.crown[i] = hashNode(tree.crown[2 * i], tree.crown[2 * i + 1]);
    c.write(&tree.crown[1], sizeof(Digest)), c.transcript.root(octets(tree.crown[1]));
    c.work(0);

    Squares squares;
    for (int i = 0; i < OUTSIDE; i++) {
      Ext x = tree.z[i] = coinOf(c.coins().string(i));
      for (Ext &square : squares.of[i]) square = x, x = x * x;
    }
    const u32 share = ceilDiv(job.length, 16 * c.cards);
    answer<<<dim3(ceilDiv(share, 128), OUTSIDE), 128, 0, c.stream>>>(job, squares, std::max<u32>(share * c.id, SKIP / 16), share * (c.id + 1), answers);
    const Ext *sums = (const Ext *)c.fetch(answers, OUTSIDE * sizeof(Ext), true);
    for (int i = 0; i < OUTSIDE * c.cards; i++) tree.answers[i % OUTSIDE] = i < OUTSIDE ? sums[i] : tree.answers[i % OUTSIDE] + sums[i];
    c.send(tree.answers, sizeof tree.answers);
  };
}

static Step weighing(Card &c, const Json &j, std::vector<Folded *> trees, u64 first) {
  REQUIRE(trees.size() && std::ranges::count(trees, trees[0]->drawn, &Folded::drawn) == trees.size());
  return [=, &c, phi = phiOf(c, j)] {
    const Stream strings = c.coins(first);
    auto &drawn = *trees[0]->drawn;
    for (u32 p = 0; p < drawn.size(); p++) drawn[p].second = coinOf(strings.string(p));
    for (u32 i = 0; i < trees.size(); i++) trees[i]->alpha = coinOf(strings.string(drawn.size() + i));
    if (!phi.p) return;
    CUDA(cudaStreamSynchronize(c.stream));
    c.hostBarrier();
    Ext gain{};
    for (const Folded *tree : trees)
      for (u32 p = 0, inside = drawn.size() - OUTSIDE; p < drawn.size(); p++) gain += tree->alpha * drawn[p].second * (p < inside ? Ext{tree->leaves[p]} : tree->answers[p - inside]);
    add(c, phi, gain);
  };
}

INSTRUCTION(foldopen) {
  const u32 n = j["n"].num(), t = j["t"].num(), cell = j["cell"].num(), parts = partsOf(c, n);
  REQUIRE(cell && !(cell & cell - 1) && n % cell == 0 && t && t <= 256 && t <= n / cell && j["trees"].size());
  struct Entry {
    Folded *tree;
    std::shared_ptr<Coder> coder;
    Job job;
  };
  std::vector<Entry> entries;
  std::vector<const Digest *> kept;
  std::map<i64, std::shared_ptr<Coder>> coders;
  const auto drawn = std::make_shared<std::vector<std::pair<Ext, Ext>>>(FOLD * t + OUTSIDE);
  for (const Json &entry : j["trees"]) {
    auto &coder = coders[entry["count"].num()];
    if (!coder) coder = std::make_shared<Coder>(c, n, entry["count"].num(), t);
    entries.push_back({&c.attached<Folded>(entry["tree"]), coder, coder->of(c, entry)}), kept.push_back(c.at<Digest>(entry["tree"]));
    entries.back().tree->drawn = drawn;
  }
  Draw *drawList = c.scratch<Draw>(t);

  std::vector<Folded *> trees;
  for (const Entry &x : entries) trees.push_back(x.tree);
  const Step weigh = j.has("phi") ? weighing(c, j, trees, j["first"].num() + t) : Step();

  return [=, &c, kept = c.constant(kept), first = j["first"].num()] {
    const Stream strings = c.coins(first);
    std::vector<Draw> draws(t);
    std::map<u32, u32> swapped;
    auto entry = [&](u32 i) -> u32 & { return swapped.try_emplace(i, i).first->second; };
    for (u32 q = 0; q < t; q++) {
      const u32 v = strings.below(q, n - q * cell);
      draws[q].leaf = cell * std::exchange(entry(q + v / cell), entry(q)) + v % cell, draws[q].place = FOLD * q;
      std::ranges::fill(draws[q].siblings, -1);
      for (int k = 0; k < FOLD; k++) (*drawn)[FOLD * q + k].first = Ext{times(1ull << k, pointOf((1ull << 31) + draws[q].leaf))};
    }

    // A node's sibling is written by the first draw below the node.
    u32 words = FOLD * t;
    const int crownLevel = ceilLog2(n / parts);
    std::vector<std::pair<u32, u32>> ofCrown;  // node, place
    for (int level = 0; n >> level > 1; level++)
      for (u32 q = 0; q < t; q++) {
        auto below = [&](u32 node) { return std::ranges::find_if(draws, [=](const Draw &d) { return d.leaf >> level == node; }) - draws.begin(); };
        const u32 node = draws[q].leaf >> level;
        if (below(node) != q || below(node ^ 1) != t) continue;
        if (level < crownLevel) draws[q].siblings[level] = words;
        else ofCrown.emplace_back((n >> level) + (node ^ 1), words);
        words += 4;
      }
    c.upload(drawList, draws);
    for (const auto &[count, coder] : coders) weighDraws<<<dim3(1 << coder->job.top, t), 256, 0, c.stream>>>(coder->job, drawList, (u64 *)coder->job.heaps);

    u64 *proof = (u64 *)c.reserve(entries.size() * words * 8);
    REQUIRE((size_t)proof % 8 == 0);
    c.barrier();
    writeKept<<<dim3(t, entries.size()), 128, 0, c.stream>>>(drawList, kept, c.id << crownLevel, 1 << crownLevel, proof, words);
    for (u32 number = 0; number < entries.size(); number++) {
      const auto &[tree, coder, job] = entries[number];
      tree->leaves = proof + number * words;
      if (number % c.cards == c.id) coder->run(c, job), writeLeaves<<<t, TILE, 0, c.stream>>>(job, drawList, proof + number * words);
      for (auto [node, place] : ofCrown)
        if (c.id == 0) memcpy(proof + number * words + place, &tree->crown[node], sizeof(Digest));
    }
    c.barrier();
    if (weigh) weigh();
  };
}

INSTRUCTION(foldweigh) {
  std::vector<Folded *> trees;
  for (const Json &name : j["trees"]) trees.push_back(&c.attached<Folded>(name));
  return weighing(c, j, trees, j["first"].num());
}

ShortTerm prepareFolds(Card &c, const Json &j, const View &piece, Exts folded, const Columns &places) {
  std::vector<const Folded *> trees;
  std::map<const void *, u32> openings;
  const u32 outside = j["from"].num() < SKIP ? 0 : OUTSIDE;
  u32 columns = 0;
  for (const Json &name : j["folds"]) {
    const Folded *tree = trees.emplace_back(&c.attached<Folded>(name));
    REQUIRE(tree->drawn && trees.size() <= 32);
    columns += outside + (openings.count(tree->drawn.get()) ? 0 : tree->drawn->size() - OUTSIDE);
    openings[tree->drawn.get()] |= 1u << trees.size() - 1;
  }
  const u32 count = j["count"].num();
  REQUIRE(8ul * ROWS * count <= piece.b->bytes);
  auto room = [&] { return Exts{c.scratch<u64>(WORDS * ROWS * columns), ROWS * columns}; };
  Column *list = c.scratch<Column>(columns);
  Ext *alphas = c.scratch<Ext>(32);
  const Term term{list, alphas, (const u64 *)piece.p, count, u32(j["from"].num() + 2 * c.id * count), columns, {room(), room()}, folded, places};

  auto fill = [=, &c] {
    std::vector<Column> all;
    std::vector<Ext> weights;
    for (u32 s = 0; s < trees.size(); s++) {
      const auto &drawn = *trees[s]->drawn;
      const u32 inside = drawn.size() - OUTSIDE, together = openings.at(&drawn);
      for (u32 p = 0; p < inside && s == __builtin_ctz(together); p++) all.push_back({drawn[p].first, drawn[p].second, together});
      for (u32 i = 0; i < outside; i++) all.push_back({trees[s]->z[i], drawn[inside + i].second, 1u << s});
      weights.push_back(trees[s]->alpha);
    }
    c.upload(list, all), c.upload(alphas, weights);
    weighColumns<<<columns, ROWS, 0, c.stream>>>(term);
    sumColumns<<<dim3(ceilDiv(count, STRETCH), ceilDiv(columns, BATCH)), 256, 0, c.stream>>>(term);
  };
  return {term.dense, fill, [=, &c](const Bound &bound) {
            spreadColumns<<<dim3(ceilDiv(count, 64), ceilDiv(columns, 128)), 128, 0, c.stream>>>(term, bound);
          }};
}

}  // namespace binary
