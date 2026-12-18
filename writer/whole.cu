// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// ints_attend of long requests that weigh all keys (functions/planes/WHOLE.md), for the rows of one step.
// It follows whole.py and model.py of that folder.
#ifdef LONG
#include "dealt.cuh"

namespace ints {
namespace {

constexpr int BLOCK = 128, TILE = Seated::TILE, LOW = 28;

// k is kept 128 higher, to fit. That moves all of a row's scores alike.
struct alignas(16) Entry {
  i16 k[HEAD], v[HEAD];
};

// low + 2^LOW high
struct Sum {
  long long low, high;

  DEVICE void add(long long times, long long x) { atomicAdd((Word *)&low, times * (x & (1 << LOW) - 1)), atomicAdd((Word *)&high, times * (x >> LOW)); }
  DEVICE i128 value() const { return low + (i128)high * (1 << LOW); }
};

struct Whole : Dealt<Entry, int> {
  Afar q, k, v, o;
  long long *tops;  // by row, head and chunk
  Sum *totals, *mixes;
  Cells cells;
  const u32 *weights;
  const i64 *scale, *joins;  // The latter end in 0.
  int chunk, chunks, uncut;  // A row sees a run of so many chunks, up to itself. The first rows take them as one.
  int steps, octave, live, finer, shift;
  bool down;
};

__global__ void keepRows(Whole a) {
  const int row = blockIdx.x, head = a.card * a.own + blockIdx.y;
  Entry &to = a.entry(a.s.seats[row], a.s.positions[row], blockIdx.y);
  to.k[threadIdx.x] = a.k.of(a, row, head)[threadIdx.x] + 128, to.v[threadIdx.x] = a.v.of(a, row, head)[threadIdx.x];
  for (int i = threadIdx.x; i < a.each * HEAD / 2; i += HEAD) {
    const Digits q = a.q.of(a, row, a.head(blockIdx.y * a.each + i / 64));
    a.queries[(row * a.own + blockIdx.y) * a.each * 64 + i] = digits(q[i % 64 * 2], q[i % 64 * 2 + 1]);
  }
}

template <int N> struct Shared {
  int4 keys[BLOCK][HEAD / 8 + 1], queries[TILE][N][HEAD / 8];
  uint4 P[TILE][N][BLOCK / 4];
};

// A block of threads has a stint, N heads and a share of one chunk's keys. A warp has a row, and a thread four keys, or four coordinates.
// The first pass finds the chunks' tops, and the second adds up the weights.
template <int N, bool WEIGHS> __global__ void __launch_bounds__(32 * TILE) attendStint(const Whole a) {
  extern __shared__ int4 memory[];
  Shared<N> &shared = *(Shared<N> *)memory;
  const Stint stint = a.s.stints[blockIdx.x];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, keyHead = blockIdx.y * N / a.each, word = ((stint.row + warp) * gridDim.y + blockIdx.y) * N;
  const int part = blockIdx.z % a.chunks, first = (stint.position / a.chunk / a.chunks * a.chunks + part) * a.chunk;
  const int most = min(first + a.chunk, stint.position + stint.count) - 1;
  const bool live = warp < stint.count;
  if (most < first) return;
  for (int i = lane; live && i < N * HEAD / 8; i += 32) shared.queries[warp][0][i] = ((const int4 *)a.queries)[word * (HEAD / 8) + i];
  long long found[N], top[N], G[N], mix[N][4] = {};  // The first are tops, or totals.
  UNROLL for (int i = 0; i < N; i++) {
    found[i] = WEIGHS ? 0 : LLONG_MIN;
    if (!WEIGHS || !live) continue;
    const long long *tops = a.tops + (i64)(word + i) * a.chunks;
    top[i] = tops[0];
    for (int j = 1; j < a.chunks; j++) top[i] = max(top[i], tops[j]);
    const long long lower = (max(top[i] - tops[part] - 1, 0ll) >> a.octave) * (stint.position >= a.uncut);
    top[i] -= lower << a.octave, G[i] = a.joins[min(lower, (long long)a.steps)];
  }

  for (int start = first + blockIdx.z / a.chunks * BLOCK; start <= most; start += gridDim.z / a.chunks * BLOCK) {
    auto entry = [&](int key) -> const Entry & { return a.entry(stint.seat, min(start + key, most), keyHead); };
    __syncthreads();
#pragma unroll 4
    for (int key = warp; key < BLOCK; key += TILE) ((int2 *)shared.keys[key])[lane] = ((const int2 *)entry(key).k)[lane];
    __syncthreads();
    if (!live) continue;

    int sums[N][4][2] = {};
    auto add = [](int k, int x, int(&sum)[2]) { sum[0] = __dp2a_lo(k, x, sum[0]), sum[1] = __dp2a_hi(k, x, sum[1]); };
    for (int at = 0; at < HEAD / 8; at++) {
      int4 k[4];
      UNROLL for (int j = 0; j < 4; j++) k[j] = shared.keys[32 * j + lane][at];
      UNROLL for (int i = 0; i < N; i++) {
        const int4 x = shared.queries[warp][i][at];
        UNROLL for (int j = 0; j < 4; j++) add(k[j].x, x.x, sums[i][j]), add(k[j].y, x.y, sums[i][j]), add(k[j].z, x.z, sums[i][j]), add(k[j].w, x.w, sums[i][j]);
      }
    }
    UNROLL for (int i = 0; i < 4 * N; i++) {
      const int key = i % 4 * 32 + lane;
      const bool seen = start + key <= stint.position + warp;
      const long long score = sums[i / 4][i % 4][0] + 256ll * sums[i / 4][i % 4][1];
      if constexpr (WEIGHS) {
        const u32 P = __ldg(a.weights + min(max(top[i / 4] - score, 0ll) - 1 + (1ll << a.cells.shift) >> a.cells.shift, a.cells.count + 1ll)) % (1 << Lists::TOP_AT);
        found[i / 4] += ((u32 *)shared.P[warp][i / 4])[key] = seen * P;
      } else {
        found[i / 4] = max(found[i / 4], seen ? score : LLONG_MIN);
      }
    }
    if constexpr (WEIGHS) {
      __syncwarp();
      for (int four = 0; four < BLOCK / 4; four++) {
        int v[4][4];
        UNROLL for (int j = 0; j < 4; j++) {
          const short4 x = __ldg((const short4 *)entry(4 * four + j).v + lane);
          v[0][j] = x.x, v[1][j] = x.y, v[2][j] = x.z, v[3][j] = x.w;
        }
        UNROLL for (int i = 0; i < 4 * N; i++) {
          const uint4 P = shared.P[warp][i / 4][four];
          mix[i / 4][i % 4] += (i64)(int)P.x * v[i % 4][0] + (i64)(int)P.y * v[i % 4][1] + (i64)(int)P.z * v[i % 4][2] + (i64)(int)P.w * v[i % 4][3];
        }
      }
    }
  }
  if (!live) return;
  UNROLL for (int i = 0; i < N; i++) {
    if constexpr (WEIGHS) {
      for (int d = 16; d; d /= 2) found[i] += __shfl_xor_sync(~0u, found[i], d);
      if (!lane) a.totals[word + i].add(G[i], found[i]);
      UNROLL for (int j = 0; j < 4; j++) a.mixes[(i64)(word + i) * HEAD + 4 * lane + j].add(G[i], mix[i][j]);
    } else {
      atomicMax(a.tops + (i64)(word + i) * a.chunks + part, found[i]);
    }
  }
}

__global__ void average(Whole a) {
  const int row = blockIdx.x, head = a.head(blockIdx.y), word = row * gridDim.y + blockIdx.y, position = a.s.positions[row];
  const i128 times = position < a.uncut || position / a.chunk % a.chunks == 0 ? 1 << a.finer : 1, total = times * a.totals[word].value();
  const i128 m = row < a.s.rows ? ((i128)a.scale[head] * (2ll << (a.live + a.finer)) + !a.down * total) / (2 * total) : 0;
  a.o.of(a, row, head).set(threadIdx.x, i16((times * m * a.mixes[(i64)word * HEAD + threadIdx.x].value() >> (a.shift - 1)) + 1 >> 1) - 128);
}

template <int N> Step attend(Card &c, const Json &j) {
  const Json &args = j["args"];
  const int cell = args["exp"]["cell"].num();
  const Lists lists = cell ? Lists(args["exp"], {}, cell) : Lists(Curve(args["exp"]), {});
  Whole a{c, {c, j, "q"}, {c, j, "k"}, {c, j, "v"}, {c, j, "o"}};
  a.cells = lists.cells, a.weights = c.constant(lists.weights), a.scale = c.constant(args["scale"].nums()), a.shift = args["shift"].num(), a.down = args["down"].flag();
  a.chunk = args["chunk"].num(), a.chunks = args["within"].num(), a.uncut = args["from"].num();
  std::vector<i64> joins = args.has("join") ? args["join"]["weights"].nums() : std::vector<i64>{1};
  a.steps = joins.size(), joins.push_back(0), a.joins = c.constant(joins);
  a.octave = cell + 1, a.live = args["join"]["live"].num(), a.finer = args["join"]["finer"].num();
  REQUIRE(a.chunk % BLOCK == 0 && a.uncut % TILE == 0 && a.chunk <= 8192 && a.chunk * a.chunks <= 1 << 18 && std::ranges::max(joins) <= 1 << 22 && a.finer <= 30);
  const int boost = ceilLog2(args["boost"].num(1));  // Larger scores are smaller cells.
  REQUIRE(1 << boost == args["boost"].num(1) && boost <= a.cells.shift && boost <= a.octave);
  a.cells.shift -= boost, a.octave -= boost;
  const int heads = a.own * a.each, words = a.rows * a.cards * heads;
  a.queries = c.scratch<int>(words * 64ll), a.tops = c.scratch<long long>((i64)words * a.chunks), a.totals = c.scratch<Sum>(words * (HEAD + 1ll)), a.mixes = a.totals + words;
  for (auto kernel : {attendStint<N, false>, attendStint<N, true>}) CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Shared<N>)));
  Seats &seats = c.state<Seats>();
  return [=, &c, &seats, cache = seats.cache(c, sizeof(Entry) * a.own)]() mutable {
    a.s = seats.now, a.cache = (Entry *)*cache;
    CUDA(cudaMemsetAsync(a.tops, 0x80, 8ll * words * a.chunks, c.stream)), CUDA(cudaMemsetAsync(a.totals, 0, sizeof(Sum) * words * (HEAD + 1), c.stream));
    const dim3 grid(a.s.count, heads / N, a.chunks * std::min<int>(ceilDiv(512, a.s.count * heads / N), a.chunk / BLOCK));
    c.barrier();
    keepRows<<<dim3(a.s.rows, a.own), HEAD, 0, c.stream>>>(a);
    attendStint<N, false><<<grid, 32 * TILE, sizeof(Shared<N>), c.stream>>>(a);
    attendStint<N, true><<<grid, 32 * TILE, sizeof(Shared<N>), c.stream>>>(a);
    average<<<dim3(a.rows * a.cards, heads), HEAD, 0, c.stream>>>(a);
    c.barrier();
  };
}

// Its scales lack the factor 2^(live + finer).
CALL(cached_whole_attend) { return (c.config()["queries"].num() % 5 ? attend<1> : attend<5>)(c, j); }

}  // namespace
}  // namespace ints
#endif
