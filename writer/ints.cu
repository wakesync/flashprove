// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// ints_attend for the rows of one step, on cached keys and values.
#include "../functions/ints/attend.cuh"
#include "../functions/ints/wide.cuh"
#include "seats.h"

namespace ints {
namespace {

constexpr int THREADS = 256, TEAMS = THREADS / (HEAD / 2);

// An entry has each head's k, digit after digit, and then each head's v as 16-bit numbers.
struct Cached {
  Seated s;
  u8 *cache;
  Digits q, k, v, o;
  int heads, keyHeads, stored, longest, shift;
  Cells cells;
  const u32 *weights;
  const i64 *scale, *far;  // the latter: what a score loses by the key's distance
  i64 boost;
  bool down, joined;  // the latter: neighbouring heads add their products

  DEVICE u8 *key(u32 seat, u32 position, int head) const { return cache + (s.entry(seat, position) * 2 * keyHeads + head) * 2 * HEAD; }
  DEVICE i16 *value(u32 seat, u32 position, int head) const { return (i16 *)key(seat, position, keyHeads + head); }
};

__global__ void keepRows(Cached a) {
  const u32 row = blockIdx.x, head = blockIdx.y, seat = a.s.seats[row], position = a.s.positions[row];
  const i64 at = ((i64)row * a.stored + head) * HEAD + threadIdx.x;
  for (int d = 0; d < 2; d++) a.key(seat, position, head)[d * HEAD + threadIdx.x] = a.k.p[d * a.k.n + at];
  a.value(seat, position, head)[threadIdx.x] = a.v[at];
}

template <class T> DEVICE T overBlock(T x, T *shared, auto join) {
  for (int d = 16; d; d /= 2) x = join(x, __shfl_xor_sync(~0u, x, d));
  __syncthreads();
  if (threadIdx.x % 32 == 0) shared[threadIdx.x / 32] = x;
  __syncthreads();
  x = shared[0];
  for (int i = 1; i < THREADS / 32; i++) x = join(x, shared[i]);
  return x;
}

// A block has one row and N of the heads that share a key head.
template <int N> __global__ void __launch_bounds__(THREADS) attendRow(Cached a) {
  extern __shared__ long long scores[];  // by head and key, and later the weights
  __shared__ int q[2][N][2][HEAD / 4];  // the heads' own, and their neighbours'
  __shared__ long long parts[THREADS / 32], sums[TEAMS][HEAD];
  const u32 row = blockIdx.x, keyHead = blockIdx.y;
  auto head = [&](int i) { return (blockIdx.z * N + i) * a.keyHeads + keyHead; };
  auto at = [&](int i) { return ((i64)row * a.heads + head(i)) * HEAD; };
  if (row >= a.s.rows) {
    for (int i = threadIdx.x; i < N * HEAD; i += THREADS) a.o.set(at(i / HEAD) + i % HEAD, -128);
    return;
  }
  const u32 seat = a.s.seats[row], keys = a.s.positions[row] + 1;
  for (int i = threadIdx.x; i < N * HEAD / 2 << a.joined; i += THREADS)
    q[i / 64 / N][i / 64 % N][i / 32 % 2][i % 32] = ((const int *)(a.q.p + i / 32 % 2 * a.q.n + (at(i / 64 % N) ^ i / 64 / N * HEAD)))[i % 32];
  __syncthreads();

  long long top[N], total[N];
  UNROLL for (int i = 0; i < N; i++) top[i] = LLONG_MIN;
  for (u32 key = threadIdx.x; key < keys; key += THREADS) {
    int sum[N][3] = {};
    for (int turn = 0; turn < HEAD / 16 << a.joined; turn++) {
      const int side = turn / (HEAD / 16), piece = turn % (HEAD / 16);
      const int4 *k = (const int4 *)a.key(seat, key, keyHead ^ side), low = k[piece], high = k[HEAD / 16 + piece];
      const int lows[4] = {low.x, low.y, low.z, low.w}, highs[4] = {high.x, high.y, high.z, high.w};
      UNROLL for (int i = 0; i < 4 * N; i++) {
        const int x = q[side][i / 4][0][4 * piece + i % 4], y = q[side][i / 4][1][4 * piece + i % 4];
        int(&s)[3] = sum[i / 4];
        s[0] = __dp4a(x, lows[i % 4], s[0]), s[1] = __dp4a(x, highs[i % 4], __dp4a(y, lows[i % 4], s[1])), s[2] = __dp4a(y, highs[i % 4], s[2]);
      }
    }
    UNROLL for (int i = 0; i < N; i++) top[i] = max(top[i], scores[i * a.longest + key] = a.boost * (sum[i][0] + 256ll * sum[i][1] + 65536ll * sum[i][2]) - a.far[keys - 1 - key]);
  }
  UNROLL for (int i = 0; i < N; i++) {
    top[i] = overBlock(top[i], parts, [](auto x, auto y) { return max(x, y); }), total[i] = 0;
    for (u32 key = threadIdx.x; key < keys; key += THREADS) {
      long long &x = scores[i * a.longest + key];
      total[i] += x = a.weights[min(top[i] - x - 1 + (1ll << a.cells.shift) >> a.cells.shift, a.cells.count + 1ll)] % (1 << Lists::TOP_AT);
    }
    total[i] = overBlock(total[i], parts, [](auto x, auto y) { return x + y; });
  }

  // A thread has two coordinates, and its team every fourth key.
  const int pair = threadIdx.x % (HEAD / 2), team = threadIdx.x / (HEAD / 2);
  long long mix[N][2] = {};
#pragma unroll 4
  for (u32 key = team; key < keys; key += TEAMS) {
    const short2 v = ((const short2 *)a.value(seat, key, keyHead))[pair];
    UNROLL for (int i = 0; i < N; i++) {
      const int P = scores[i * a.longest + key];
      mix[i][0] += (long long)P * v.x, mix[i][1] += (long long)P * v.y;
    }
  }
  UNROLL for (int i = 0; i < N; i++) {
    __syncthreads();
    sums[team][2 * pair] = mix[i][0], sums[team][2 * pair + 1] = mix[i][1];
    __syncthreads();
    if (threadIdx.x < HEAD) {
      u64 sum = 0, m = (2 * a.scale[head(i)] + (a.down ? 0 : total[i])) / (2 * total[i]);
      for (auto &part : sums) sum += part[threadIdx.x];
      a.o.set(at(i) + threadIdx.x, i16(m * sum + (1ull << (a.shift - 1)) >> a.shift) - 128);
    }
  }
}

CALL(ints_cached_attend) {
  const Json &args = j["args"];
  const int rows = tokensOf(c), cell = args["exp"]["cell"].num();
  const Lists lists = cell ? Lists(args["exp"], {}, cell) : Lists(Curve(args["exp"]), {});
  Cached a{{}, nullptr, {c, j, "q"}, {c, j, "k"}, {c, j, "v"}, {c, j, "o"}};
  a.heads = a.q.n / HEAD / rows, a.stored = a.k.n / HEAD / rows, a.keyHeads = keyHeadsOf(c, j, a.stored), a.longest = c.config()["longest"].num();
  a.shift = args["shift"].num(), a.cells = lists.cells, a.weights = c.constant(lists.weights), a.scale = c.constant(args["scale"].nums());
  std::vector<i64> far = args["far"].nums();
  far.resize(a.longest);
  a.far = c.constant(far), a.boost = args["boost"].num(1), a.down = args["down"].flag(), a.joined = args["joined"].flag();
  REQUIRE(!(a.joined && a.keyHeads % 2) && a.q.count == 2 && a.k.count == 2 && a.v.count == 2 && a.o.count == 2 && a.longest <= 16384);
  constexpr int FEW = 2048;  // keys, up to which five heads fit together
  CUDA(cudaFuncSetAttribute(attendRow<1>, cudaFuncAttributeMaxDynamicSharedMemorySize, 8 * a.longest));
  CUDA(cudaFuncSetAttribute(attendRow<5>, cudaFuncAttributeMaxDynamicSharedMemorySize, 8 * 5 * FEW));
  Seats &seats = c.state<Seats>();
  return [=, &c, &seats, cache = seats.cache(c, 4 * HEAD * a.keyHeads)]() mutable {
    a.s = seats.now, a.cache = *cache, a.longest = seats.keys();
    const int queries = a.heads / a.keyHeads, together = queries % 5 || a.longest > FEW ? 1 : 5;
    if (a.s.rows) keepRows<<<dim3(a.s.rows, a.keyHeads), HEAD, 0, c.stream>>>(a);
    (together == 5 ? attendRow<5> : attendRow<1>)<<<dim3(rows, a.keyHeads, queries / together), THREADS, 8 * together * a.longest, c.stream>>>(a);
  };
}

}  // namespace
}  // namespace ints
