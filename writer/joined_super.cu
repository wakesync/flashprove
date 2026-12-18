// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Super's attention of one row past a chunk. It follows super.cu, with the join of ../functions/menu/far_super.cu.
#include "../functions/super/falling.cuh"
#include "seats.h"

namespace super {
namespace {

constexpr int FEW = 4, BLOCK = 256, MOST_SEGMENTS = 64, MOST_WEIGHTS = 32;

struct Joined {
  Seated s;
  u8 *cache;  // A position keeps both digits of k, and then those of v.
  int queries, chunk, segment, finer, cut;
  Falling falling;
  const u32 *weights;  // by steps under the row's top, and 0 behind the last
  Digits<QUERY.bits> q;
  Digits<VALUE.bits> o;
};

__global__ void keepKeys(Seated s, u32 *cache, Digits<KEY.bits> k, Digits<VALUE.bits> v) {
  const int words = blockDim.x, row = blockIdx.x;
  u32 *to = cache + s.entry(s.seats[row], s.positions[row]) * 4 * words + threadIdx.x;
  UNROLL for (int d = 0; d < 4; d++) to[d * words] = ((const u32 *)((d < 2 ? k.p : v.p) + d % 2 * k.n))[row * words + threadIdx.x];
}

// A block has a few queries of one row and key head. The last segment is the row's own chunk.
__global__ void __launch_bounds__(256) attendJoined(const Joined a) {
  __shared__ int4 found[BLOCK];  // by key: the weights
  __shared__ i32 tops[MOST_SEGMENTS][FEW];
  __shared__ unsigned long long totals[FEW];
  __shared__ u128 sums[FEW][HEAD];
  const int row = blockIdx.x, head = blockIdx.y, first = FEW * blockIdx.z, line = gridDim.y * HEAD, position = a.s.positions[row];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, part = threadIdx.x % 8 * 16, earlier = position / a.chunk * (a.chunk / a.segment);
  auto query = [&](int i) { return ((i64)row * a.queries + min(first + i, a.queries - 1)) * line + head * HEAD; };
  auto cached = [&, seat = a.s.seats[row]](int key) { return a.cache + a.s.entry(seat, key) * 4 * line + head * HEAD; };
  auto endOf = [&](int segment) { return segment < earlier ? (segment + 1) * a.segment : position + 1; };
  if (threadIdx.x < FEW) totals[threadIdx.x] = 0;
  for (int i = threadIdx.x; i < FEW * HEAD; i += 256) sums[i / HEAD][i % HEAD] = 0;
  for (int i = threadIdx.x; i < FEW * MOST_SEGMENTS; i += 256) tops[i / FEW][i % FEW] = 0;
  __syncthreads();

  // Eight threads share a key.
  int4 digits[FEW][2];
  UNROLL for (int i = 0; i < 2 * FEW; i++) digits[i / 2][i % 2] = *(const int4 *)(a.q.p + i % 2 * a.q.n + query(i / 2) + part);
  auto scores = [&](int key, i32 (&score)[FEW]) {
    const int4 k[2] = {*(const int4 *)(cached(key) + part), *(const int4 *)(cached(key) + line + part)};
    UNROLL for (int i = 0; i < FEW; i++) {
      auto times = [&](int4 u, int4 v) { return __dp4a(u.x, v.x, __dp4a(u.y, v.y, __dp4a(u.z, v.z, __dp4a(u.w, v.w, 0)))); };
      score[i] = times(digits[i][0], k[0]) + 256 * (times(digits[i][0], k[1]) + times(digits[i][1], k[0]) + 256 * times(digits[i][1], k[1]));
      UNROLL for (int across = 1; across < 8; across *= 2) score[i] += __shfl_xor_sync(~0u, score[i], across);
    }
  };

  for (int segment = 0; segment <= earlier; segment++) {
    i32 best[FEW] = {FLOOR, FLOOR, FLOOR, FLOOR}, score[FEW];
    for (int from = segment * a.segment, end = endOf(segment); from < end; from += 32) {
      scores(min(from + threadIdx.x / 8, end - 1), score);
      UNROLL for (int i = 0; i < FEW; i++) best[i] = max(best[i], score[i]);
    }
    UNROLL for (int i = 0; i < FEW; i++) {
      best[i] = __reduce_max_sync(~0u, best[i]);
      if (lane == 0) atomicMax(&tops[segment][i], best[i] - FLOOR);
    }
  }
  __syncthreads();
  i32 top[FEW] = {};
  for (int segment = 0; segment <= earlier; segment++) {
    UNROLL for (int i = 0; i < FEW; i++) top[i] = max(top[i], tops[segment][i]);
  }

  u64 total[FEW] = {};
  u128 joined[FEW][4] = {};
  for (int segment = 0; segment <= earlier; segment++) {
    i32 lowered[FEW];
    i64 G[FEW], mixed[FEW][4] = {};
    UNROLL for (int i = 0; i < FEW; i++) {
      const int steps = (max(top[i] - tops[segment][i], 1) - 1) >> FALL_STEP;
      lowered[i] = top[i] - (steps << FALL_STEP), G[i] = a.weights[min(steps, MOST_WEIGHTS - 1)];
    }
    for (int start = segment * a.segment, end = endOf(segment); start < end; start += BLOCK) {
      const int keys = min(BLOCK, end - start);
      __syncthreads();
      for (int from = 0; from < keys; from += 32) {
        const int key = from + threadIdx.x / 8;
        i32 score[FEW];
        scores(start + min(key, keys - 1), score);
        UNROLL for (int i = 0; i < FEW; i++) score[i] = a.falling(lowered[i], score[i], true).weight();
        if (part || key >= keys) continue;
        found[key] = {score[0], score[1], score[2], score[3]};
        UNROLL for (int i = 0; i < FEW; i++) total[i] += score[i] * G[i];
      }
      __syncthreads();
      // A warp takes a key, and a thread four coordinates.
      for (int key = warp; key < keys; key += 8) {
        const int4 weights = found[key];
        i32 v[4];
        Digits<VALUE.bits>(cached(start + key) + 2 * line, line).load(4 * lane, v);
        UNROLL for (int i = 0; i < 4 * FEW; i++) mixed[i / 4][i % 4] += (i64)(&weights.x)[i / 4] * v[i % 4];
      }
    }
    UNROLL for (int i = 0; i < 4 * FEW; i++) joined[i / 4][i % 4] += (i128)mixed[i / 4][i % 4] * G[i / 4];
  }
  UNROLL for (int i = 0; i < FEW; i++) atomicAdd(totals + i, total[i]);
  for (int turn = 0; turn < 8; turn++) {
    if (warp == turn) {
      UNROLL for (int i = 0; i < 4 * FEW; i++) sums[i / 4][4 * lane + i % 4] += joined[i / 4][i % 4];
    }
    __syncthreads();
  }

  if (warp >= FEW || first + warp >= a.queries) return;
  const int coarser = earlier ? 0 : a.finer;
  u128 rest = (u128)1 << a.cut, share = (u128)(totals[warp] << coarser) << 32;
  u64 factor = 0;
  for (int i = 0; i < 32; i++) {
    const bool fits = rest >= (share /= 2);
    factor = 2 * factor + fits, rest -= share & -(u128)fits;
  }
  i32 out[4];
  UNROLL for (int i = 0; i < 4; i++) out[i] = i128(sums[warp][4 * lane + i] * (factor << coarser) + ((u128)1 << (a.cut - 1))) >> a.cut;
  a.o.store(query(warp) + 4 * lane, out);
}

}  // namespace

CALL(cached_super_joined) {
  const Json &b = j["bufs"], &join = j["args"]["join"], &config = c.config();
  const int heads = config["key_heads"].num(), chunk = config["chunk"].num(), finer = join["finer"].num();
  std::vector<u32> weights(MOST_WEIGHTS);
  REQUIRE(join["weights"].size() < MOST_WEIGHTS);
  std::ranges::copy(join["weights"].nums(), weights.begin());
  Joined a{{}, nullptr, int(config["queries"].num() / heads), chunk, int(chunk / 2 / join["parts"].num(1)), finer, int(AVERAGE + join["live"].num() + finer),
           {c, b}, c.constant(weights), {c, b["q"]}, {c, b["o"]}};
  REQUIRE(config["longest"].num() <= (i64)MOST_SEGMENTS * a.segment && chunk <= 8192);
  const Digits<KEY.bits> k(c, b["k"]);
  const Digits<VALUE.bits> v(c, b["v"]);
  Seats &seats = c.state<Seats>();
  return [=, &c, &s = seats.now, cache = seats.cache(c, 4 * heads * HEAD)]() mutable {
    CUDA(cudaMemsetAsync(a.o.p, 0, a.o.COUNT * a.o.n, c.stream));  // Later calls work on all rows, so the idle ones get a value in range.
    if (!s.rows) return;
    a.s = s, a.cache = *cache;
    keepKeys<<<s.rows, heads * HEAD / 4, 0, c.stream>>>(s, (u32 *)a.cache, k, v);
    attendJoined<<<dim3(s.rows, heads, ceilDiv(a.queries, FEW)), 256, 0, c.stream>>>(a);
  };
}

}  // namespace super
