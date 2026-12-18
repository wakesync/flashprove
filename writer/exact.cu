// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// exact_attend for the rows of one step, on cached keys and values, and the heads' logits.
//
// Sums are taken twice in doubles, rounding down and up. If both ends give the same cell, so does the exact sum.
// Otherwise it is worked out in long numbers.
#include "../functions/exact/attend.cuh"
#include "../functions/exact/ends.cuh"
#include "../functions/exact/product.cuh"
#include "seats.h"

namespace exact {
namespace {

constexpr u32 TOO_LARGE = 0xe0d6;  // an exp's score from 2^40 on, or a logit from 2^20

// An entry has k and v for each stack of heads that share them.
struct Cached {
  Seated s;
  u16 *cache, *out;
  const u16 *q, *k, *v, *hot;
  int heads, sources, live, copies;
  volatile u32 *fault;

  DEVICE u16 *key(u32 row, u32 position, int head) const { return cache + (s.entry(s.seats[row], position) * (live / copies) + head % (live / copies)) * 2 * HEAD; }
};

DEVICE double number(u16 x) { return __uint_as_float(u32(x) << 16); }

__global__ void keepRows(Cached a) {
  const int row = blockIdx.x, head = blockIdx.y;
  int source = 0;
  for (int i = 0; i < a.sources; i++) source = a.hot[head * a.sources + i] & 0x7fff ? i : source;
  const i64 at = ((i64)row * a.sources + source) * HEAD + threadIdx.x;
  u16 *to = a.key(row, a.s.positions[row], head) + threadIdx.x;
  to[0] = a.k[at], to[HEAD] = a.v[at];
}

// Minus a score, between two doubles.
struct Score {
  double low, high;
};

DEVICE void exactScore(const Cached &a, const double *q, int key, Long &S) {
  Terms terms;
  const u16 *k = a.key(blockIdx.x, key, blockIdx.y);
  for (int i = 0; i < HEAD; i++) terms.add(q[i] * number(k[i]));
  terms.take(S, -1, SCORE_UNIT);
}

// Rounded down to 2^-9, which is all that EXP reads.
__device__ __noinline__ double longScore(const Cached &a, const double *q, int key) {
  Long S;
  exactScore(a, q, key, S);
  if (S.length() > 40) *a.fault = TOO_LARGE;
  return i64((u64)S.window(23) << 32 | S.window(-9)) * 0x1p-9;
}

DEVICE u32 stored(Long &S) {
  return bf16Of(takeCell(STORE, S));
}

__device__ __noinline__ u32 stored(double sum, i64 factor) {
  Long S;
  return S.add(fromDouble(sum * two(MEAN_GRID)), factor), stored(S);
}

__device__ __noinline__ u32 longMix(const Cached &a, const Score *weights, int keys, i64 factor) {
  Terms terms;
  Long S;
  for (int key = 0; key < keys; key++) terms.add(weights[key].high * number(a.key(blockIdx.x, key, blockIdx.y)[HEAD + threadIdx.x]));
  return terms.take(S, factor, MEAN_GRID), stored(S);
}

// A block has one row and head.
__global__ void __launch_bounds__(HEAD) attendRow(const Cached a) {
  extern __shared__ Score scores[];  // The weights take the upper ends' place.
  __shared__ double q[HEAD];
  __shared__ Score leasts[HEAD / 32];
  __shared__ Total totals[HEAD / 32];
  const int row = blockIdx.x, head = blockIdx.y;
  const i64 at = ((i64)row * a.heads + head) * HEAD + threadIdx.x;
  if (row >= a.s.rows || head >= a.live) return void(a.out[at] = 0);
  const int keys = a.s.positions[row] + 1;
  q[threadIdx.x] = number(a.q[at]);
  __syncthreads();

  Score least = {0x1p300, 0x1p300};
  for (int key = threadIdx.x; key < keys; key += HEAD) {
    const u16 *k = a.key(row, key, head);
    double low = 0, high = 0;
    for (int i = 0; i < HEAD; i += 8) {
      const auto eight = *(const Run<u16, 8> *)(k + i);
      UNROLL for (int j = 0; j < 8; j++) low = __fma_rd(-q[i + j], number(eight.at[j]), low), high = __fma_ru(-q[i + j], number(eight.at[j]), high);
    }
    low *= two(SCORE_UNIT), high *= two(SCORE_UNIT);
    if (floor(512 * low) != floor(512 * high) || fabs(low) >= 0x1p40) low = longScore(a, q, key);
    scores[key] = {low, high}, least = {fmin(least.low, low), fmin(least.high, high)};
  }
  for (int d = 16; d; d /= 2) least = {fmin(least.low, __shfl_xor_sync(~0u, least.low, d)), fmin(least.high, __shfl_xor_sync(~0u, least.high, d))};
  leasts[threadIdx.x / 32] = least;
  __syncthreads();
  for (Score other : leasts) least = {fmin(least.low, other.low), fmin(least.high, other.high)};

  Total total = {};
  for (int key = threadIdx.x; key < keys; key += HEAD) {
    const auto [low, high] = scores[key];
    const int halves = fmin(floor(512 * low) - 4096 * floor(least.low / 8), 512. * EXP_DEAD);
    const Cell cell = {halves >> 9, halves & 511};
    const Number<2> P = valueOf(EXP, cell);
    total.add<0, 5>(cell, P.m.w[0]), scores[key].high = P.m.w[0] * two(P.e);
  }
  total.addLanes<0, 5>(), totals[threadIdx.x / 32] = total;
  __syncthreads();
  const i64 factor = (totals[0] + totals[1] + totals[2] + totals[3]).words(decltype(QueryWords::reference){}).factor;

  double low = 0, high = 0;
#pragma unroll 8
  for (int key = 0; key < keys; key++) {
    const double v = number(a.key(row, key, head)[HEAD + threadIdx.x]);
    low = __fma_rd(scores[key].high, v, low), high = __fma_ru(scores[key].high, v, high);
  }
  const u32 out = stored(low, factor);
  a.out[at] = out == stored(high, factor) ? out : longMix(a, scores, keys, factor);
}

Step attend(Card &c, const Json &b) {
  const int rows = c.config()["positions"].num(), bytes = sizeof(Score) * c.config()["longest"].num();
  const Buffer &hot = c.buffer(b["sources"]);
  const Json &known = c.config()["stacks"][b.has("awake") || c.option("padding") == "skip" ? hot.name.substr(0, hot.name.find('/')) : ""];
  Cached a{{}, nullptr, c.at<u16>(b["out"]), c.at<u16>(b["q"]), c.at<u16>(b["k"]), c.at<u16>(b["v"]), c.at<u16>(b["sources"]), int(c.buffer(b["q"]).n / HEAD / rows)};
  a.sources = hot.n / a.heads, a.live = known.size() ? known[0].num() : a.heads, a.copies = known.size() ? known[1].num() : 1, a.fault = c.fault;
  REQUIRE(c.config()["longest"].num() <= LONGEST && a.live <= a.heads && a.live % a.copies == 0);
  CUDA(cudaFuncSetAttribute(attendRow, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes));
  Seats &seats = c.state<Seats>();
  return [=, &c, &seats, cache = seats.cache(c, 4 * HEAD * (a.live / a.copies))]() mutable {
    a.s = seats.now, a.cache = (u16 *)*cache;
    if (a.s.rows && a.live) keepRows<<<dim3(a.s.rows, a.live / a.copies), HEAD, 0, c.stream>>>(a);
    attendRow<<<dim3(rows, a.heads), HEAD, sizeof(Score) * seats.keys(), c.stream>>>(a);
  };
}

using namespace ends;
constexpr int TILE = 16384, FAR = 1 << 30;

DEVICE int logitOf(const auto &depth, volatile u32 *fault) {
  if (depth.length() + UNIT <= 30) return -depth.window(-UNIT);
  if (depth.fill()) *fault = TOO_LARGE;
  return -FAR;
}

__device__ __noinline__ int longLogit(Sums<NORMED> sums, int row, int column, Number<1> factor, volatile u32 *fault) {
  Long depth;
  sums.addWhole(depth, row, column, factor);
  return logitOf(depth, fault);
}

// Minus a sum is rounded down.
__global__ void __launch_bounds__(256) logitsKernel(int *out, int lines, Sums<NORMED> sums, const u32 *factors, volatile u32 *fault) {
  const int row = blockIdx.y, column = 4 * (blockIdx.x * 256 + threadIdx.x);
  if (column >= sums.w.n) return;
  const Number<1> factor = numberOf<1>(-int(factors[row] & 65535), NORM_GRID + int(factors[row] >> 16));
  Number<3> sum[4];
  const u32 lacking = sums.load(row, column, sum);
  UNROLL for (int v = 0; v < 4; v++)
    out[(i64)row * lines + column + v] = lacking >> v & 1 ? longLogit(sums, row, column + v, factor, fault) : logitOf(sum[v] * factor, fault);
}

}  // namespace

CALL(exact_cached_attend) { return attend(c, j["bufs"]); }

CALL(exact_logits) {
  const Rows rows(c, j["bufs"]);
  const int lines = j["args"]["lines"].num();
  const Matrix head(c, j["bufs"]["weights"], rows.width, lines);
  const Product<NORMED> product(c, rows.count, rows.width, std::min(TILE, lines));
  std::vector<Weights> tiles;
  for (int first = 0; first < head.n; first += TILE) tiles.push_back(Weights(c, {head.lines(first, std::min(TILE, lines - first))}));
  return [=, &c, out = c.at<int>(j["bufs"]["logits"])] {
    for (const Weights &w : tiles) {
      product.prepare(w), product.multiply(w, rows.x, rows.gain, rows.count);
      const auto sums = product.sums(w, 0, rows.x, rows.gain);
      logitsKernel<<<dim3(ceilDiv(sums.w.n, 1024), rows.count), 256, 0, c.stream>>>(out + (&w - &tiles[0]) * TILE, lines, sums, rows.factors, c.fault);
    }
  };
}

}  // namespace exact
