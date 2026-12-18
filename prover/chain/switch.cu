// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The switch from G to the binary equation (spec/LONG.md, section 1): gather, and its terms in bitfold.
//
// psi is linear over GF(2). So a term with factors stands for 127 columns, the sums of those whose weight has one bit.
// Tables of subset sums: cf. Arlazarov, Dinic, Kronrod and Faradzev (CREDITS.md).
#include "binary.h"
#include "g127.h"
#include "units.h"

namespace binary {
namespace {

constexpr int THREADS = 256, BITS = 128, TILE_COLUMNS = 32;

struct Weights {
  const Bin *left, *right, *pages, *dense;
  u32 count, len;

  Weights(Card &c, const Json &j) : count(j["count"].num()), len(j["len"].num(count)) {
    auto find = [&](const char *key) { return j.has(key) ? c.at<const Bin>(j[key]) : nullptr; };
    left = find("left"), right = find("right"), pages = find("pages"), dense = find("dense");
    REQUIRE(dense || (left && right && (pages ? len && count % len == 0 : len == count)));
  }
  ON_CARD Bin ofColumn(u32 i) const { return pages ? right[i % len] * pages[i / len] : right[i]; }
};

ON_CARD u32 wordOf(Bin w, int k) { return (k < 2 ? w.lo : w.hi) >> k % 2 * 32; }
ON_CARD uint4 operator^(uint4 a, uint4 b) { return {a.x ^ b.x, a.y ^ b.y, a.z ^ b.z, a.w ^ b.w}; }

// A warp keeps the sums for 16 bits. Four columns make 16 combinations, from which each sum takes one.
__global__ void __launch_bounds__(THREADS, 2) sumColumns(Weights weights, const uint4 *in, Runs32 runs, u32 from, u64 *sums) {
  extern __shared__ uint4 combined[];  // on (four columns, combination, lane)
  const u32 warp = threadIdx.x / 32, lane = threadIdx.x % 32, tiles = ceilDiv(weights.count, TILE_COLUMNS);
  uint4 own[16] = {}, x[4];
  u32 unheld = 0;
  auto fetch = [&](u32 tile) {
#pragma unroll
    for (int k = 0; k < 4; k++) {
      const u32 i = tile * TILE_COLUMNS + 4 * warp + k;
      const u32 place = i < weights.count ? runs.find(from + i) : ~0u;
      x[k] = ~place ? __ldcs(in + 32l * place + lane) : uint4{};
    }
  };
  combined[warp * 16 * 32 + lane] = {};
  fetch(blockIdx.x);
  for (u32 tile = blockIdx.x; tile < tiles; tile += gridDim.x) {
    const u32 i = tile * TILE_COLUMNS + lane;
    const Bin w = i < weights.count ? weights.ofColumn(i) : Bin{0};
    const bool held = i < weights.count && ~runs.find(from + i);
    const u32 bits = wordOf(w, warp / 2) >> warp % 2 * 16;
    unheld ^= held ? 0 : bits;
    if (!__syncthreads_or(held)) {
      fetch(tile + gridDim.x);
      continue;
    }
    uint4 sum{};
#pragma unroll
    for (int k = 1; k < 16; k++) {
      sum = sum ^ x[__ffs(k) - 1];
      combined[(warp * 16 + (k ^ k >> 1)) * 32 + lane] = sum;
    }
    fetch(tile + gridDim.x);
    __syncthreads();
#pragma unroll
    for (int b = 0; b < 16; b++) {
      const u32 chosen = __ballot_sync(~0u, bits >> b & 1);
#pragma unroll
      for (int four = 0; four < 8; four++) own[b] = own[b] ^ combined[(four * 16 + (chosen >> 4 * four & 15)) * 32 + lane];
    }
  }
  unheld = __reduce_xor_sync(~0u, unheld);  // Those columns hold the element 1.
#pragma unroll
  for (int b = 0; b < 16; b++) {
    u64 *to = sums + (16 * warp + b) * ROWS + 2 * lane;
    addAtomically(to[0], (own[b].x ^ (unheld >> b & 1)) | (u64)own[b].y << 32), addAtomically(to[1], own[b].z | (u64)own[b].w << 32);
  }
}

// Thread n adds up the pairs whose weight has bit n.
ON_CARD void addPairs(const Bin *w, const Pair *x, int count, Pair &sum) {
#pragma unroll 8
  for (int i = 0; i < count; i++) {
    const u64 mask = -(u64)(((const u32 *)(w + i))[threadIdx.x / 32] >> threadIdx.x % 32 & 1);
    sum.a ^= x[i].a & mask, sum.b ^= x[i].b & mask;
  }
}

ON_CARD Bin monomial(u32 n) { return n < 64 ? Bin{1ull << n} : Bin{0, n < 127 ? 1ull << n - 64 : 0}; }

__global__ void __launch_bounds__(BITS) gatherSums(const Bin *left, const Pair *sums, Pair *out) {
  __shared__ Bin w[BITS];
  __shared__ Pair x[BITS];
  w[threadIdx.x] = left[blockIdx.x] * monomial(threadIdx.x), x[threadIdx.x] = sums[32 * threadIdx.x + blockIdx.x];
  __syncthreads();
  Pair sum{};
  addPairs(w, x, BITS, sum);
  addAtomically(out[threadIdx.x].a, sum.a), addAtomically(out[threadIdx.x].b, sum.b);
}

__global__ void __launch_bounds__(BITS) gatherDense(const Bin *dense, const Pair *in, i64 n, Pair *out) {
  __shared__ Bin w[BITS];
  __shared__ Pair x[BITS];
  Pair sum{};
  for (i64 first = (i64)blockIdx.x * BITS; first < n; first += gridDim.x * BITS) {
    const i64 i = first + threadIdx.x;
    __syncthreads();
    w[threadIdx.x] = i < n ? dense[i] : Bin{0}, x[threadIdx.x] = i < n ? in[i] : Pair{};
    __syncthreads();
    addPairs(w, x, BITS, sum);
  }
  addAtomically(out[threadIdx.x].a, sum.a), addAtomically(out[threadIdx.x].b, sum.b);
}

__global__ void putGathered(const Pair *total, Exts out) { out.set(threadIdx.x, {total[threadIdx.x].a, total[threadIdx.x].b}); }

// A map from G that is linear over GF(2), by four bits at a time.
struct Linear {
  u64 words[WORDS][32 * 16];

  ON_CARD void fill(auto ofBit) {
    __shared__ Ext images[BITS];
    if (threadIdx.x < BITS) images[threadIdx.x] = threadIdx.x < 127 ? ofBit(threadIdx.x) : Ext{};
    __syncthreads();
    for (u32 i = threadIdx.x; i < 32 * 16; i += blockDim.x) {
      Ext sum{};
      for (int b = 0; b < 4; b++)
        if (i >> b & 1) sum += images[i / 16 * 4 + b];
      for (int h = 0; h < WORDS; h++) words[h][i] = sum.w[h];
    }
    __syncthreads();
  }
  ON_CARD Ext operator()(Bin w) const {
    Ext sum{};
#pragma unroll
    for (int k = 0; k < 32; k++) {
      const u32 i = 16 * k + (wordOf(w, k / 8) >> k % 8 * 4 & 15);
      sum += {words[0][i], words[1][i]};
    }
    return sum;
  }
};

// Lays out n pairs and their weights.
__global__ void __launch_bounds__(THREADS) layPairs(Weights weights, Exts eta, const Pair *pairs, Dense out, i64 n) {
  __shared__ Linear psi;
  psi.fill([&](u32 b) { return eta[b]; });
  for (i64 i = (i64)blockIdx.x * THREADS + threadIdx.x; i < n; i += gridDim.x * THREADS) {
    const Pair x = pairs[i];
    const Ext w = psi(weights.dense ? weights.dense[i] : weights.left[i % 32] * monomial(i / 32)), wy = timesY(w);
    for (int h = 0; h < WORDS; h++) ((Pair *)(out.values.p + h * out.values.n))[i] = h ? Pair{} : x, ((Pair *)(out.weights.p + h * out.weights.n))[i] = {w.w[h], wy.w[h]};
  }
}

__global__ void __launch_bounds__(THREADS) spreadSwitched(Weights weights, Bound bound, Exts folded, const Columns places) {
  __shared__ Linear map;
  if (!weights.dense) map.fill([&](u32 b) { return bound[b]; });
  for (u32 i = blockIdx.x * THREADS + threadIdx.x; i < weights.count; i += gridDim.x * THREADS)
    folded.set(places(i), folded[places(i)] + (weights.dense ? bound[i] : map(weights.ofColumn(i))));
}

}  // namespace

ShortTerm prepareSwitched(Card &c, const Json &term, const Pair *words, Exts folded, const Columns &places) {
  const Weights weights(c, term);
  const i64 columns = weights.dense ? weights.count : BITS, n = ROWS * columns;
  const Dense part{{c.scratch<u64>(WORDS * n), n}, {c.scratch<u64>(WORDS * n), n}};
  auto blocks = [&](i64 threads) { return std::clamp<i64>(ceilDiv(threads, 4 * THREADS), 1, 8 * c.sms); };
  return {part,
          [=, &c, eta = extsAt(c, term["eta"]), pairs = weights.dense ? words : c.at<Pair>(term["sums"]), blocks = blocks(n / 2)] {
            layPairs<<<blocks, THREADS, 0, c.stream>>>(weights, eta, pairs, part, n / 2);
          },
          [=, &c, blocks = blocks(weights.count)](const Bound &bound) { spreadSwitched<<<blocks, THREADS, 0, c.stream>>>(weights, bound, folded, places); }};
}

INSTRUCTION(gather) {
  constexpr int SHARED = 8 * 16 * 32 * sizeof(uint4);
  CUDA(cudaFuncSetAttribute(sumColumns, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED));
  Pair *own = c.scratch<Pair>(BITS), *total = c.scratch<Pair>(BITS);
  std::vector<Step> steps{[=, &c] { CUDA(cudaMemsetAsync(own, 0, BITS * sizeof(Pair), c.stream)); }};
  for (const Json &term : j["terms"]) {
    const Weights weights(c, term);
    const Buffer &in = c.buffer(term["in"]);
    const Pair *words = c.at<Pair>(term["in"]);
    const u32 from = term["from"].num();
    REQUIRE(512l * (from + weights.count) <= wholeBytes(in) && !(weights.dense && in.units));
    if (weights.dense) {
      const i64 n = 32l * weights.count;
      steps.push_back([=, &c] { gatherDense<<<std::clamp<i64>(n / 1024, 1, 12 * c.sms), BITS, 0, c.stream>>>(weights.dense, words + 32l * from, n, own); });
      continue;
    }
    steps.push_back([=, &c, sums = c.at<Pair>(term["sums"]), runs = Runs32(c, in, 32)] {
      CUDA(cudaMemsetAsync(sums, 0, BITS * ROWS * sizeof(u64), c.stream));
      sumColumns<<<std::clamp<i64>(weights.count / 256, 1, 2 * c.sms), THREADS, SHARED, c.stream>>>(weights, (const uint4 *)words, runs, from, (u64 *)sums);
      gatherSums<<<32, BITS, 0, c.stream>>>(weights.left, sums, own);
    });
  }
  steps.push_back([=, &c, out = extsAt(c, j["out"])] {
    c.sumOverCards((Fe *)total, (const Fe *)own, BITS, SIZE_OF_G);
    putGathered<<<1, 127, 0, c.stream>>>(total, out);
  });
  return sequence(steps);
}

}  // namespace binary
