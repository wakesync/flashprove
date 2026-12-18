// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Evaluates large blocks (blocks.cuh) where they lie. A line of the product is a group of places, which lie a stride apart.
#include "../functions/ints/contract.cuh"
#include "blocks.cuh"
#include "limbs.cuh"
#include "sides.h"

namespace {

constexpr u32 WIDTH = 512, GROUP = 64, POINTS = 8, LEAST = 512;

// Dims that count as one in memory, the fastest first.
struct Level {
  u32 count = 1, dims = 0, n[Gathered::DIMS], to[Gathered::DIMS];
  i64 stride = 16;

  HD u32 group(u32 i) const {
    u32 at = 0;
    for (u32 d = 0; d < dims; i /= n[d++]) at += i % n[d] * to[d];
    return at;
  }
};

struct Evaluation {
  using Shape = cute::tuple<int, int, cute::tuple<int, int>, cute::tuple<int, int>>;
  using Tile = cute::tuple<cute::_256, cute::Int<16 * POINTS>, cute::tuple<cute::_128, cute::_1>>;
  using Cluster = cute::tuple<cute::_2, cute::_1, cute::_1>;
  using StrideA = cute::tuple<i64, cute::tuple<cute::_1, i64>, cute::tuple<i64, i64>>;
  using StrideB = cute::tuple<i64, cute::tuple<cute::_1, i64>, cute::tuple<cute::_0, cute::_0>>;
  using SwizzleA = cute::GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = void;

  Fe *out;  // on (group, point)
  Level levels[3];
  Fe scale;
  u32 t;

  template <class S, class T> __device__ __forceinline__ void operator()(const S &sums, T tile, int thread) const {
    const u32 row = 256 * cute::get<0>(tile) + thread / 2 % 2 * 128 + thread / 32 * 16 + thread % 2 * 8 + thread % 32 / 4;
    const i64 group = levels[0].group(row) + levels[1].group(cute::get<3, 0>(tile)) + levels[2].group(cute::get<3, 1>(tile));
#pragma unroll
    for (int v = 0; v < POINTS; v++) {
      SteppedSums total;
      auto &w = total.word;
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const int i = 8 * (k / 2 * POINTS + v) + k % 2 * 2;
        w[k] = ofBytes(sums(i), sums(i + 1), sums(i + 4), sums(i + 5));
      }
      trade(w[0], w[1], 1), trade(w[2], w[3], 1), trade(w[0], w[2], 2), trade(w[1], w[3], 2);
      if (const u32 q = POINTS * cute::get<1>(tile) + v; row < levels[0].count && q < t) out[group * t + q] += scale * total.value();
    }
  }
};

// The digits of x^i, in the order that leaves a lane one word of each sum.
__global__ void spellPowers(i8 *powers, const Fe *points) {
  const u32 first = 16 * (blockIdx.x * 256 + threadIdx.x);
  const Fe x = points[blockIdx.y];
  Fe y = power(x, first);
  u128 digits[16];
#pragma unroll
  for (int i = 0; i < 16; i++, y *= x) digits[i] = signedDigits(y);
#pragma unroll
  for (int k = 0; k < 16; k++) {
    u32 bytes[4] = {};
#pragma unroll
    for (int i = 0; i < 16; i++) bytes[i / 4] |= u32(digits[i] >> 8 * k & 255) << i % 4 * 8;
    *(uint4 *)(powers + (16ll * blockIdx.y + k / 4 * 2 + k / 2 % 2 * 8 + k % 2) * GROUP * WIDTH + first) = {bytes[0], bytes[1], bytes[2], bytes[3]};
  }
}

// A block adds up a row's groups at eight points.
__global__ void addGroups(Fe *values, const Fe *sums, const Fe *points, u32 t, u32 groups) {
  __shared__ Fe parts[32][8];
  const u32 q = min(8 * blockIdx.x + threadIdx.x % 8, t - 1), part = threadIdx.x / 8, each = (groups + 31) / 32;
  const Fe step = power(points[q], GROUP * WIDTH);
  Fe total{};
  for (u32 g = min((part + 1) * each, groups); g-- > part * each;) total = mulAdd(total, step, sums[((i64)blockIdx.y * groups + g) * t + q]);
  parts[part][threadIdx.x % 8] = total;
  __syncthreads();
  if (part || 8 * blockIdx.x + threadIdx.x >= t) return;
  const Fe jump = power(step, each);
  total = {};
  for (int k = 32; k--;) total = mulAdd(total, jump, parts[k][threadIdx.x]);
  values[blockIdx.y * t + q] += total;
}

// The largest first. None if the block doesn't suit.
std::vector<Level> levelsOf(const Gathered &b) {
  const u32 low = b.dims - 1;
  if (!b.dims || b.odd || b.len % 128 || b.to[low] != 1 || (b.n[low] | b.first) % GROUP) return {};
  std::vector<std::tuple<i64, u32, u32>> dims;
  for (u32 d = 0; d < b.dims; d++) {
    if (b.s[d] % 16 || (d < low && b.to[d] % GROUP)) return {};
    dims.push_back(d < low ? std::tuple(b.s[d], b.n[d], b.to[d] / GROUP) : std::tuple(b.s[d] * GROUP, b.n[d] / GROUP, 1u));
  }
  std::ranges::sort(dims);
  std::vector<Level> levels;
  for (auto [s, n, to] : dims) {
    if (levels.empty() || levels.back().count * levels.back().stride != s) levels.push_back({.stride = s});
    Level &l = levels.back();
    l.n[l.dims] = n, l.to[l.dims++] = to, l.count *= n;
  }
  std::ranges::sort(levels, std::greater(), &Level::count);
  if (levels.size() > 3) return {};
  levels.resize(3);
  return levels;
}

}  // namespace

std::vector<Gathered> Blocks::takeLarge(Card &c) {
  std::vector<Gathered> large;
  auto suits = [&](const std::vector<Level> &levels) { return levels.size() && (levels[0].count >= LEAST || c.toy()); };
  if (width == WIDTH && len % (GROUP * WIDTH) == 0) std::erase_if(blocks, [&](auto &b) { return suits(levelsOf(b)) && (large.push_back(b), true); });
  measureRows();
  return large;
}

Step Blocks::evaluate(Card &c, const std::vector<Gathered> &large, u32 t, const Fe *points, Fe *values) const {
  if (large.empty()) return [] {};
  const u32 groups = len / (GROUP * WIDTH), count = std::ranges::max(large, {}, &Gathered::last).last / GROUP / groups + 1;
  Fe *sums = c.scratch<Fe>((i64)count * groups * t);
  i8 *powers = c.scratch<i8>(16l * t * GROUP * WIDTH);
  std::vector<std::pair<int, Step>> products;  // One block's product fills the end of another's.
  for (const Gathered &b : large)
    for (u32 d = 0; d < b.digits; d++) {
      const auto l = levelsOf(b);
      products.emplace_back((&b - &large[0]) % Sides::SLOW, ints::Contraction<Evaluation>::prepare(
          c, {sums + (i64)b.first / GROUP * t, {l[0], l[1], l[2]}, narrow((u128)1 << 8 * d), t}, {l[0].count, 16 * t, {b.len, GROUP}, {l[1].count, l[2].count}},
          b.p + d * b.digitStride, {l[0].stride, {{}, b.s[b.dims - 1]}, {l[1].stride, l[2].stride}}, powers, {GROUP * WIDTH, {{}, WIDTH}, {}},
          {1, cutlass::gemm::kernel::detail::RasterOrderOptions::AlongN}));
    }
  return [=, &c, &sides = c.state<Sides>()] {
    CUDA(cudaMemsetAsync(sums, 0, sizeof(Fe) * count * groups * t, c.stream));
    spellPowers<<<dim3(GROUP * WIDTH / 4096, t), 256, 0, c.stream>>>(powers, points);
    sides.fork(c);
    for (auto &[side, product] : products) sides.run(c, side, product);
    sides.join(c);
    addGroups<<<dim3(ceilDiv(t, 8), count), 256, 0, c.stream>>>(values, sums, points, t, groups);
  };
}
