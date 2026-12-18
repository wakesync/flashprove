// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions of the one-time proof: limbs, count and products (spec/MACHINE.md, section 16).
#include "limbs.cuh"
#include "views.h"

namespace {

constexpr int BLOCK = 256;

__device__ __forceinline__ i64 thread() { return (i64)blockIdx.x * BLOCK + threadIdx.x; }

__global__ void limbsKernel(i8 *out, Numbers in, i64 n, int limbs, int width) {
  if (thread() >= n) return;
  i128 x = toSigned(in[thread()]);
  u128 size = x < 0 ? -x : x;
  for (int k = 0; k < limbs; k++, size >>= width) out[k * n + thread()] = size & ((1 << width) - 1);
}

// Each block has counts of its own.
__global__ void countKernel(u32 *counts, Numbers in, i64 n, const Fe *values, int m) {
  for (i64 i = thread(); i < n; i += (i64)gridDim.x * BLOCK) {
    u128 x = in.bf16.is ? ((const u16 *)in.p)[i] : wide(in[i]);
    int at = 0;
    for (int left = m; left > 1; left -= left / 2) at += left / 2 * (wide(values[at + left / 2]) <= x);
    atomicAdd(counts + (i64)blockIdx.x * m + at, 1);
  }
}

__global__ void totalKernel(Fe *out, const u32 *counts, int blocks, int m) {
  if (thread() >= m) return;
  u64 total = 0;
  for (i64 block = 0; block < blocks; block++) total += counts[block * m + thread()];
  out[thread()] += Fe{total};
}

// So many neighbouring lanes share a run.
__global__ void productsKernel(Fe *out, Numbers in, i64 n, i64 run, int lanes, const Fe *point) {
  i64 i = min(thread() / lanes, n - 1), lane = threadIdx.x % lanes;
  auto entry = [&](i64 k) {
    if (!in.bf16.is) return in[i * run + k];
    Limb limb(((const u16 *)in.p)[i * run + k]);
    return point[1 + limb.number] * fromSigned(limb.value);
  };
  Fe x = *point, product = x - entry(lane);
  for (i64 k = lane + lanes; k < run; k += lanes) product *= x - entry(k);
  for (int mask = 1; mask < lanes; mask *= 2) product *= shuffleXor(product, mask);
  if (thread() == i * lanes) out[i] = product;
}

}  // namespace

INSTRUCTION(limbs) {
  View out = c.view(j["out"]);
  Numbers in = Numbers::of(c.view(j["in"]));
  i64 n = j["n"].num(), width = j["width"].num();
  REQUIRE(out.b->digits == 1 && width < 8);
  return [=, &c] { limbsKernel<<<ceilDiv(n, BLOCK), BLOCK, 0, c.stream>>>((i8 *)out.p, in, n, out.b->n / n, width); };
}

INSTRUCTION(count) {
  Fe *out = c.at<Fe>(j["out"]), *values = c.at<Fe>(j["values"]);
  Numbers in = Numbers::of(c.view(j["in"]));
  i64 n = j["n"].num(), m = j["m"].num(), blocks = std::min<i64>(ceilDiv(n, 64 * BLOCK), 8 * c.sms);
  u32 *counts = c.scratch<u32>(blocks * m);
  return [=, &c] {
    CUDA(cudaMemsetAsync(counts, 0, blocks * m * sizeof *counts, c.stream));
    countKernel<<<blocks, BLOCK, 0, c.stream>>>(counts, in, n, values, m);
    totalKernel<<<ceilDiv(m, BLOCK), BLOCK, 0, c.stream>>>(out, counts, blocks, m);
  };
}

// Long runs take two steps. The second has the point 0 and an even number of factors.
INSTRUCTION(products) {
  Fe *out = c.at<Fe>(j["out"]), *point = c.at<Fe>(j["x"]);
  Numbers in = Numbers::of(c.view(j["in"]));
  i64 n = j["n"].num(), run = j["run"].num(), pieces = ceilDiv(run, 1 << 12);
  REQUIRE(run == 1ll << ceilLog2(run));
  Fe *between = pieces > 1 ? c.scratch<Fe>(n * pieces) : out;
  const Fe *zero = c.constant(std::vector{Fe{0}});
  return [=, &c] {
    auto step = [&](Fe *to, Numbers from, i64 count, i64 length, const Fe *x) {
      int lanes = std::clamp<i64>(length / 8, 1, 32);
      productsKernel<<<ceilDiv(count * lanes, BLOCK), BLOCK, 0, c.stream>>>(to, from, count, length, lanes, x);
    };
    step(between, in, n * pieces, run / pieces, point);
    if (pieces > 1) step(out, {between, 0, 0}, n, pieces, zero);
  };
}
