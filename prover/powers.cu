// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction powers: out[i] = sum over q of w[q] x_q^i.
//
// Write i = row x 2^low + column. If the x_q are n-th roots of unity and n = 2^(levels + low), their 2^low-th powers
// take only 2^levels values. So each column adds up w[q] x_q^column in one bucket for each value, and a transform
// of the buckets gives its rows. Other points all go into one bucket.
// If there are many of those, a product of byte matrices does it.
#include "gemm.h"
#include "limbs.cuh"
#include "ntt.h"

using namespace ntt;

namespace {

struct Job {
  Fe *out;
  const Fe *w, *x;
  Twiddles twiddle;
  const u32 *pos;
  i64 first, len;  // of the exponents
  int t, add, levels, low;
  int finer, card;  // the exponent is really 2^finer i + card
  // w[q] x_q^column = fine[column mod 2^fineBits] x coarse[column div 2^fineBits] / 2^128, with both tables in
  // the "pitch" entries of point q.
  Fe *tables;
  int fineBits, pitch;
  int *head, *next;  // the buckets, as linked lists that end in -1
};

// With positions, x holds the roots of unity of order 2, 4, 8, ...
__global__ void tablesKernel(Job job) {
  int q = blockIdx.x;
  Fe x = job.pos ? Fe{1} : job.x[q];
  u32 pos = job.pos ? job.pos[q] : 0;
  if (job.pos) {
    if (pos >> threadIdx.x % 32 & 1) x = job.x[threadIdx.x % 32];
#pragma unroll 1
    for (int mask = 16; mask; mask /= 2) x *= shuffleXor(x, mask);
  }
  const Fe w = job.w[q] * power(x, job.card);
  x = power(x, 1 << job.finer), pos >>= job.finer;
  int i = blockIdx.y * blockDim.x + threadIdx.x, coarse = i - (1 << job.fineBits);
  if (i == 0) job.next[q] = atomicExch(job.head + (job.levels ? __brev(pos >> job.low) >> (32 - job.levels) : 0), q);
  if (i >= job.pitch) return;
  Fe product = coarse < 0 ? Fe{WRAP} : w;
  for (u64 e = coarse < 0 ? i : job.first + ((u64)coarse << job.fineBits); e; e /= 2, x *= x) product *= e & 1 ? x : Fe{1};
  job.tables[(i64)q * job.pitch + i] = product;
}

template <int Bits> __global__ void __launch_bounds__(tileThreads(Bits), 3) powersKernel(Job job) {
  extern __shared__ Fe tile[];
  int columnBits = Bits - job.levels;
  auto columnOf = [&](u32 i) { return blockIdx.x << columnBits | (i & ((1 << columnBits) - 1)); };

  for (u32 i = threadIdx.x; i < 1u << Bits; i += blockDim.x) {
    u32 fine = columnOf(i) & ((1 << job.fineBits) - 1), coarse = (1 << job.fineBits) + (columnOf(i) >> job.fineBits);
    Long sum{};
    for (int q = job.head[i >> columnBits]; q >= 0; q = job.next[q]) {
      const Fe *table = job.tables + (i64)q * job.pitch;
      sum = sum + montgomery(table[fine], table[coarse]);
    }
    shorten<1>(&sum, [&](int) -> Fe & { return tile[padded(i)]; });
  }

  transform<Bits, true>(tile, Bits, columnBits, 0, job.twiddle);

  for (u32 first = threadIdx.x; first < 1u << Bits; first += 8 * blockDim.x) {
    i64 place[8];
    Fe old[8];
#pragma unroll
    for (int k = 0; k < 8; k++) {
      u32 i = first + k * blockDim.x, row = __brev(i << (32 - Bits)) & ((1 << job.levels) - 1);
      place[k] = (u64)columnOf(i) >> job.low ? job.len : (i64)row << job.low | columnOf(i);
      old[k] = job.add && place[k] < job.len ? job.out[place[k]] : Fe{};
    }
#pragma unroll
    for (int k = 0; k < 8; k++)
      if (place[k] < job.len) job.out[place[k]] = old[k] + canonical(tile[padded(first + k * blockDim.x)]);
  }
}

constexpr int FINE = 1024, LOT = 512;  // columns, and rows in one product

// Row i of left has the digits of coarse[i] at all points. Row (i, k) of right has digit k of 256^a fine[i] / 2^128 for digit a.
__global__ void layDigits(Job job, u128 *left, u128 *right) {
  const int q = blockIdx.x, i = blockIdx.y * blockDim.x + threadIdx.x;
  if (i >= job.pitch) return;
  Fe x = job.tables[(i64)q * job.pitch + i];
  if (i >= FINE) return void(left[i64(i - FINE) * job.t + q] = signedDigits(x));
  u128 rows[16] = {};
  x *= inverse(Fe{WRAP});
#pragma unroll 1
  for (int a = 0; a < 16; a++, x *= Fe{256}) {
    const u128 digits = signedDigits(x);
#pragma unroll
    for (int k = 0; k < 16; k++) rows[k] = rows[k] >> 8 | digits >> 8 * k << 120;
  }
#pragma unroll
  for (int k = 0; k < 16; k++) right[(16 * i + k) * job.t + q] = rows[k];
}

__global__ void joinSums(Fe *out, const int4 *sums, i64 n, bool add) {
  const i64 i = blockIdx.x * 256ll + threadIdx.x;
  if (i < n) out[i] = joinDigits(sums + 4 * i) + (add ? out[i] : Fe{});
}

Step byProducts(Card &c, Job job) {
  const i64 rows = roundUp(ceilDiv(job.len, FINE), LOT), K = 16 * job.t;
  job.fineBits = ceilLog2(FINE), job.pitch = FINE + rows;
  job.tables = c.scratch<Fe>((i64)job.t * job.pitch);
  job.head = c.scratch<int>(1 + job.t), job.next = job.head + 1;
  u128 *left = c.scratch<u128>(rows * job.t), *right = c.scratch<u128>(FINE * K);
  i32 *sums = c.scratch<i32>(16 * FINE * LOT);
  const Gemm *product = Gemm::prepare(c, {LOT, 16 * FINE, K});
  return [=, &c, workspace = product->ownWorkspace(c)] {
    tablesKernel<<<dim3(job.t, ceilDiv(job.pitch, 64)), 64, 0, c.stream>>>(job);
    layDigits<<<dim3(job.t, ceilDiv(job.pitch, 64)), 64, 0, c.stream>>>(job, left, right);
    for (i64 row = 0; row < rows; row += LOT) {
      product->run(left + row * job.t, right, sums, c.stream, workspace);
      joinSums<<<FINE * LOT / 256, 256, 0, c.stream>>>(job.out + row * FINE, (const int4 *)sums, job.len - row * FINE, job.add);
    }
  };
}

}  // namespace

INSTRUCTION(powers) {
  Job job = {c.at<Fe>(j["out"]), c.at<Fe>(j["w"])};
  job.len = j["len"].num(), job.t = j["t"].num(), job.add = j["add"].flag();
  i64 skipped = j["share"].type == Json::Number ? j["share"].num() : 0;
  REQUIRE(!j.has("share") || (job.len - skipped) % c.cards == 0);
  if (j.has("share")) job.len = (job.len - skipped) / c.cards, job.first = skipped + c.id * job.len, job.out += job.first;
  if (j["woven"].flag()) job.finer = ceilLog2(c.cards), job.card = c.id;
  job.low = ceilLog2(job.len);
  if (!job.len) return {};
  if (j.has("pos")) {
    static const auto roots = [] {
      std::vector<Fe> all;
      for (int k = 1; k <= 32; k++) all.push_back(rootOfUnity(1ull << k));
      return all;
    }();
    job.pos = c.at<u32>(j["pos"]), job.x = c.constant(roots);
    if (i64 n = j["n"].num() >> job.finer; job.len <= n && job.len * job.t > 8 * n) {
      job.levels = std::min({ceilLog2(job.t), ceilLog2(n), 9}), job.low = ceilLog2(n) - job.levels;
      job.twiddle = twiddles(c, 1 << job.levels);
    }
  } else {
    job.x = c.at<Fe>(j["x"]);
  }
  if (!job.levels && job.t >= 16 && job.t <= 1024 && job.len >= FINE * LOT) return byProducts(c, job);
  int bits = job.levels + job.low < 20 ? SMALL : LARGE, columnBits = bits - job.levels;
  i64 blocks = ceilDiv(std::min(job.len, (i64)1 << job.low), 1 << columnBits);
  job.fineBits = ceilLog2(blocks << columnBits) / 2;
  job.pitch = (1 << job.fineBits) + roundUp(ceilDiv(blocks << columnBits, 1 << job.fineBits), 8);
  job.tables = c.scratch<Fe>((i64)job.t * job.pitch);
  job.head = c.scratch<int>((1 << job.levels) + job.t), job.next = job.head + (1 << job.levels);
  auto kernel = bits == SMALL ? powersKernel<SMALL> : powersKernel<LARGE>;
  CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, tileBytes(bits)));

  return [=, &c] {
    CUDA(cudaMemsetAsync(job.head, -1, sizeof(int) << job.levels, c.stream));
    if (job.t) tablesKernel<<<dim3(job.t, ceilDiv(job.pitch, 64)), 64, 0, c.stream>>>(job);
    kernel<<<blocks, tileThreads(bits), tileBytes(bits), c.stream>>>(job);
  };
}
