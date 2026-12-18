// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products against term by term sums, on made-up values. With sizes it also times them.
//
//   make build/exact_product && build/exact_product [moduli rows inputs outputs kind ...]    or hybrid_product, which has squares
#include <cstdarg>
#include <cstdio>

#include "../functions/exact/product.cuh"
#include "../third_party/splitmix64/mix.h"

using namespace exact;

// Just enough of the runtime.
static std::vector<void *> taken;
void fail(const char *format, ...) {
  va_list args;
  va_start(args, format), vfprintf(stderr, format, args), cudaDeviceSynchronize();
  exit(1);
}
void *Card::scratchBytes(size_t bytes) {
  CUDA(cudaMalloc(&taken.emplace_back(), bytes));
  return taken.back();
}
void *Card::scratchApart(size_t bytes) { return scratchBytes(bytes); }
const void *Card::constantBytes(const void *data, size_t bytes) {
  CUDA(cudaMemcpy(scratchBytes(bytes), data, bytes, cudaMemcpyDefault));
  return taken.back();
}

// Kinds: normal, neurons, 24 binades, 60 binades and zeros, any, subnormal, the largest, one value a row, rare tiny ones.
constexpr int KINDS = 9;
__global__ void fill(u16 *out, i64 n, int width, int kind, u64 seed) {
  const i64 i = blockIdx.x * 256ll + threadIdx.x;
  auto next = [state = (seed << 40) + i * 16]() mutable { return u32(mix(state++) >> 32); };
  auto normal = [&] { return (float)normcdfinv((next() + .5) / 0x1p32); };
  float x = normal();
  if (kind == 1) x = 2 * x - 1, x = x / (1 + expf(-x)) * normal();
  if (kind == 2) x = ldexpf(x, next() % 24);
  if (kind == 3) x = ldexpf(x, next() % 60) * (next() % 2);
  if (kind == 8 && next() % 300 == 0) x = ldexpf(x, -int(next() % 40));
  const u32 bits = next();
  if (i < n) out[i] = kind == 4 ? next() % 0x7f80 | (bits & 0x8000) : kind == 5 ? bits & 0x80ff : kind == 6 ? 0xff7f : kind == 7 ? 0x3000 + i / width % 999 : __float_as_uint(x) >> 16;
}

#ifdef HYBRID
// The cells of squares, for sums a little off these numbers.
__global__ void toCells(u16 *x, u8 *keys, i64 n) {
  const i64 i = blockIdx.x * 256ll + threadIdx.x;
  if (i >= n) return;
  Long sum(fromBf16(x[i]) * numberOf<1>(4096 + i * 2654435761 % 61, -12));
  const Cell cell = takeCell(SQUARE, sum);
  x[i] = cell.n, keys[i] = cell.key;
}
#endif

template <int MODULI> __global__ void compare(Sums<MODULI> sums, int step, u32 *counts) {
  const i64 row = blockIdx.y * step, j = blockIdx.x * 128 + threadIdx.x, K = sums.w.inputs;
  typename Sums<MODULI>::Sum four[4];
  const bool lacking = sums.load(row, j & ~3, four) >> j % 4 & 1;
  Long total;
  sums.addWhole(total, row, j);
  if (!lacking) total = Long(four[j % 4]);
  i64 limbs[52] = {};
  for (int k = 0; k < sums.w.k && j < sums.w.n; k++) {
    const u32 x = sums.x[row * K + k];
    const auto a = IF_HYBRID(MODULI == SQUARED ? valueOf(SQUARE, {((u8 *)sums.gain)[row * K + k], int(x)}) :) fromBf16(x) * fromBf16(MODULI == NORMED ? sums.gain[k] : 0x3f80);
    const auto term = a * fromBf16(sums.w.p[j * K + k]);
    limbs[(term.e + 400) / 16] -= i64((u64)term.m.w[1] << 32 | term.m.w[0]) << (term.e + 400) % 16;
  }
  for (int l = 0; l < 52; l++) total.add(limbs[l], 16 * l - 400);
  if (!total.zero()) atomicAdd(counts, 1);
  if (lacking) atomicAdd(counts + 1, 1);
  atomicAdd(counts + 2, 1);
}

template <int MODULI> void test(Card &c, int m, int k, int n, int inputs, int weights, u32 *counts, bool timed) {
  auto made = [&](i64 rows, int kind) {
    u16 *p = c.scratch<u16>(rows * k);
    fill<<<ceilDiv(rows * k, 256), 256>>>(p, rows * k, k, kind, taken.size());
    return p;
  };
  const u16 *x = made(m, inputs), *gain = made(MODULI == SQUARED ? m : 1, weights);
  if (weights < 2) fill<<<ceilDiv(k, 256), 256>>>((u16 *)gain, k, ceilDiv(k, 384), 7, 0);
  IF_HYBRID(if (MODULI == SQUARED) toCells<<<ceilDiv((i64)m * k, 256), 256>>>((u16 *)x, (u8 *)gain, (i64)m * k);)
  Matrix all(made(n, weights), k, n);
  if (!timed && inputs % 2) all.k -= 24, all.n -= 5;
  const Weights w(c, {all.lines(0, n / 2), all.lines(n / 2, n / 2)});
  Product<MODULI> product(c, m, k, n + 128);
  product.prepare(w), product.multiply(w, x, gain, m);
  for (int part = 0, step = timed ? 97 : 1; part < 2; part++) compare<<<dim3(n / 256 + 1, ceilDiv(m, step)), 128>>>(product.sums(w, part, x, gain), step, counts);
  CUDA(cudaGetLastError()), CUDA(cudaDeviceSynchronize());
  if (counts[0]) fail("%d moduli, kinds %d and %d: %u sums differ\n", MODULI, inputs, weights, counts[0]);
  auto time = [&](auto f) {
    cudaEvent_t ends[2];
    for (auto &end : ends) {
      for (int i = 0; i < 40; i++) f();
      CUDA(cudaEventCreate(&end)), CUDA(cudaEventRecord(end));
    }
    float ms;
    CUDA(cudaDeviceSynchronize()), CUDA(cudaEventElapsedTime(&ms, ends[0], ends[1]));
    return ms * 1e9 / 40 / n;
  };
  if (timed) printf("%d moduli, %d x %d x %d: %.2f ps a weight, ", MODULI, m, k, n, time([&] { product.prepare(w); }) / k);
  if (timed) printf("%.1f ps an output\n", time([&] { product.multiply(w, x, gain, m); }) / m);
  for (; !taken.empty(); taken.pop_back()) CUDA(cudaFree(taken.back()));
}

int main(int argc, char **argv) {
  static Card c{0, 1, 132};
  u32 *counts;
  CUDA(cudaMallocManaged(&counts, 12)), CUDA(cudaMemset(counts, 0, 12));
  auto under = [](int moduli) { return moduli == PLAIN ? test<PLAIN> : IF_HYBRID(moduli == SQUARED ? test<SQUARED> :) test<NORMED>; };
  for (int i = 0; argc == 1 && i < (2 + MORE) * KINDS * KINDS; i++) under(PLAIN + i / KINDS / KINDS)(c, i % KINDS == 7 ? 130 : 9, 400, 176, i % KINDS, i / KINDS % KINDS, counts, false);
  for (char **a = argv + 1; a + 4 < argv + argc; a += 5) under(atoi(a[0]))(c, atoi(a[1]), atoi(a[2]), atoi(a[3]), atoi(a[4]), 0, counts, true);
  printf("%u sums equal, %u of them long\n", counts[2], counts[1]);
}
