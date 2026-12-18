// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions unroll, weigh, windows and raise (spec/MACHINE.md, section 12).
#include "machine.h"

namespace {

__device__ i64 thread() { return blockIdx.x * 256ll + threadIdx.x; }

__global__ void unrollBytes(void *out, const u8 *in, i64 n, bool bits) {
  if (const i64 i = thread(); i < n && bits) ((u8 *)out)[i] = in[i / 8] >> i % 8 & 1;
  else if (i < n) ((u32 *)out)[i] = in[i];
}

// Eight threads share a run.
__global__ void weighRuns(Fe *out, const u8 *in, const Fe *w, i64 n, int len) {
  const i64 j = thread() / 8;
  const int bit = threadIdx.x % 8;
  Fe sum{};
  for (int i = 0; i < len && j < n; i++)
    if (in[j * len + i] >> bit & 1) sum += w[8 * i + bit];
  for (int s = 1; s < 8; s *= 2) sum += Fe{__shfl_xor_sync(~0u, sum.lo, s), __shfl_xor_sync(~0u, sum.hi, s)};
  if (j < n && !bit) out[j] = sum;
}

__device__ u32 ternary(u32 x) {
  u32 y = 0;
  for (int b = 7; b--;) y = 3 * y + (x >> b & 1);
  return y;
}

// A warp makes one word.
__global__ void layWindows(u32 *out, const u8 *in, int len) {
  const u32 word = thread() / 32, j = word / 128 * 32 + threadIdx.x % 32;
  const u32 bits = __ballot_sync(~0u, in[(ternary(word % 128) + ternary(j % 128)) * len + j / 1024] >> j / 128 % 8 & 1);
  if (threadIdx.x % 32 == 0) out[word] = bits;
}

__global__ void layPanes(u8 *out, const u8 *in, u32 n, bool each, int card, int cards) {
  const u32 i = thread(), k = each ? i % 192 : i / n, c = each ? i / 192 * cards + card : i % n, len = ceilDiv(each ? n * cards : n, 512);
  if (i < 192 * n) out[i] = in[(k % 12 / 4 * 729 + ternary(k / 12 * 4 + k % 4) + ternary(c % 64)) * len + c / 512] >> c / 64 % 8 & 1;
}

// A block takes one group of one chunk, and a thread four rows at a time.
__global__ void __launch_bounds__(320) raiseSums(Fe *out, const i8 *in, i64 digitStride, int digits, const i8 *mix, int R, int pitch) {
  __shared__ unsigned long long totals[12];
  if (threadIdx.x < 12) totals[threadIdx.x] = 0;
  __syncthreads();
  int low[12] = {}, high[12] = {};
  in += blockIdx.x * 10ll * R, mix += blockIdx.x % 16 * 120 * pitch;
  for (int i = 4 * threadIdx.x; i < 10 * R; i += 4 * 320) {
    int x[4];
#pragma unroll
    for (int d = 0; d < 4; d++) x[d] = d < digits ? *(const int *)(in + d * digitStride + i) : 0;
#pragma unroll
    for (int k = 0; k < 12; k++) {
      const int bits = *(const int *)(mix + (10 * k + i / R) * pitch + i % R);
      low[k] += __dp4a(x[0], bits, 256 * __dp4a(x[1], bits, 0)), high[k] += __dp4a(x[2], bits, 256 * __dp4a(x[3], bits, 0));
    }
  }
#pragma unroll
  for (int k = 0; k < 12; k++) {
    const i64 sum = __reduce_add_sync(~0u, low[k]) + 65536ll * __reduce_add_sync(~0u, high[k]);
    if (threadIdx.x % 32 == 0) atomicAdd(totals + k, sum);
  }
  __syncthreads();
  if (threadIdx.x < 12) out[12 * blockIdx.x + threadIdx.x] = fromSigned((i64)totals[threadIdx.x]);
}

}  // namespace

INSTRUCTION(unroll) {
  const i64 n = j["n"].num();
  return [=, &c, out = c.at<void>(j["out"]), in = c.at<u8>(j["in"]), bits = j["width"].num() == 1] {
    if (n) unrollBytes<<<ceilDiv(n, 256), 256, 0, c.stream>>>(out, in, n, bits);
  };
}

INSTRUCTION(weigh) {
  const i64 n = j["n"].num();
  return [=, &c, out = c.at<Fe>(j["out"]), in = c.at<u8>(j["in"]), w = c.at<Fe>(j["w"]), len = j["len"].num()] {
    if (n) weighRuns<<<ceilDiv(n, 32), 256, 0, c.stream>>>(out, in, w, n, len);
  };
}

INSTRUCTION(windows) {
  const i64 n = c.buffer(j["out"]).n;
  if (c.buffer(j["out"]).kind == Buffer::Int)
    return [=, &c, out = c.at<u8>(j["out"]), in = c.at<u8>(j["in"]), each = c.buffer(j["out"]).each] {
      layPanes<<<ceilDiv(n, 256), 256, 0, c.stream>>>(out, in, n / 192, each, c.id, c.cards);
    };
  REQUIRE(n % 1024 == 0);
  return [=, &c, out = c.at<u32>(j["out"]), in = c.at<u8>(j["in"])] { layWindows<<<n / 2, 256, 0, c.stream>>>(out, in, n / 1024); };
}

INSTRUCTION(raise) {
  const Buffer &L = c.buffer(j["in"]);
  const int R = roundUp(j["R"].num(), 16), pitch = j["pitch"].num();
  REQUIRE(R <= pitch && R <= 4096 && pitch % 4 == 0 && L.n % 4 == 0 && L.digits <= 4);
  return [=, &c, out = c.at<Fe>(j["out"]), in = c.at<i8>(j["in"]), mix = c.at<i8>(j["mix"]), n = L.n, digits = L.digits, chunks = j["chunks"].num()] {
    raiseSums<<<16 * chunks, 320, 0, c.stream>>>(out, in, n, digits, mix, R, pitch);
  };
}
