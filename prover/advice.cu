// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions advice and digitsum (spec/MACHINE.md, section 14).
#include "rounds.h"

namespace {

constexpr u128 HALF = u128(1) << 125, SIGNED = (u128(1) << 120) / 255 * 128;
constexpr int COEFS = 22, WARPS = 4, RUN = 64;  // A block takes so many places.
using Total = unsigned long long;

// A warp lays one place.
__global__ void layAdvice(u32 *out, const Fe *in, const Fe *prime, Fe offset) {
  const i64 i = (i64)blockIdx.x * blockDim.x + threadIdx.x, lane = i % 32;
  const u128 x = wide(in[i]), q = wide(*prime), forms[] = {x + wide(offset), x < HALF ? x : x < q ? x - q + 2 * HALF : 0};
#pragma unroll
  for (int w = 0; w < 8; w++) {
    u32 word = forms[w / 4] >> w % 4 * 32;
#pragma unroll
    for (int s = 1; s < 32; s *= 2) {  // transposes the warp's words
      const u32 low = ~0u / ((1u << s) + 1), other = __shfl_xor_sync(~0u, word, s);
      word = lane & s ? (word & ~low) | (other >> s & low) : (word & low) | (other << s & ~low);
    }
    out[i / 32 * 256 + 32 * w + lane] = word;
  }
}

__device__ u32 digit(u128 x, int d) { return u32(x >> 16 * d) & 65535; }

// Each coefficient has one total for the low halves of its summands, and one for the high halves.
__global__ void __launch_bounds__(32 * WARPS) sumDigits(Total *totals, const Fe *in, const Fe *wa, const Fe *wl, Fe offset) {
  const int lane = threadIdx.x % 32, A = gridDim.x * RUN;
  u64 own[COEFS - 7] = {}, all[COEFS] = {};
  for (int a = blockIdx.x * RUN + threadIdx.x / 32; a < (blockIdx.x + 1) * RUN; a += WARPS) {
    const u128 x = wide(in[32 * ((i64)blockIdx.y * A + a) + lane]) + wide(offset), w = wide(wa[a]);
#pragma unroll
    for (int i = 0; i < 64; i++) own[i / 8 + i % 8] += (u64)digit(x, i / 8) * digit(w, i % 8);
  }
  const u128 w = wide(wl[lane]);
#pragma unroll
  for (int i = 0; i < 8 * (COEFS - 7); i++) all[i / 8 + i % 8] += own[i / 8] * digit(w, i % 8);
#pragma unroll
  for (int i = 0; i < 2 * COEFS; i++) {
    Total sum = u32(all[i / 2] >> i % 2 * 32);
    for (int s = 1; s < 32; s *= 2) sum += __shfl_xor_sync(~0u, sum, s);
    if (!lane) atomicAdd(totals + 2 * COEFS * blockIdx.y + i, sum);
  }
}

__global__ void joinHalves(Fe *out, const Total *totals) {
  const int i = blockIdx.x * COEFS + threadIdx.x;
  out[i] = narrow(totals[2 * i] + ((u128)totals[2 * i + 1] << 32));
}

Fe offsetOf(const Json &j) { return narrow(j["signed"].flag() ? SIGNED : 0); }

}  // namespace

INSTRUCTION(advice) {
  std::vector<std::tuple<u32 *, const Fe *, i64, Fe>> sections;
  i64 first = 0;
  for (const Json &section : j["sections"]) {
    const i64 n = c.buffer(section["in"]).n;
    REQUIRE(n > 0 && n % 256 == 0);
    sections.emplace_back(c.at<u32>(j["out"]) + 8 * first, c.at<Fe>(section["in"]), n, offsetOf(section));
    first += n;
  }
  REQUIRE(8 * first == c.buffer(j["out"]).n);
  return [=, &c, q = c.at<Fe>(j["q"])] {
    for (auto [out, in, n, offset] : sections) layAdvice<<<n / 256, 256, 0, c.stream>>>(out, in, q, offset);
  };
}

INSTRUCTION(digitsum) {
  const i64 chunks = j["chunks"].num(), A = j["A"].num();
  REQUIRE(chunks > 0 && chunks < 1 << 16 && A > 0 && A % RUN == 0);
  Total *totals = c.scratch<Total>(2 * COEFS * chunks);
  return [=, &c, out = c.at<Fe>(j["out"]), in = c.at<Fe>(j["in"]), wa = c.at<Fe>(j["wa"]), wl = c.at<Fe>(j["wl"]), offset = offsetOf(j)] {
    CUDA(cudaMemsetAsync(totals, 0, 2 * COEFS * chunks * sizeof(Total), c.stream));
    sumDigits<<<dim3(A / RUN, chunks), 32 * WARPS, 0, c.stream>>>(totals, in, wa, wl, offset);
    joinHalves<<<chunks, COEFS, 0, c.stream>>>(out, totals);
  };
}
