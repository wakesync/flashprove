// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A norm's factor, and the words that show it (CALLS.md).
#include "numbers.cuh"

namespace exact {
namespace {

constexpr int NORM_BITS = 14, STEPS = 224;
using Total = Words<18>;

struct NormWords {
  u32 mantissa, spare;
  Words<7> step, costep;
  Words<8> factor;
  Words<15> low, high;
  Total total, under, over;
};

// A warp has a token, and each of its threads a sum for every 16 exponents.
__global__ void __launch_bounds__(128) totalKernel(const uint4 *in, int width, NormWords *words) {
  __shared__ u64 sums[16][128];
  const i64 token = blockIdx.x * 4 + threadIdx.x / 32;
  const int lane = threadIdx.x % 32;
  UNROLL for (auto &sum : sums) sum[threadIdx.x] = 0;
#pragma unroll 4
  for (int i = lane; i < width / 8; i += 32) {
    const uint4 eight = __ldg(in + token * (width / 8) + i);
    UNROLL for (int k = 0; k < 8; k++) {
      const Number<1> x = fromBf16((&eight.x)[k / 2] >> 16 * (k % 2) & 0x7fff);
      const u32 e = x.e + 133, m = x.m.w[0] << e % 16;
      sums[e / 16][threadIdx.x] += (u64)m * m;
    }
  }
  __syncwarp();
  u64 sum = 0, carry = 0;
  UNROLL for (int other = 0; other < 32; other++) sum += sums[lane % 16][threadIdx.x ^ other];
  u32 mine = 0;
  UNROLL for (int i = 0; i < 18; i++, carry >>= 32) {
    if (i < 16) carry += __shfl_sync(~0u, sum, i);
    if (i == lane) mine = carry;
  }
  if (lane < 18) words[token].total.w[lane] = mine;
}

__global__ void __launch_bounds__(32) factorKernel(const u16 *numbers, NormWords *words, u32 *factors) {
  const int token = blockIdx.x * 32 + threadIdx.x;
  auto number = [&](int first, int point) {
    Total sum = wordsOf<18>(0);
#pragma unroll 1
    for (int i = first; i < first + 4; i++) sum = sum + (fromBf16(numbers[i]).m.resized<18>() << (fromBf16(numbers[i]).e + point));
    return sum;
  };
  auto roughly = [](const Total &x) { return ldexp((double)x.window(x.length() - 32), x.length() - 32); };
  const Total width = number(0, 266), total = words[token].total + number(4, 266);

  // The guess is the factor or the next one above it.
  int e, m = frexp(sqrt(roughly(width) / roughly(total)) * 0x1.00001p148, &e) * (1 << NORM_BITS);
  e -= NORM_BITS;
  auto left = [&](int m) { return (width << 296) - ((total * wordsOf<1>(m * m)).resized<18>() << 2 * e); };
  if (left(m).fill() && --m < 1 << (NORM_BITS - 1)) m = 2 * m + 1, e--;
  factors[token] = m + 65536 * e;
  words[token] = {u32(m - (1 << (NORM_BITS - 1))), u32((1 << NORM_BITS) - 1 - m), wordsOf<7>(1) << e, wordsOf<7>(1) << (STEPS - 1 - e), wordsOf<8>(m) << e,
                  wordsOf<15>(m * m) << 2 * e, wordsOf<15>((m + 1) * (m + 1)) << 2 * e, total, left(m), wordsOf<18>(-1) - left(m + 1)};
}

}  // namespace

CALL(exact_norm) {
  const Json &bufs = j["bufs"];
  const i64 tokens = c.buffer(bufs["factor"]).n, width = c.buffer(bufs["in"]).n / tokens;
  REQUIRE(tokens % 32 == 0 && width % 8 == 0 && 4 * c.buffer(bufs["words"]).n == tokens * sizeof(NormWords));
  const uint4 *in = c.at<uint4>(bufs["in"]);
  const u16 *numbers = c.at<u16>(bufs["numbers"]);
  NormWords *words = c.at<NormWords>(bufs["words"]);
  u32 *factors = c.at<u32>(bufs["factor"]);
  return [=, &c] {
    totalKernel<<<tokens / 4, 128, 0, c.stream>>>(in, width, words);
    factorKernel<<<tokens / 32, 32, 0, c.stream>>>(numbers, words, factors);
  };
}

CALL(scan_norm) { return prepare_call_exact_norm(c, j); }  // of ../hybrid

}  // namespace exact
