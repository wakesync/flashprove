// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Exact products of each normed row with a single line: a probe's, or one token's of the head (ends.py).
// The work is the same for all values.
#include "ends.cuh"

namespace exact::ends {
namespace {

// A warp takes one row, and lane j ends with limb j of the sum of x r gain line / 2^GRID, plus its own "more".
// eight(i) gives the line's entries from 8 i on, as a function of their number. A term's mantissa is under 2^31.
template <int LIMBS, int GRID> __device__ u32 product(const Rows &rows, int row, i64 more, auto eight) {
  __shared__ i64 bins[2 * LIMBS][32];  // Bin b counts 2^(16 b).
  const int lane = threadIdx.x, scale = NORM_GRID + int(rows.factors[row] >> 16) - GRID;
  for (auto &bin : bins) bin[lane] = 0;
#pragma unroll 2
  for (int i = lane; i < rows.width / 8; i += 32) {
    const auto x = ((const Run<u16, 8> *)(rows.x + (i64)row * rows.width))[i], gain = ((const Run<u16, 8> *)rows.gain)[i];
    const auto line = eight(i);
    UNROLL for (int k = 0; k < 8; k++) {
      const Number<1> a = fromBf16(x.at[k]), b = fromBf16(gain.at[k]), c = line(k);
      const u32 e = a.e + b.e + c.e + scale;
      bins[min(e / 16, 2 * LIMBS - 1u)][lane] += (i64)i32(a.m.w[0] * b.m.w[0] * c.m.w[0]) * (1 << e % 16);
    }
  }
  __syncwarp();
  i64 low = 0, high = 0;
  for (int i = 0; i < 32 && lane < LIMBS; i++) low += bins[2 * lane][i ^ lane], high += bins[2 * lane + 1][i ^ lane];
  i128 total = (low + (i128)high * 65536) * (rows.factors[row] & 65535) + more;
  for (int j = 1; j < LIMBS; j++) {
    const i64 carry = __shfl_up_sync(~0u, (long long)(total >> 32), 1);
    if (lane == j) total += carry;
  }
  return total;
}

__global__ void __launch_bounds__(32) levelKernel(u32 *out, const u32 *before, Rows rows, const i8 *lines, i64 digit) {
  const int limb = min(threadIdx.x, LEVEL_LIMBS - 1u), at = (blockIdx.x * gridDim.y + blockIdx.y) * LEVEL_LIMBS + limb;
  const auto *line = (const Run<i8, 8> *)(lines + blockIdx.y * rows.width);
  const u32 word = product<LEVEL_LIMBS, LEVEL_GRID>(rows, blockIdx.x, before ? before[at] : topBit(limb, LEVEL_LIMBS), [&](int i) {
    return [low = line[i], high = line[i + digit / 8]](int k) { return numberOf<1>(low.at[k] + 256 * high.at[k], 0); };
  });
  if (threadIdx.x == limb) out[at] = word;
}

// Adds just under a logit's unit, so that the upper limbs hold the sum rounded up.
__global__ void __launch_bounds__(32) logitKernel(u32 *out, Rows rows, const u16 *lines, const u32 *tokens, u32 token, u32 used) {
  constexpr int drop = DROP - LOGIT_GRID;
  const int limb = threadIdx.x;
  if (tokens) token = tokens[blockIdx.x];
  const i64 more = i64(limb < FINER ? ~0u : topBit(limb, LOGIT_LIMBS)) - (i64(token >= used && limb == drop / 32) << drop % 32);
  const u32 word = product<LOGIT_LIMBS, LOGIT_GRID>(rows, blockIdx.x, more, [&](int i) {
    return [line = ((const Run<u16, 8> *)(lines + (i64)token * rows.width))[i]](int k) { return fromBf16(line.at[k]); };
  });
  if (limb < LOGIT_LIMBS) out[blockIdx.x * LOGIT_LIMBS + limb] = word;
}

// A warp takes 32 numbers through their limbs. Values and totals are raised by half of their range.
__global__ void carriesKernel(u32 *planes, const Fe *values, int limbs) {
  i128 carry = 0;
  for (i64 place = blockIdx.x * limbs; limbs--; place++) {
    u128 total = wide(values[32 * place + threadIdx.x]) + carry;
    carry = i128(total - (u128(1) << (CARRIED - 1))) >> 32;
    for (int row = 0; row < CARRIED; row++, total /= 2) planes[place * CARRIED + row] = __ballot_sync(~0u, total & 1);
  }
}

}  // namespace

CALL(ends_exact_level) {
  const Json &bufs = j["bufs"];
  const Rows rows(c, bufs);
  const i64 probes = c.buffer(bufs["table"]).n / LEVEL_LIMBS / rows.count, digit = c.buffer(bufs["words"]).n;
  const i8 *lines = c.at<i8>(bufs["words"]) + j["args"]["line"].num() * probes * rows.width;
  u32 *out = c.at<u32>(bufs["table"]), *before = bufs.has("before") ? c.at<u32>(bufs["before"]) : nullptr;
  return [=, &c] { levelKernel<<<dim3(rows.count, probes), 32, 0, c.stream>>>(out, before, rows, lines, digit); };
}

CALL(ends_exact_logit) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const Rows rows(c, bufs);
  const u32 *tokens = bufs.has("tokens") ? c.at<u32>(bufs["tokens"]) : nullptr, token = args["token"].num(0), used = args["used"].num();
  return [=, &c, out = c.at<u32>(bufs["table"]), lines = c.at<u16>(bufs["weights"])] {
    logitKernel<<<rows.count, 32, 0, c.stream>>>(out, rows, lines, tokens, token, used);
  };
}

CALL(ends_exact_carries) {
  const View values = c.view(j["bufs"]["values"]);
  return [=, &c, planes = c.at<u32>(j["bufs"]["table"]), limbs = j["args"]["limbs"].num()] {
    carriesKernel<<<values.b->n / 32 / limbs, 32, 0, c.stream>>>(planes, (Fe *)values.p, limbs);
  };
}

}  // namespace exact::ends
