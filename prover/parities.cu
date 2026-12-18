// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction parities: the committed rows of a coded table (spec/MACHINE.md, section 11).
#include "padding.h"

namespace {

constexpr int WARPS = 16;

// A block takes 32 places. Between its read and its write, a warp has a row and a lane has a place.
// Row i is the XOR of the rows list[list[i]] to list[list[i + 1] - 1].
__global__ __launch_bounds__(32 * WARPS) void paritiesKernel(u32 *out, const u32 *planes, i64 places, Distinct distinct, int R, int rows, const int *list) {
  extern __shared__ u32 tile[];
  __shared__ i64 own[32];
  const i64 first = 32 * (i64)blockIdx.x;
  const int count = min(places - first, (i64)32), pitch = R + rows + 1, lane = threadIdx.x % 32;
  if (threadIdx.x < count) own[lane] = distinct[first + lane];
  __syncthreads();
#pragma unroll 4
  for (int i = 4 * threadIdx.x; i < count * R; i += 128 * WARPS) {
    const uint4 four = __ldg((const uint4 *)(planes + own[i / R] * R + i % R));
    for (int at = i + i / R * (pitch - R); u32 word : {four.x, four.y, four.z, four.w}) tile[at++] = word;
  }
  __syncthreads();
  for (int i = threadIdx.x / 32; i < rows && lane < count; i += WARPS) {
    u32 word = 0;
    for (int k = list[i]; k < list[i + 1]; k++) word ^= tile[lane * pitch + list[k]];
    tile[lane * pitch + R + i] = word;
  }
  __syncthreads();
  for (int i = 4 * threadIdx.x; i < count * rows; i += 128 * WARPS) {
    const u32 *from = tile + R + i + i / rows * (pitch - rows);
    *(uint4 *)(out + own[i / rows] * rows + i % rows) = {from[0], from[1], from[2], from[3]};
  }
}

}  // namespace

INSTRUCTION(parities) {
  inheritRepeats(c, j["out"], j["planes"]);
  const Distinct distinct(c, sourcesOf(c, j["places"].num(), {&c.buffer(j["planes"]), &c.buffer(j["out"])}));
  const i64 places = distinct.among(j["places"].num());
  const int R = j["R"].num(), rows = j["rows"].size();
  REQUIRE(places > 0 && R % 4 == 0 && rows % 4 == 0 && R + rows <= 768);
  std::vector<int> list(rows + 1, rows + 1);
  for (int i = 0; const Json &row : j["rows"]) {
    for (const Json &r : row) {
      REQUIRE(r.num() >= 0 && r.num() < R);
      list.push_back(r.num());
    }
    list[++i] = list.size();
  }
  CUDA(cudaFuncSetAttribute(paritiesKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 128 * 769));
  return [=, &c, out = c.at<u32>(j["out"]), planes = c.at<u32>(j["planes"]), list = c.constant(list)] {
    paritiesKernel<<<ceilDiv(places, 32), 32 * WARPS, 128 * (R + rows + 1), c.stream>>>(out, planes, places, distinct, R, rows, list);
  };
}
