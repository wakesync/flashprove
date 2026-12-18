// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls of the one-time proof about the weights (ranges.py).
#include "common.cuh"

namespace ints {
namespace {

// A block takes one feature of a line.
__global__ void gaugeKernel(Digits out, Digits w, const i64 *gauge, int features, i64 length) {
  i64 own = blockIdx.x % features, first = blockIdx.x - own;
  for (int i = threadIdx.x; i < length; i += blockDim.x) {
    i64 y = 0;
    for (int k = 0; k < features; k++) y += gauge[own * features + k] * w[(first + k) * length + i];
    out.set(blockIdx.x * length + i, y);
  }
}

// A block takes a group of lines, and a thread 8 x 8 entries of their Gram matrix under the gauge.
__global__ void __launch_bounds__(256) gramKernel(Digits out, const i8 *w, const i64 *gauge, int features, int length) {
  __shared__ int y[32][GROUP + 1];
  i64 total[8][8] = {};
  const int row = threadIdx.x / 16, column = threadIdx.x % 16;
  for (int step = 0; step < features * length; step += 32) {
    for (int i = threadIdx.x; i < 32 * GROUP; i += 256) {
      int line = i / 32, at = step + i % 32, value = 0;
      for (int k = 0; k < features; k++) value += gauge[at / length * features + k] * w[(((i64)blockIdx.x * GROUP + line) * features + k) * length + at % length];
      y[i % 32][line] = value;
    }
    __syncthreads();
    for (int k = 0; k < 32; k++) {
      UNROLL for (int i = 0; i < 64; i++) total[i / 8][i % 8] += (i64)y[k][row + 16 * (i / 8)] * y[k][column + 16 * (i % 8)];
    }
    __syncthreads();
  }
  UNROLL for (int i = 0; i < 64; i++) out.set(((i64)blockIdx.x * GROUP + row + 16 * (i / 8)) * GROUP + column + 16 * (i % 8), total[i / 8][i % 8]);
}

// A block finds one head's Cholesky factor, with a thread for each row, and writes it plus 2^bits.
__global__ void rootKernel(Fe *out, const Fe *matrix, int bits, double *scratch) {
  int i = threadIdx.x, row = (blockIdx.x * HEAD + i) * HEAD;
  auto root = (double (*)[HEAD])scratch + blockIdx.x * HEAD;
  for (int j = 0; j < HEAD; j++) {
    double x = (double)(toSigned(matrix[row + j]) + (i64(i == j) << bits));  // The rest has room for this, and it keeps the pivots positive.
    for (int k = 0; k < j; k++) x -= root[i][k] * root[j][k];
    if (i == j) root[j][j] = sqrt(x);
    __syncthreads();
    if (i != j) root[i][j] = i > j ? x / root[j][j] : 0;
    __syncthreads();
    out[row + j] = fromSigned(llrint(root[i][j]) + (1ll << bits));
  }
}

}  // namespace

CALL(ints_gauge) {
  Digits out(c, j, "out"), w(c, j, "in");
  const i64 *gauge = c.constant(j["args"]["gauge"].nums()), features = j["args"]["features"].num(), length = j["args"]["length"].num();
  return [=, &c] { gaugeKernel<<<w.n / length, 256, 0, c.stream>>>(out, w, gauge, features, length); };
}

CALL(ints_gram) {
  Digits out(c, j, "out"), w(c, j, "in");
  const i64 *gauge = c.constant(j["args"]["gauge"].nums()), features = j["args"]["features"].num(), length = j["args"]["length"].num();
  REQUIRE(w.count == 1 && length % 32 == 0 && out.n * features * length == w.n * GROUP);
  return [=, &c] { gramKernel<<<out.n / GROUP / GROUP, 256, 0, c.stream>>>(out, w.p, gauge, features, length); };
}

CALL(ints_root) {
  Fe *out = c.at<Fe>(j["bufs"]["out"]), *matrix = c.at<Fe>(j["bufs"]["matrix"]);
  i64 n = c.buffer(j["bufs"]["out"]).n, bits = j["args"]["bits"].num();
  double *scratch = c.scratch<double>(n);
  return [=, &c] { rootKernel<<<n / HEAD / HEAD, HEAD, 0, c.stream>>>(out, matrix, bits, scratch); };
}

}  // namespace ints
