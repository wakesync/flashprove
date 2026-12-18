// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Sums that add long weighted rows of elements to the rows that a list names. The rows are sorted by where they go,
// so that a thread can add up many of them before it touches the output.
//
#include "sum.cuh"

#include "sum.h"

namespace {

constexpr int THREADS = 256;
constexpr u32 WINDOW = 8192, RUN = 128;  // rows that are sorted together, and that one thread takes

struct Row {
  Fe weight;
  const Fe *in;
  Fe *out;
};

struct Job {
  const Fe *weights, *in;
  Fe *out;
  u32 rows, columns;
  Path toWeight, toRow[2], toColumn[2];  // of in and of out
  Paths paths;
  i64 *targets;
  Row *sorted;
};

__global__ void findTargets(const Job job) {
  if (u32 row = blockIdx.x * THREADS + threadIdx.x; row < job.rows) job.targets[row] = job.paths.follow(job.toRow[1], row);
}

__global__ void sortRows(const Job job) {
  const u32 row = blockIdx.x * THREADS + threadIdx.x, first = row / WINDOW * WINDOW;
  if (row >= job.rows) return;
  const i64 target = job.targets[row];
  u32 rank = first;
#pragma unroll 8
  for (u32 other = first; other < min(first + WINDOW, job.rows); other++) rank += job.targets[other] < target + (other < row);
  job.sorted[rank] = {job.weights[job.paths.follow(job.toWeight, row)], job.in + job.paths.follow(job.toRow[0], row), job.out + target};
}

__global__ void __launch_bounds__(THREADS) addSortedRows(const Job job) {
  __shared__ Row rows[RUN];
  const u32 count = min(job.rows - blockIdx.x * RUN, RUN), column = blockIdx.y * THREADS + threadIdx.x;
  if (threadIdx.x < count) rows[threadIdx.x] = job.sorted[blockIdx.x * RUN + threadIdx.x];
  __syncthreads();
  if (column >= job.columns) return;
  const i64 in = job.paths.follow(job.toColumn[0], column), out = job.paths.follow(job.toColumn[1], column);
  Acc sum;
  Fe next = rows[0].in[in];
  for (u32 i = 0; i < count; i++) {
    const Fe x = next;
    if (i + 1 < count) next = rows[i + 1].in[in];
    sum.add(rows[i].weight, x);
    if (i + 1 == count || rows[i + 1].out != rows[i].out) tasks::scatter(rows[i].out + out, sum.value()), sum = Acc();
  }
}

}  // namespace

SUM_PATH(sortedRows) {
  const i64 n = s.out.b->n;
  if (s.in.size() != 2 || s.scale != Fe{1} || !s.out.l || s.out.c || n <= 1 << 20 || extent(s.dims, s.out) < 4 * n) return {};
  const bool swapped = extent(s.dims, s.in[0]) > extent(s.dims, s.in[1]);
  const View &weights = s.in[swapped], &in = s.in[!swapped];
  if (weights.b->kind != Buffer::Field || in.b->kind != Buffer::Field || weights.form || in.form) return {};
  Walk rows{s.dims}, columns{s.dims};
  i64 length = 1;
  for (int d : memoryOrder(s.dims, in)) {
    bool ofRows = has(weights, d) || listHas(in, d) || listHas(s.out, d) || !s.out.stride(d);
    (ofRows ? rows : columns).order.push_back(d), length *= ofRows ? 1 : s.dims[d];
  }
  if (length < 4 * THREADS || length >= THREADS << 15) return {};

  Job job{(const Fe *)weights.p, (const Fe *)in.p, (Fe *)s.out.p, u32(volume(s.dims) / length), u32(length)};
  job.toWeight = job.paths.add(rows, weights);
  for (int i = 0; i < 2; i++) {
    const View &v = i ? s.out : in;
    job.toRow[i] = job.paths.add(rows, v), job.toColumn[i] = job.paths.add(columns, fieldView(nullptr, v.s));
  }
  job.targets = c.scratch<i64>(job.rows), job.sorted = c.scratch<Row>(job.rows);
  Sum zero{s.dims, s.out, {}, Fe{}};
  for (size_t d = 0; d < s.dims.size(); d++) zero.dims[d] = has(s.out, d) ? s.dims[d] : 1;
  return [=, &c, zero = s.add ? Step() : prepareGeneralSum(c, zero)] {
    if (zero) zero();
    findTargets<<<ceilDiv(job.rows, THREADS), THREADS, 0, c.stream>>>(job);
    sortRows<<<ceilDiv(job.rows, THREADS), THREADS, 0, c.stream>>>(job);
    addSortedRows<<<dim3(ceilDiv(job.rows, RUN), ceilDiv(length, THREADS)), THREADS, 0, c.stream>>>(job);
  };
}
