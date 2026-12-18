// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// q, k and v.
#include "gadgets.cuh"
#include "linear.h"

namespace super {
namespace {

__global__ void layQueries(const int4 *sums, Table<planes(QUERY)> table, Digits<QUERY.bits> out) {
  i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  int4 four = __ldcs(sums + at / 4);
  i32 q[4] = {four.x, four.y, four.z, four.w};
  Bits<planes(QUERY)> entries[4];
  UNROLL for (int i = 0; i < 4; i++) entries[i] = clamped<QUERY>(q[i], q[i]);
  table.store(at, entries), out.store(at, q);
}

constexpr int BOTH = planes(KEY) + planes(VALUE);

__global__ void layKeys(const i64 *sums, Table<BOTH> table, Digits<KEY.bits> keys, Digits<VALUE.bits> values) {
  i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x);
  i32 k[4], v[4];
  Bits<BOTH> entries[4];
  UNROLL for (int i = 0; i < 4; i++) entries[i] = clamped<KEY>(sums[at + i], k[i]) + clamped<VALUE>(sums[keys.n + at + i], v[i]);
  table.store(at, entries), keys.store(at, k), values.store(at, v);
}

}  // namespace

CALL(super_project) {
  const Json &b = j["bufs"];
  Rows x(c, b["stream"]), features(c, b["features"]), wq(c, b["w_q"]), wk(c, b["w_k"]), wv(c, b["w_v"]);
  Digits<QUERY.bits> q(c, b["q"]);
  Digits<KEY.bits> k(c, b["k"]);
  Digits<VALUE.bits> v(c, b["v"]);
  Table<planes(QUERY)> queries(c, b["queries"], q.n);
  Table<BOTH> keys(c, b["keys"], k.n);
  int width = c.config()["width"].num(), tokens = x.next / width;
  i32 *narrow = c.scratch<i32>(q.n);
  i64 *wide = c.scratch<i64>(2 * k.n);
  return [=, &c] {
    linear(c, features, wq, tokens, q.n / tokens, CODE_BYTES * width, narrow);
    layQueries<<<q.n / 1024, 256, 0, c.stream>>>((int4 *)narrow, queries, q);
    linear(c, x, wk, tokens, k.n / tokens, width, wide);
    linear(c, x, wv, tokens, k.n / tokens, width, wide + k.n);
    layKeys<<<k.n / 1024, 256, 0, c.stream>>>(wide, keys, k, v);
  };
}

}  // namespace super
