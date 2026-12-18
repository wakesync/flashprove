// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Sums with one large int operand whose few weights vary along its kept, fastest dim. No fold fits these.
#include "sum.h"

namespace {

constexpr int MOST_TERMS = 256, DIGITS = 3;
constexpr u32 RAISED = 0x808080;  // An entry plus this has 24 bits, so a limb's sum has 64.

struct Job {
  Paths paths;
  Path toX, toWeights, toOut;
  const i8 *x;
  const i64 *terms;   // where each lies
  const Fe *weights;  // [term][column], and then what takes RAISED off again
  Fe *out;
  i64 digitStride, outStride;
  int count, columns, outputs;
};

// A thread makes four outputs, whose weights lie a quarter of the columns apart.
__global__ void __launch_bounds__(256) addVarying(Job job) {
  const int first = 4 * (blockIdx.x * 256 + threadIdx.x);
  if (first >= job.outputs) return;
  const i8 *x = job.x + job.paths.follow(job.toX, first);
  const Fe *w = job.weights + job.paths.follow(job.toWeights, first) / 4;
  u64 sums[4][4] = {};
#pragma unroll 4
  for (int term = 0; term < job.count; term++, w += job.columns) {
    u32 digits[DIGITS];
    for (int d = 0; d < DIGITS; d++) digits[d] = __ldcs((const u32 *)(x + __ldg(job.terms + term) + d * job.digitStride));
#pragma unroll
    for (int i = 0; i < 4; i++) {
      const u32 entry = (__byte_perm(__byte_perm(digits[0], digits[1], 0x40 + 0x11 * i), digits[2], 0x410 + 0x100 * i) ^ RAISED) & 0xffffff;
      const uint4 limbs = __ldg((const uint4 *)w + i * (job.columns / 4));
      for (int l = 0; l < 4; l++) sums[i][l] += (u64)entry * (&limbs.x)[l];
    }
  }
  Fe *out = job.out + job.paths.follow(job.toOut, first);
#pragma unroll
  for (int i = 0; i < 4; i++) {
    const u128 low = sums[i][0] + ((u128)sums[i][1] << 32), high = sums[i][2] + ((u128)sums[i][3] << 32) + (low >> 64);
    out[i * job.outStride] = reduceShort(high << 64 | (u64)low, high >> 64) + w[i * (job.columns / 4)];
  }
}

}  // namespace

SUM_PATH(varying) {
  const i64 all = volume(s.dims), outputs = extent(s.dims, s.out);
  const auto x = std::ranges::find(s.in, all, [&](const View &v) { return extent(s.dims, v); });
  if (x == s.in.end() || s.in.size() < 2 || x->b->kind != Buffer::Int || x->b->bf16 || x->b->digits != DIGITS) return {};
  if (s.add || s.out.l || mayMeet(s) || std::ranges::any_of(s.in, [](const View &v) { return v.l || v.form; })) return {};
  if (outputs < (c.toy() ? 4 : 1 << 19) || outputs > 1 << 30 || all > MOST_TERMS * outputs) return {};

  Sum weights{s.dims, fieldView(nullptr, Dims(s.dims.size())), s.in, s.scale};
  weights.in.erase(weights.in.begin() + (x - s.in.begin()));
  Walk walk{s.dims, {}};
  std::vector<i64> terms{0};
  i64 columns = 1, places = x->o | x->c | x->b->n;
  const std::vector<int> order = memoryOrder(s.dims, *x);
  for (int d : order) {
    places |= d == order[0] ? s.dims[d] : x->stride(d);
    if (!has(s.out, d)) continue;
    walk.order.push_back(d);
    if (std::ranges::any_of(weights.in, [&](const View &v) { return has(v, d); })) weights.out.s[d] = columns, columns *= s.dims[d];
    else weights.dims[d] = 1;
  }
  const int run = order[0];
  if (x->stride(run) != 1 || !has(weights.out, run) || places % 4 || 64 * columns > outputs) return {};
  Job job{.x = (const i8 *)x->p, .out = (Fe *)s.out.p, .digitStride = x->b->n, .outStride = s.out.stride(run),
          .count = int(all / outputs), .columns = (int)columns, .outputs = (int)outputs};
  job.toX = job.paths.add(walk, *x), job.toWeights = job.paths.add(walk, weights.out), job.toOut = job.paths.add(walk, s.out);
  for (int d : order) {
    if (has(s.out, d)) continue;
    weights.out.s[d] = columns * terms.size();
    for (size_t i = 0, more = terms.size() * (s.dims[d] - 1); i < more; i++) terms.push_back(terms[i] + x->stride(d));
  }

  Fe *plain = c.scratch<Fe>(columns * job.count), *turned = c.scratch<Fe>(columns * (job.count + 1));
  weights.out.p = plain, job.weights = turned, job.terms = c.constant(terms);
  auto turn = [&](Fe *to, i64 stride, Fe scale) {
    return prepareGeneralSum(c, {{job.count, columns / 4, 4}, fieldView(to, {stride, 1, columns / 4}), {fieldView(plain, {columns, 4, 1})}, scale});
  };
  return sequence({prepareGeneralSum(c, weights), turn(turned, columns, Fe{1}), turn(turned + columns * job.count, 0, -Fe{RAISED}),
                   [=, &c] { addVarying<<<ceilDiv(outputs, 1024), 256, 0, c.stream>>>(job); }});
}
