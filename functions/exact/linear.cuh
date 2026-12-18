// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// From a product's sums to a site's codes.
#pragma once
#include "product.cuh"
#include "quick.cuh"

namespace exact {
namespace {

constexpr int GRID = -133, NORM_GRID = -148, NORMED_GRID = 3 * GRID + NORM_GRID, LIFT = 271;  // as in format.py

// Sums times their token's r, and its share if they are routed.
struct Scaled {
  Sums<NORMED> sums;
  const u32 *factors, *shares;

  DEVICE Number<1> factor(u32 word, u32 share) const { return sums.times(numberOf<1>((u16)word, NORM_GRID + int(word >> 16)), share & 0x7fff); }
  DEVICE Number<1> factor(int row) const { return factor(factors[row], shares ? shares[row] : 0x3f80); }
  DEVICE void add(Long &total, int row, int j) const { sums.addWhole(total, row, j, factor(row)); }

  // As Sums::load, with the factor apart. It takes 22 bits.
  template <bool ROUTED> DEVICE u32 load(int row, int j, Number<3> (&out)[4], Number<1> &r) const {
    const u32 word = __ldg(factors + row), share = ROUTED ? __ldg(shares + row) : 0x3f80, lacking = sums.load(row, j, out);
    return r = factor(word, share), lacking;
  }
};

template <int N> DEVICE Number<N> scaled(Number<N> sum, Number<1> r) {
  u64 carry = 0;
  UNROLL for (int l = 0; l < N; l++) sum.m.w[l] = carry = (u64)sum.m.w[l] * r.m.w[0] + (carry >> 32);
  return {sum.m, sum.e + r.e};
}

// A site, and a store's values.
template <Kind KIND, int L> struct Target {
  Codes<L> codes;
  u16 *out;

  Target(Card &c, const Json &b, const std::string &prefix, const std::string &site)
      : codes(c, b, prefix, site), out(KIND == STORE ? c.at<u16>(b[prefix + "out"]) : nullptr) {}

  DEVICE Run<Cell, 4> put(u32 i, const Code<L> (&four)[4]) const {
    codes.put(i, four);
    if (KIND == STORE) putRun<4>(out + i, [&](int v) { return bf16Of(four[v]); });
    return {four[0].cell, four[1].cell, four[2].cell, four[3].cell};
  }

  // Entries that have or get a bit in "rare" must follow as Longs.
  DEVICE Run<Cell, 4> put(u32 i, u32 &rare, auto sum) const {
    Code<L> four[4];
    UNROLL for (int v = 0; v < 4; v++) {
      Tight S(sum(v));
      const auto code = S.template code<KIND>(codes.site);
      if (S.rare) rare |= 1 << v;
      four[v] = codes.fitted(i + v, code, rare >> v & 1);
    }
    return put(i, four);
  }

  DEVICE void put(u32 i, Long &sum) const {
    const Code<L> code = codes.template encode<KIND>(i, sum);
    codes.put(i, code);
    if (KIND == STORE) out[i] = bf16Of(code);
  }

  DEVICE void pad(u32 i, bool all) const {
    const Code<L> zero = {wordsOf<L>(0), codes.site.last, {IF_HYBRID(findCell(KIND, numberOf<1>(0, 0)).cell)}};
    if (codes.holds(i, all)) put(i, {zero, zero, zero, zero});
    else if (KIND == STORE) *(u64 *)(out + i) = 0;
  }
};

template <Kind KIND, int L> struct Projection {
  Scaled in;
  Target<KIND, L> to;

  void clear(Card &c) const { to.codes.clear(c); }
  DEVICE void pad(u32 i, bool all) const { to.pad(i, all); }

  DEVICE u32 four(int row, int j, u32 i) const {
    Number<3> sums[4];
    Number<1> r;
    u32 rare = in.load<false>(row, j, sums, r);
    to.put(i, rare, [&](int v) { return scaled(sums[v], r); });
    return rare;
  }

  __device__ __noinline__ void one(int row, int j, u32 i, u32) const {
    Long sum;
    in.add(sum, row, j), to.put(i, sum);
  }
};

// Sums that keep their token's factor apart, but for its exponent.
template <bool ROUTED> struct Bare {
  Scaled in;
  Target<SIGN, 2> to;

  Bare(Card &c, const Json &b, Scaled in, const std::string &role) : in(in), to(c, b, role, "bare_sums") {}
  void clear(Card &c) const {
    to.codes.clear(c);
    if (!in.sums.w.n) CUDA(cudaMemsetAsync(to.codes.factors, 0, sizeof(Fe) * to.codes.n / to.codes.span, c.stream));
  }
  DEVICE void pad(u32 i, bool all) const { to.pad(i, all); }

  DEVICE u32 four(int row, int j, u32 i, Number<3> (&sums)[4], Number<1> &r) const {
    u32 rare = in.load<ROUTED>(row, j, sums, r);
    to.put(i, rare, [&](int v) { return Number<3>{nudged(sums[v].m, 21), sums[v].e + r.e - 21}; });
    if (!j) to.codes.factors[row] = r.m.w[0];
    return rare;
  }
  DEVICE u32 four(int row, int j, u32 i) const {
    Number<3> sums[4];
    Number<1> r;
    return four(row, j, i, sums, r);
  }

  DEVICE void one(int row, int j, u32 i, Long &sum) const { sum.low = sum.high, in.sums.addWhole(sum, row, j, numberOf<1>(1, in.factor(row).e)), to.put(i, sum); }
  __device__ __noinline__ void one(int row, int j, u32 i, u32) const {
    Long sum;
    one(row, j, i, sum);
  }
};

// The slow path reads its own copy of the job, which would otherwise go on every thread's stack.
template <class Job> constexpr int BLOCKS = 8;
template <class Job> __global__ void __launch_bounds__(128, BLOCKS<Job>) codeSums(const Job job, const Job *copy, u32 live, bool all) {
  const u32 row = 4 * blockIdx.y + threadIdx.x / 32, j = 128 * blockIdx.x + threadIdx.x % 32 * 4, i = row * 128 * gridDim.x + j;
  if (j >= live) return job.pad(i, all);
  for (u32 v = 0, rare = job.four(row, j, i); rare && v < 4; v++, rare >>= 1)
    if (rare & 1) copy->one(row, j + v, i + v, rare);
}

constexpr int MOST_CODED = 4 * 65535;  // rows in a launch

Step coding(Card &c, int tokens, Matrix w, auto job) {
  REQUIRE(tokens % 4 == 0 && tokens <= MOST_CODED && w.outputs % 128 == 0);
  return [=, &c, copy = c.constant(&job, 1)] {
    job.clear(c);
    codeSums<<<dim3(w.outputs / 128, tokens / 4), 128, 0, c.stream>>>(job, copy, w.n, AnyCodes::padsAll(c));
  };
}

Step inTurn(std::vector<Step> steps) {
  return [=] {
    for (auto &step : steps) step();
  };
}

// A call's steps on a normed input.
struct Normed {
  Card &c;
  const Json &b;
  const int width = c.buffer(b["gain"]).n, tokens = c.buffer(b["factor"]).n;
  std::optional<Product<NORMED>> product;
  std::vector<Step> steps;

  // Earlier sums are lost, and were at least as many.
  std::vector<Scaled> times(const std::vector<const char *> &roles, bool routed = false, const char *gains = "gain") {
    const u16 *x = c.at<u16>(b["in"]), *gain = c.at<u16>(b[gains]);
    std::vector<Matrix> matrices;
    int outputs = 0;
    for (auto role : roles) outputs += roundUp(matrices.emplace_back(c, b[role], width, c.buffer(b[role]).n / width / (routed ? held() : 1), routed).outputs, Weights::ALIGN);
    if (!product) product.emplace(c, tokens, width, outputs);
    const Weights w(c, matrices);
    if (routed) product->routeBy(b["choice"]), steps.push_back([=, p = *product] { p.route(w, x, gain); });
    else steps.push_back([=, p = *product, rows = tokens] { p.prepare(w), p.multiply(w, x, gain, rows); });
    std::vector<Scaled> all;
    for (int i = 0; i < w.count; i++) all.push_back({product->sums(w, i, x, gain), c.at<u32>(b["factor"]), routed ? c.at<u32>(b["share"]) : nullptr});
    return all;
  }

  int held() const { return c.config()["experts"].num() / c.cards; }
  void code(const Scaled &like, auto job) { steps.push_back(coding(c, tokens, like.sums.w, job)); }
};

}  // namespace
}  // namespace exact
