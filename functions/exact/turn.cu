// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Queries and keys: the rotation of their sums, and its one rounding.
#include "quick.cuh"

namespace exact {
namespace {

struct Turning {
  Codes<2> sums;
  Codes<3> codes;
  u16 *out;
  const uint2 *turn;
  const u32 *layout, *places;  // the latter: each row's position, if a call gives them
  u32 width, positions, longest;
#ifdef CHAIN
  const u32 *heat;  // for ../far: a further factor, by the number of whole chunks up to the token
  const i64 *chunks;   // each slot's number
  const u32 *bands;  // if requests differ in length
  u32 parts, step;
  u32 *carries;  // a bit for each size of 4096

  DEVICE u32 heatOf(u32 token) const {
    if (!heat) return 0x3f80;
    const u32 chunk = chunks[token / positions];
    return heat[(bands ? chunk - bands[chunk * step] / step : chunk % parts) + (token % positions + 1) / positions];
  }
#endif
};

constexpr int LIFT = 400;  // keeps all levels' powers among the doubles

DEVICE double power(int e) { return __hiloint2double((1023 + e) << 20, 0); }
DEVICE double joined(u32 pieces) { return Bf16::number(pieces, 0) + Bf16::number(pieces, 1); }
DEVICE bool isLong(u32 pieces) {
  const float a = Bf16::number(pieces, 0), b = Bf16::number(pieces, 1);
  return __fadd_ru(a, b) != __fadd_rd(a, b);
}

#ifdef CHAIN
DEVICE u32 carries(Cell cell) { return u32(cell.n + 8176) >= 2 * 8176; }

#endif
__device__ __noinline__ void turnSlowly(const Turning &job, u32 i, uint2 turn) {
  Long S;
#ifdef CHAIN
  for (int k = 0, e; k < 8; k++) {
    const double by = (double)Bf16::number(k & 2 ? i % 2 ? turn.y : turn.y ^ 0x80008000 : turn.x, k % 2) * Bf16::number(job.heatOf(i / job.width), k / 4);
    if (const i64 m = frexp(by, &e) * 0x1p24) job.sums.addDistance(S, i ^ k / 2 % 2, m * job.sums.factor(i), e - 24);
#else
  for (int k = 0, e; k < 4; k++) {
    const double by = Bf16::number(k < 2 ? turn.x : i % 2 ? turn.y : turn.y ^ 0x80008000, k % 2);
    if (const i64 m = frexp(by, &e) * 0x1p24) job.sums.addDistance(S, i ^ k / 2, m * job.sums.factor(i), e - 24);
#endif
  }
  Code<3> code;
  if (job.codes.words) job.codes.put(i, code = job.codes.encode<STORE>(i, S));
  else code.cell = takeCell(STORE, S);
  if (job.out) job.out[i] = bf16Of(code);
#ifdef CHAIN
  if (job.carries) atomicOr(job.carries + i / 32, carries(code.cell) << i % 32);
#endif
}

// A thread has two pairs.
template <bool CODES> __global__ void __launch_bounds__(128, 8) turnKernel(const Turning job, const Turning *copy, bool padsAll) {
  const u32 first = (blockIdx.x * 128 + threadIdx.x) * 4, token = first / job.width;
  Code<2> sum[4];
  Code<3> code[4];
  auto put = [&](bool held = true) {
    if (CODES && held) job.codes.put(first, code);
    if (job.out) putRun<4>(job.out + first, [&](int v) { return bf16Of(code[v]); });
  };
  if (first % job.sums.row >= job.sums.live) {
    UNROLL for (Code<3> &zero : code) zero = {wordsOf<3>(0), job.codes.site.last, {0, 0}};
    return put(CODES && job.codes.holds(first, padsAll));
  }
  job.sums.read(first, sum);
#ifdef CHAIN
  const u32 heat = job.heatOf(token);
  const double r = (int)job.sums.factors[token].lo * joined(heat);
#else
  const double r = (int)job.sums.factors[token].lo;
#endif
  const u32 position = min(job.places ? job.places[token] : token % job.positions - (job.layout ? 32 * job.layout[token / 32] : 0), job.longest - 1);
  const auto turn = *(const Run<uint2, 2> *)(job.turn + position * 64 + first / 2 % 64);
  u32 rare = 0;
  UNROLL for (int v = 0; v < 4; v++) {
    // All but the sums' words go into two exact doubles, which nearly always fit 60 bits on one grid.
    const double cos = joined(turn.at[v / 2].x) * r, sin = joined(turn.at[v / 2].y) * r;
    const double by[2] = {cos * power(LIFT - 4 * sum[v].level), (v % 2 ? sin : -sin) * power(LIFT - 4 * sum[v ^ 1].level)};
    const int grid = max(max(__double2hiint(by[0]) & INT_MAX, __double2hiint(by[1]) & INT_MAX) >> 20, 64) - 1023 - 59;
    i128 total = 0;
    bool lost = isLong(turn.at[v / 2].x) | isLong(turn.at[v / 2].y);
#ifdef CHAIN
    lost |= isLong(heat) | (fma(joined(turn.at[v / 2].x), r, -cos) != 0) | (fma(joined(turn.at[v / 2].y), r, -sin) != 0);
#endif
    UNROLL for (int k = 0; k < 2; k++) {
      const i64 x = (i64)sum[v ^ k].x.w[1] << 32 | sum[v ^ k].x.w[0], m = by[k] * power(-grid);
      total += (i128)x * m, lost |= sum[v ^ k].boxed() | (m != by[k] * power(-grid) & x != 0);
    }
    Tight S(Number<4>{{{u32(total), u32(total >> 32), u32(total >> 64), u32(total >> 96)}}, grid - LIFT - 54 - job.sums.site.first});
    const auto whole = S.code<STORE>(job.codes.site);
    if (lost |= S.rare) rare |= 1 << v;
    if (CODES) code[v] = job.codes.fitted(first + v, whole, lost);
    else code[v].cell = whole.cell;
  }
  put();
#ifdef CHAIN
  u32 carried = 0;
  UNROLL for (int v = 0; v < 4; v++) carried |= (carries(code[v].cell) & ~rare >> v) << v;
  if (job.carries && carried) atomicOr(job.carries + first / 32, carried << first % 32);
#endif
  for (int v = 0; rare; v++, rare >>= 1)
    if (rare & 1) turnSlowly(*copy, first + v, v < 2 ? turn.at[0] : turn.at[1]);
}

}  // namespace

CALL(exact_turn) {
  const Json &bufs = j["bufs"];
  Turning job{{c, bufs, "sums", "bare_sums"}};
  if (bufs.has("distances")) job.codes = {c, bufs, "", "turned"};
  if (bufs.has("out")) job.out = c.at<u16>(bufs["out"]);
  if (bufs.has("layout")) job.layout = c.at<u32>(bufs["layout"]);
  if (bufs.has("places")) job.places = c.at<u32>(bufs["places"]);
  job.turn = c.at<uint2>(bufs["turn"]), job.longest = c.buffer(bufs["turn"]).n / 256, job.positions = c.config()["positions"].num();
#ifdef CHAIN
  if (c.config().has("chunks")) job.layout = nullptr;
  if (bufs.has("carries")) job.carries = c.at<u32>(bufs["carries"]);
  if (bufs.has("heat")) {
    job.heat = c.at<u32>(bufs["heat"]), job.parts = c.config()["length"].num() / job.positions;
    job.chunks = c.constant(c.config()["chunks"].nums()) + c.id * c.config()["slots"].num();
    if (bufs.has("layout")) job.bands = c.at<u32>(bufs["layout"]), job.step = job.positions / c.config()["g"].num();
  }
#endif
  job.width = job.sums.n / (job.positions * c.config()["slots"].num(1));
  REQUIRE(job.width % 128 == 0 && job.positions % 32 == 0);
#ifdef CHAIN
  // The writer names each row's heat: a row is then the last of a slot, which takes the heat after its number.
  if (job.heat && bufs.has("heats")) job.chunks = c.at<i64>(bufs["heats"]), job.positions = 1, job.parts = ~0u, job.heat--;
#endif
  return [=, &c, copy = c.constant(&job, 1)] {
    job.codes.clear(c);
#ifdef CHAIN
    if (job.carries) CUDA(cudaMemsetAsync(job.carries, 0, job.sums.n / 8, c.stream));
#endif
    (job.codes.words ? turnKernel<true> : turnKernel<false>)<<<job.sums.n / 512, 128, 0, c.stream>>>(job, copy, AnyCodes::padsAll(c));
  };
}

}  // namespace exact
