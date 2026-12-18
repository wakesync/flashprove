// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The state-space calls ahead of the scan: projections and the convolution (CALLS.md).
#include "../exact/linear.cuh"
#include "scan.cuh"

namespace exact {
namespace {

constexpr int WORDS = 2, FLOORS = 132 - GRID - WHOLE_BITS + 2;

struct Convolution {
  Codes<2> sums;
  Codes<3> gates;
  Codes<WORDS> codes;
  u16 *out;
  Wholes wholes;
  const uint2 *taps;
  const u16 *bias;
  const u32 *layout;
  ScanLists lists;
  u32 *highest;
  ScanShape s;
  u32 width;

  __device__ __noinline__ Cell gateSlowly(u32 i, int back) const {
    Long S(fromBf16(bias[i % width]));
    for (int k = 0; k <= back; k++) {
      const Number<1> tap = fromBf16(((const u16 *)taps)[i % width * TAPS + TAPS - 1 - k]);
      sums.addDistance(S, i - k * width, (i64)(i32)tap.m.w[0] * sums.factor(i - k * width), tap.e);
    }
    const Code<3> code = gates.encode<GATE>(i, S);
    return gates.put(i, code), code.cell;
  }
};

// A warp has 128 channels of a token. The five terms' factors nearly always fit 58 bits on one grid.
template <bool FLOORED> __global__ void __launch_bounds__(128, 6) convolve(const Convolution job, const Convolution *copy, bool padsAll) {
  constexpr int SLACK = 36, ABSENT = -4096;
  const u32 token = 4 * blockIdx.y + threadIdx.x / 32, column = 128 * blockIdx.x + threadIdx.x % 32 * 4, first = token * job.width + column;
  Code<3> gates[4];
  Code<WORDS> codes[4];
  auto put = [&](u32 scale, bool held = true) {
    if (held) job.codes.put(first, codes);
    if (!FLOORED) return putRun<4>(job.out + first, [&](int v) { return bf16Of(codes[v]); });
    int count = 0, sizes[4];
    UNROLL for (int v = 0; v < 4; v++) count += codes[v].cell.key % 3 == 0, sizes[v] = Numbers(WHOLE, codes[v].cell).size;
    job.wholes.store(first, sizes);
    job.lists.floor[first / STATES] = scale, job.highest[first / STATES] = __reduce_add_sync(~0u, count);
  };
  if (first % job.sums.row >= job.sums.live) {
    UNROLL for (int v = 0; v < 4; v++) gates[v] = {wordsOf<3>(0), job.gates.site.last, {0, 0}}, codes[v] = {wordsOf<WORDS>(0), job.codes.site.last, {2 * FLOORED, 0}};
    if (job.gates.holds(first, padsAll)) job.gates.put(first, gates);
    return put(0, job.codes.holds(first, padsAll));
  }

  const int back = min(token % job.s.positions - (job.layout ? 32 * job.layout[token / 32] : 0), TAPS - 1);
  Code<2> sums[TAPS][4];
  int factors[TAPS];
  UNROLL for (int k = 0; k < TAPS; k++) {
    job.sums.read(first - min(k, back) * job.width, sums[k]), factors[k] = k <= back ? job.sums.factors[token - min(k, back)].lo >> 7 : 0;
  }
  const auto taps = *(const Run<u64, 4> *)(job.taps + column);
  const u64 biases = __ldg((const u64 *)(job.bias + column));
  u32 rare = 0;
  UNROLL for (int v = 0; v < 4; v++) {
    const Number<1> bias = fromBf16(biases >> 16 * v);
    i64 x[TAPS + 1] = {(i64)(i32)bias.m.w[0] << 55};
    int m[TAPS + 1] = {1 << 21}, e[TAPS + 1] = {x[0] ? bias.e - 55 - 21 : ABSENT}, most = e[0];
    bool lost = false;
    UNROLL for (int k = 0; k < TAPS; k++) {
      const Number<1> tap = fromBf16(taps.at[v] >> 16 * (TAPS - 1 - k));
      x[k + 1] = (i64)sums[k][v].x.w[1] << 32 | sums[k][v].x.w[0], m[k + 1] = tap.m.w[0] * factors[k], lost |= sums[k][v].boxed();
      most = max(most, e[k + 1] = sums[k][v].top() && m[k + 1] ? tap.e + 7 + job.sums.distance(sums[k][v]).e : ABSENT);
    }
    i128 total = 0;
    UNROLL for (int k = 0; k <= TAPS; k++) total += (i128)x[k] * ((i64)m[k] << max(SLACK + e[k] - most, 0)), lost |= SLACK + e[k] < most && e[k] != ABSENT;
    Tight S(numberOf<4>(total, max(most, -2000) - SLACK));
    const auto whole = S.code<GATE>(job.gates.site);
    if (lost |= S.rare) rare |= 1 << v;
    gates[v] = job.gates.fitted(first + v, whole, lost);
  }
  job.gates.put(first, gates);
  UNROLL for (int v = 0; v < 4; v++) {
    if (rare >> v & 1) gates[v].cell = copy->gateSlowly(first + v, back);
  }

  Number<2> values[4];
  int length = NO_LENGTH;
  UNROLL for (int v = 0; v < 4; v++) {
    const Numbers x(GATE, gates[v].cell);
    const int rate = x.rate * x.E().m.w[0], a = 29 - highestBit(x.size), b = 29 - highestBit(rate);
    values[v] = numberOf<2>(i64(x.size << a) * (rate << b), x.E().e - a - b), length = max(length, values[v].length());
  }
  const int scale = FLOORED ? max(__reduce_max_sync(~0u, length) - GRID - WHOLE_BITS, 0) : 0;
  const Number<1> by = FLOORED ? numberOf<1>(1 << 29, -29 - GRID - scale) : numberOf<1>(job.lists.key[first / CHANNELS] << 16, UP_GRID - 16);
  UNROLL for (int v = 0; v < 4; v++) {
    Tight S(values[v] * by);
    const auto whole = S.template code<FLOORED ? WHOLE : STORE>(job.codes.site);
    codes[v] = S.rare ? encodeUnusual<WORDS>(job.codes.site, job.codes.heap, first + v, values[v] * by) : job.codes.fitted(first + v, whole);
  }
  put(scale);
}

// A warp has a row's floors in a span.
__global__ void __launch_bounds__(32) layFloors(const u32 *scales, const u32 *highest, const BitTable table, const BitTable counts) {
  const u32 i = (32 * blockIdx.y + threadIdx.x) * gridDim.x + blockIdx.x;
  BitWriter out(table, blockIdx.y * gridDim.x + blockIdx.x), count(counts, blockIdx.y * gridDim.x + blockIdx.x);
  out.hot(scales[i], FLOORS - 1), out.end(), count.put(highest[i] - !!scales[i], 8), count.end();
}

// As codeSums, for rows of any multiple of four.
__global__ void __launch_bounds__(128) codeShortRows(const Bare<false> job, const Bare<false> *copy) {
  const u32 i = 4 * (128 * blockIdx.x + threadIdx.x), row = i / job.to.codes.span, j = i % job.to.codes.span;
  if (i >= job.to.codes.n) return;
  if (j >= job.in.sums.w.n) return job.pad(i, true);
  for (u32 v = 0, rare = job.four(row, j, i); rare && v < 4; v++, rare >>= 1)
    if (rare & 1) copy->one(row, j + v, i + v, rare);
}

}  // namespace

CALL(scan_in) {
  Normed n{c, j["bufs"]};
  const auto sums = n.times({"x", "bc", "step"});
  for (int i : {0, 1}) n.code(sums[i], Bare<false>(c, n.b, sums[i], i ? "bc_sums" : "x_sums"));
  const Bare<false> step(c, n.b, sums[2], "step_sums");
  REQUIRE(step.to.codes.span % 4 == 0);
  n.steps.push_back([=, &c, copy = c.constant(&step, 1)] { step.clear(c), codeShortRows<<<ceilDiv(step.to.codes.n, 512), 128, 0, c.stream>>>(step, copy); });
  const Scaled z = n.times({"z"})[0];
  n.code(z, Projection<GATE, 2>{z, {c, n.b, "z_", "gate"}});
  return inTurn(n.steps);
}

CALL(scan_conv) {
  const Json &b = j["bufs"];
  const bool floored = j["args"]["part"].text == "bc";
  Convolution job{{c, b, "sums", "bare_sums"}, {c, b, "gate_", "scan_gate"}, {c, b, "", floored ? "scan_whole" : "scan_x"}, c.at<u16>(b["out"])};
  if (b.has("layout")) job.layout = c.at<u32>(b["layout"]);
  job.lists = {c, b}, job.s = ScanShape(c), job.width = job.sums.span, job.taps = c.at<uint2>(b["taps"]), job.bias = c.at<u16>(b["bias"]);
  const int tokens = job.s.tokens(), rows = job.width / 128;
  BitTable floors{}, counts{};
  if (floored) job.wholes = {c, b["out"]}, floors = {c, b["floors"], tokens / 32 * rows, FLOORS - 1}, counts = {c, b["counts"], tokens / 32 * rows, 8}, job.highest = c.scratch<u32>(tokens * rows);
  REQUIRE(job.width == (floored ? 2 * STATES * job.s.groups : CHANNELS * job.s.heads) && c.buffer(b["taps"]).n == TAPS * job.width && !b.has("last"));
  return [=, &c, copy = c.constant(&job, 1)] {
    job.gates.clear(c), job.codes.clear(c);
    (floored ? convolve<true> : convolve<false>)<<<dim3(rows, tokens / 4), 128, 0, c.stream>>>(job, copy, AnyCodes::padsAll(c));
    if (floors.rows) layFloors<<<dim3(rows, tokens / 32), 32, 0, c.stream>>>(job.lists.floor, job.highest, floors, counts);
  };
}

}  // namespace exact
