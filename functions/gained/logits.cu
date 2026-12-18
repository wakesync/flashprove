// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Capped logits.
#include "common.cuh"

namespace gained {
namespace {

constexpr int PLANES = CAP_TOTAL + CAP_MARKS, ROWS = 256;  // of one product

struct Curve {
  const i64 *starts, *codes, *slopes, *zeros, *lifts;
  int pieces, capped, gain;
  Table<PLANES> table;
  Digits<15> slope, lever;

  Curve(Card &c, const Json &j)
      : capped(j["args"]["capped"].num()), gain(j["args"]["gain"].num()), slope(optional<15>(c, j["bufs"], "slope")), lever(optional<15>(c, j["bufs"], "lever")) {
    auto column = [&](const char *key) { return c.constant(c.config()["cap"][key].nums()); };
    starts = column("starts"), codes = column("codes"), slopes = column("slopes"), zeros = column("zeros"), lifts = column("lifts");
    pieces = c.config()["cap"]["starts"].nums().size(), table = {c, j["bufs"]["table"], slope.n};
    REQUIRE(pieces > 0);
  }

  // Leaves the logit.
  DEVICE Bits<PLANES> lay(i64 a, i32 &steep, i32 &arm, i32 &logit) const {
    int piece = 0;
    UNROLL for (int step = 32; step; step /= 2) {
      const int next = min(piece + step, pieces - 1);
      piece = a >> CAP_CUT >= __ldg(starts + next) ? next : piece;
    }
    const i64 start = __ldg(starts + piece), offset = a - (start << CAP_CUT);
    steep = __ldg(slopes + piece);
    arm = (piece && piece + 1 < pieces ? start : 0) + (offset >> CAP_CUT & (1 << CAP_READ) - 1) - __ldg(zeros + piece);
    logit = gain * (steep * arm + (i32)__ldg(lifts + piece));
    return field<CAP_TOTAL>(offset) + field<CAP_MARKS>(__ldg(codes + piece));
  }
};

__global__ void __launch_bounds__(256) layLogits(Curve c, const longlong2 *sums, int4 *logits, i64 first) {
  const i64 quad = (i64)blockIdx.x * blockDim.x + threadIdx.x, at = first + 4 * quad;
  const longlong2 a = sums ? __ldcs(sums + 2 * quad) : longlong2{}, b = sums ? __ldcs(sums + 2 * quad + 1) : a;
  const i64 four[4] = {a.x, a.y, b.x, b.y};
  i32 slope[4], lever[4], logit[4];
  Bits<PLANES> planes[4];
  UNROLL for (int i = 0; i < 4; i++) planes[i] = c.lay(four[i], slope[i], lever[i], logit[i]);
  if (sums) logits[quad] = {logit[0], logit[1], logit[2], logit[3]};
  if (c.table.p) c.table.store(at, planes), c.slope.store(at, slope), c.lever.store(at, lever);
}

// A warp has a token. Without a pitch all take the same line.
__global__ void __launch_bounds__(256) rowSums(Digits<15> X, Digits<15> lines, i64 first, i64 pitch, int length, i64 *out) {
  const i64 token = blockIdx.x * 8 + threadIdx.x / 32;
  i64 sum = 0;
  for (int k = threadIdx.x % 32 * 4; k < length; k += 128) {
    i32 x[4], w[4];
    X.load(token * length + k, x), lines.load(first + token * pitch + k, w);
    UNROLL for (int i = 0; i < 4; i++) sum += x[i] * w[i];
  }
  for (int across = 16; across; across /= 2) sum += __shfl_xor_sync(~0u, sum, across);
  if (threadIdx.x % 32 == 0) out[token] = sum;
}

__global__ void layRows(Curve c, const i64 *sums) {
  const int token = 32 * blockIdx.x + threadIdx.x;
  i32 slope, lever, logit;
  c.table.store(token, c.lay(sums ? sums[token] : 0, slope, lever, logit));
  put(c.slope, token, slope), put(c.lever, token, lever);
}

}  // namespace

CALL(gained_logits) {
  const Json &a = j["args"], &b = j["bufs"];
  const Curve curve(c, j);
  const Rows none(nullptr, 0, 2), X = curve.capped ? Rows(c, b["X"]) : none, W = curve.capped ? Rows(c, b["weights"]) : none;
  const i64 rows = a["slots"].num() * a["rows"].num(), length = a["length"].num(), lines = a["lines"].num(), first = a["first"].num() * a["rows"].num();
  REQUIRE(X.digits == 2 && W.digits == 2 && curve.pieces <= 64);
  i64 *sums = curve.capped ? c.scratch<i64>(std::min<i64>(rows, ROWS) * lines) : nullptr;
  return [=, &c, logits = sums ? c.at<i32>(b["logits"]) : nullptr, skipped = a["at"].num() * a["rows"].num()] {
    for (i64 row = 0; row < rows; row += ROWS) {
      const i64 some = std::min<i64>(ROWS, rows - row);
      if (sums) linear(c, X.from((first + row) * length), W, some, lines, length, sums);
      layLogits<<<some * lines / 1024, 256, 0, c.stream>>>(curve, (longlong2 *)sums, (int4 *)(logits + row * lines), (skipped + row) * lines);
    }
  };
}

CALL(gained_cap_row) {
  const Json &a = j["args"], &b = j["bufs"];
  const Curve curve(c, j);
  const int tokens = curve.slope.n, length = c.buffer(b["X"]).n / tokens;
  i64 *sums = curve.capped ? c.scratch<i64>(tokens) : nullptr;
  const Digits<15> X = sums ? Digits<15>(c, b["X"]) : Digits<15>{}, lines = sums ? Digits<15>(c, b["lines"]) : X;
  return [=, &c, first = a["line"].num(0) * length, pitch = a.has("line") ? 0 : length] {
    if (sums) rowSums<<<tokens / 8, 256, 0, c.stream>>>(X, lines, first, pitch, length, sums);
    layRows<<<tokens / 32, 32, 0, c.stream>>>(curve, sums);
  };
}

}  // namespace gained
