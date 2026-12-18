// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The neurons.
#include <numeric>

#include "../ints/linear.cuh"
#include "common.cuh"

namespace gained {
namespace {

// The gates' sums times their scales, in four digits.
struct StoreScaled {
  i8 *out;
  i64 stride;
  int lines;
  const i8 *scale;
  i32 own[2][2];

  DEVICE StoreScaled tile(int first, u32 thread) const {
    StoreScaled s = *this;
    UNROLL for (int i = 0; i < 4; i++) s.own[i / 2][i % 2] = __ldg(scale + first + i / 2 * 128 + thread / 32 * 16 + thread % 32 / 4 * 2 + i % 2);
    return s;
  }
  DEVICE void operator()(const i32 (&sums)[2][16], const ints::Turn &turn) const {
    uint4 digits[8];
    UNROLL for (int h = 0; h < 2; h++) {
      u32 w[16];
      uint4 four[4];
      UNROLL for (int i = 0; i < 16; i++) w[i] = sums[h][i] * own[h][i % 2] + ints::BIAS;
      ints::toDigits(w, four);
      UNROLL for (int d = 0; d < 4; d++) digits[4 * h + d] = four[d];
    }
    turn.forth(digits);
    UNROLL for (int d = 0; d < 8; d++) {
      if (turn.live) __stcs((uint4 *)(out + d % 4 * stride + (i64)turn.token * lines + turn.line + d / 4 * 128), digits[d]);
    }
  }
};

// The gates' input: the stream times its share of the factor.
struct Shared {
  static constexpr int CUT = SHARE + STREAM.bits - INNER;
  Digits<15> x, factor;
  Table<SHARE + 1 + 2 * (FACTOR - SHARE + 1) + 2> words;
  Table<CUT + INNER> table;
  u8 *features;
  const u32 *book;
  int width;

  DEVICE auto share(i64 token, u64 &out) const {
    const u64 f = factor[token];
    return nearest<SHARE + 1, FACTOR - SHARE + 1>(f, (f >> SHARE) + 1, out);
  }
};

__global__ void __launch_bounds__(256) shareRows(Shared c) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x), token = at / c.width;
  u64 share;
  i32 x[4];
  u32 w[4];
  Bits<c.CUT + INNER> planes[4];
  c.share(token, share), c.x.load(at, x);
  UNROLL for (int i = 0; i < 4; i++) {
    const i32 scaled = (i32)share * x[i] + (STREAM.middle << SHARE);
    planes[i] = field<c.CUT + INNER>(scaled), w[i] = __ldg(c.book + (scaled >> c.CUT));
  }
  c.table.store(at, planes);
  floats::turnBytes(w);
  UNROLL for (int i = 0; i < 2; i++) *(u32 *)(c.features + (2 * token + i) * c.width + at % c.width) = w[i];
}

__global__ void shareWords(Shared c) {
  const int token = 32 * blockIdx.x + threadIdx.x;
  u64 share;
  c.words.store(token, c.share(token, share));
}

// As Lifted in gadgets.py.
struct Neurons {
  static constexpr int PLANES = GATE.total + GATE.marks + 2 + H_SHIFT;
  Digits<SUM + GATE_SCALE> gate;
  Digits<SUM> up;
  Digits<15> factor;
  Digits<7> slopes;
  Digits<15> levers;
  Digits<23> curve, h;
  Table<PLANES> table;
  const int4 *pieces;  // start, code, slope with 256 times the lift, and zero, for each multiple of 2^grid
  u32 grid, last;
  i32 most;
};

__global__ void __launch_bounds__(256) layNeurons(Neurons c, int lines) {
  const i64 at = 4 * ((i64)blockIdx.x * blockDim.x + threadIdx.x), factor = (c.factor[at / lines] >> SHARE) + 1;
  i32 gate[4], up[4], slope[4], lever[4], s[4], h[4];
  Bits<c.PLANES> planes[4];
  c.gate.load(at, gate), c.up.load(at, up);
  UNROLL for (int i = 0; i < 4; i++) {
    const i64 a = factor * gate[i];
    const i32 cut = a >> GATE.cut, sign = cut >> 31, one = sign | 1, past = cut >= c.most;
    const int4 p = __ldg(c.pieces + min((u32)(cut ^ sign) >> c.grid, c.last));
    const auto [start, code, both, zero] = past ? int4{c.most, p.y, 256 - (1 << (GATE.slope - 1)), 2 * c.most} : p;
    const i32 u = start + (((cut ^ sign) - start) & ((1 << GATE.held) - 1)), steep = (signed char)both, lift = past ? 0 : both >> 8;
    slope[i] = one * steep, lever[i] = one * (u - zero), s[i] = steep * (u - zero) + one * ((u << (GATE.slope - 1)) + lift);
    planes[i] = field<GATE.total>(a - ((i64)(one * start) << GATE.cut)) + field<GATE.marks + 1>(code ^ sign) + field<1>(past) + shifted<H_SHIFT>((i64)s[i] * up[i], h[i]);
  }
  if (c.slopes.p) c.slopes.store(at, slope);
  if (c.levers.p) c.levers.store(at, lever);
  if (c.curve.p) c.curve.store(at, s);
  if (c.h.p) c.h.store(at, h);
  if (c.table.p) c.table.store(at, planes);
}

}  // namespace

CALL(gained_gates) {
  const Json &b = j["bufs"];
  const Rows x(c, b["features"]), shared(c, b["shared"]), gate(c, b["w_gate"]), up(c, b["w_up"]);
  const Digits<7> scale(c, b["w_gate_scale"]);
  const Digits<SUM + GATE_SCALE> gates(c, b["gate_sums"]);
  const Digits<SUM> ups(c, b["up_sums"]);
  const int lines = scale.n, tokens = ups.n / lines, length = x.next / tokens;
  REQUIRE(lines % 256 == 0);
  const Shared input{{c, b["x"]}, {c, b["factor"]}, {c, b["share"], tokens}, {c, b["input"], (i64)tokens * length / 2}, c.at<u8>(b["shared"]), featureBook(c, "inner"), length / 2};
  return [=, &c] {
    shareRows<<<(i64)tokens * input.width / 1024, 256, 0, c.stream>>>(input);
    shareWords<<<tokens / 32, 32, 0, c.stream>>>(input);
    ints::linear(c, {shared.p, gate.p, tokens, lines, length}, StoreScaled{(i8 *)gates.p, gates.n, lines, (const i8 *)scale.p});
    ints::linear(c, {x.p, up.p, tokens, lines, length}, ints::StoreSums{(i8 *)ups.p, ups.n, lines});
  };
}

CALL(gained_neurons) {
  const Json &b = j["bufs"], &curve = c.config()["gates"]["gelu"];
  Neurons n{{c, b["gate"]}, {c, b["up"]}, {c, b["factor"]}, optional<7>(c, b, "slope"), optional<15>(c, b, "lever"), optional<23>(c, b, "silu"), optional<23>(c, b, "h")};
  n.table = {c, b["table"], n.up.n};
  const std::vector<i64> starts = curve["starts"].nums();
  std::vector<int4> all;
  n.grid = __builtin_ctz(std::reduce(starts.begin(), starts.end(), i64(0), std::bit_or()));
  for (size_t i = 0; i < starts.size(); i++) {
    auto number = [&](const char *key) { return (i32)curve[key][i].num(); };
    all.resize(starts[i] >> n.grid, i ? all.back() : int4{});
    all.push_back({number("starts"), number("codes"), number("slopes") + 256 * number("lifts"), number("zeros")});
  }
  n.pieces = c.constant(all), n.last = all.size() - 1, n.most = starts.back() + (1 << GATE.held);
  if (n.curve.p) c.attached<EntryRange>(b["silu"]).bits = GATE.held + GATE.slope + 1;
  return [=, &c] { layNeurons<<<n.up.n / 1024, 256, 0, c.stream>>>(n, n.up.n / n.factor.n); };
}

}  // namespace gained
