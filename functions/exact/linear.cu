// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls that multiply by weights.
#include "linear.cuh"

namespace exact {
namespace {

constexpr int VALUE_WORDS = 2, STREAM_WORDS[] = {2, 3}, GATE_WORDS[] = {2, 3}, NEURON_WORDS[] = {3, 3};
using floats::PARTS;

template <bool ROUTED> struct Neurons {
  Scaled gate;
  Target<GATE, GATE_WORDS[ROUTED]> gates;
  Bare<ROUTED> ups;
  Target<STORE, NEURON_WORDS[ROUTED]> neurons;

  Neurons(Card &c, const Json &b, Scaled gate, Scaled up, const std::string &part = PARTS[ROUTED])
      : gate(gate), gates(c, b, part + "gate_", part + "gate"), ups(c, b, up, part + "up_sums"), neurons(c, b, part, part + "neuron") {}
  void clear(Card &c) const { gates.codes.clear(c), ups.clear(c), neurons.codes.clear(c); }
  DEVICE void pad(u32 i, bool all) const { gates.pad(i, all), ups.pad(i, all), neurons.pad(i, all); }

  DEVICE u32 four(int row, int j, u32 i) const {
    Number<3> sums[4];
    Number<1> r;
    ups.in.sums.prefetch(row, j);
    u32 rareGates = gate.load<ROUTED>(row, j, sums, r);
    const Run<Cell, 4> cells = gates.put(i, rareGates, [&](int v) { return scaled(sums[v], r); });
    const u32 rareUps = ups.four(row, j, i, sums, r);
    u32 rare = rareGates | rareUps;
    neurons.put(i, rare, [&](int v) {
      const Numbers x(GATE, cells.at[v]);
      const int rate = x.rate * x.E().m.w[0], a = 30 - highestBit(x.size), b = 30 - highestBit(rate);
      const Tight up(scaled(sums[v], r));
      if (up.rare) rare |= 1 << v;
      return up.number() * numberOf<2>(i64(x.size << a) * (rate << b), x.E().e - a - b);
    });
    return rare | rareGates << 4 | rareUps << 8;
  }

  __device__ __noinline__ void one(int row, int j, u32 i, u32 rare) const {
    Long sum, u;
    if (rare >> 4 & 1) gate.add(sum, row, j), gates.put(i, sum);
    const Number<2> value = valueOf(GATE, gates.codes.cell(i));
    ups.in.add(u, row, j);
    sum.low = sum.high, sum.add(u, (i64)value.m.w[1] << 32 | value.m.w[0], value.e), neurons.put(i, sum);
    if (rare >> 8 & 1) ups.one(row, j, i, u);
  }
};

template <int N> struct Update {
  Sums<PLAIN> in[N];
  const u16 *stream;
  Target<STORE, STREAM_WORDS[N - 1]> to;

  void clear(Card &c) const { to.codes.clear(c); }
  DEVICE void pad(u32 i, bool all) const { to.pad(i, all); }

  DEVICE u32 four(int row, int j, u32 i) const {
    const u64 old = __ldg((const u64 *)(stream + i));
    Number<2> terms[N + 1][4];
    Number<N + 2> sums[4];
    u32 rare = 0;
    if (N > 1) in[N - 1].prefetch(row, j);
    UNROLL for (int p = 0; p < N; p++) rare |= in[p].load(row, j, terms[p]);
    UNROLL for (int v = 0; v < 4; v++) {
      terms[N][v] = fromBf16(old >> 16 * v).resized<2>();
      sums[v] = numberOf<N + 2>(0, max(max(terms[0][v].e, terms[N - 1][v].e) + 63, terms[N][v].e + 8) + 6 - 32 * (N + 2));
      UNROLL for (int p = 0; p <= N; p++) {
        sums[v].m = sums[v].m + (terms[p][v].m.template resized<N + 2>() << (terms[p][v].e - sums[v].e));
        rare |= (terms[p][v].e < sums[v].e && !isZero(terms[p][v].m)) << v;
      }
    }
    to.put(i, rare, [&](int v) { return sums[v]; });
    return rare;
  }

  __device__ __noinline__ void one(int row, int j, u32 i, u32) const {
    Long sum(fromBf16(stream[i]));
    for (auto &sums : in) sums.addWhole(sum, row, j);
    to.put(i, sum);
  }
};

struct Router {
  static constexpr int LOGIT = 26, SHARE = 14, STEP = 36, SIGMOID = 8, SEATS = 8, ROW = 3 * LOGIT + SHARE + STEP + SIGMOID + 2 * SEATS;  // words
  Scaled logits;
  const u16 *dense;
  const int2 *steps;
  int count;
  Codes<3> gaps;
  u32 *words, *choice, *shares;

  // One of a token's words.
  __device__ u32 word(int row, Long &t, int at) const {
    if (at < LOGIT) return t.add(1, LIFT), t.window(NORMED_GRID + 32 * at);
    t.add(Number<1>{fromBf16(*dense).m, fromBf16(*dense).e + LIFT});
    const int coarse = t.length() > 10 ? t.fill() ^ INT_MAX : t.window(-20);
    int step = 0;
    for (int d = 1024; d; d /= 2) step += step + d <= count && steps[step + d - 1].x <= coarse ? d : 0;
    const u32 share = shares[row] = step ? steps[step - 1].y : 0;
    if (at < 3 * LOGIT) {
      const int over = at >= 2 * LOGIT, end = step + over, inner = end && end <= count;
      t.add(inner ? -steps[end - 1].x : end ? -2 : 1, inner ? -20 : LIFT);
      return t.window(NORMED_GRID + at % LOGIT * 32) ^ -over;
    }
    if ((at -= 3 * LOGIT) < SHARE) return logits.sums.times(logits.factor(row), share).window(GRID + NORM_GRID + 32 * at);
    return (at -= SHARE) < STEP ? numberOf<1>(1, step).window(32 * at) : fromBf16(share).window(GRID + 32 * (at - STEP));
  }
};

template <int N> DEVICE Words<N> largestInWarp(Words<N> x) {
  bool ahead = true;
  UNROLL for (int l = N - 1; l >= 0; l--) {
    const u32 most = l == N - 1 ? __reduce_max_sync(~0u, (int)x.w[l]) : __reduce_max_sync(~0u, ahead ? x.w[l] : 0);
    ahead &= x.w[l] == most, x.w[l] = most;
  }
  return x;
}

// A block takes a token, and a thread an expert.
__global__ void __launch_bounds__(256) chooseExperts(const Router *router) {
  constexpr int N = Router::LOGIT;
  __shared__ Words<N> bests[8];
  __shared__ u32 tied[8];
  const Router &r = *router;
  const i64 row = blockIdx.x, experts = r.logits.sums.w.outputs, e = min(threadIdx.x, u32(experts - 1));
  Long logit;
  Words<N> own;
  r.logits.add(logit, row, e);
  UNROLL for (int l = 0; l < N; l++) own.w[l] = logit.window(NORMED_GRID - 8 + 32 * l) + (l ? 0 : 255 - e);
  bests[threadIdx.x / 32] = largestInWarp(own);
  __syncthreads();
  const u32 choice = r.choice[row] = ~largestInWarp(bests[threadIdx.x % 8]).w[0] & 255, seats = roundUp(experts, 128);
  auto takeBest = [&] { logit.low = logit.high, r.logits.add(logit, row, choice); };

  Code<3> gap = {wordsOf<3>(0), r.gaps.site.last, {0, 0}};
  if (threadIdx.x < experts) {
    const Number<1> factor = r.logits.factor(row);
    takeBest(), r.logits.sums.addWhole(logit, row, e, {-factor.m, factor.e});
    gap = r.gaps.encode<SIGN>(row * seats + e, logit);
  }
  if (threadIdx.x < seats) r.gaps.put(row * seats + threadIdx.x, gap);
  tied[threadIdx.x / 32] = __ballot_sync(~0u, threadIdx.x < seats && gap.level == r.gaps.site.last);
  __syncthreads();

  if (threadIdx.x >= r.ROW) return;
  u32 &word = r.words[row * r.ROW + threadIdx.x];
  const int at = threadIdx.x - (r.ROW - 2 * r.SEATS), from = at - r.SEATS + (choice + 1) / 32;
  if (at < 0) takeBest(), word = r.word(row, logit, threadIdx.x);
  else if (at < r.SEATS) word = numberOf<1>(1, choice).window(32 * at);
  else word = __funnelshift_r(from < 8 ? tied[from] : 0, from < 7 ? tied[from + 1] : 0, choice + 1);
}

}  // namespace

CALL(exact_qkv) {
  Normed n{c, j["bufs"]};
#ifdef CHAIN
  if (!n.b.has("q")) {
    const auto sums = n.times({"k", "v"});
    n.code(sums[0], Bare<false>(c, n.b, sums[0], "k_sums"));
    n.code(sums[1], Projection<STORE, VALUE_WORDS>{sums[1], {c, n.b, "v_", "value"}});
    return inTurn(n.steps);
  }
#endif
  const auto sums = n.times({"q", "k", "v"});
  for (int i : {0, 1}) n.code(sums[i], Bare<false>(c, n.b, sums[i], i ? "k_sums" : "q_sums"));
  n.code(sums[2], Projection<STORE, VALUE_WORDS>{sums[2], {c, n.b, "v_", "value"}});
  return inTurn(n.steps);
}

CALL(exact_route) {
  Normed n{c, j["bufs"]};
  std::vector<int2> steps;
  for (const Json &pair : c.config()["sigmoid"]) steps.push_back(make_int2(pair.nums()[0], pair.nums()[1]));
  auto words = [&](const char *role) { return c.at<u32>(n.b[role]); };
  const Router r{n.times({"router"})[0], c.at<u16>(n.b["dense"]), c.constant(steps), (int)steps.size(), {c, n.b, "gap_", "margin"}, words("words"), words("choice"), words("share")};
  const i64 tokens = n.tokens, experts = r.logits.sums.w.outputs;
  REQUIRE(experts <= 256 && r.gaps.n == tokens * roundUp(experts, 128) && c.buffer(n.b["words"]).n == tokens * r.ROW);
  n.steps.push_back([=, &c, router = c.constant(&r, 1)] { r.gaps.clear(c), chooseExperts<<<tokens, 256, 0, c.stream>>>(router); });
  return inTurn(n.steps);
}

CALL(exact_neurons) {
  Normed n{c, j["bufs"]};
  if (n.b.has("choice")) {
    const auto sums = n.times({"routed_gate", "routed_up"}, true);
    n.code(sums[0], Neurons<true>(c, n.b, sums[0], sums[1]));
  }
  const auto sums = n.times({"gate", "up"});
  n.code(sums[0], Neurons<false>(c, n.b, sums[0], sums[1]));
  if (n.b.has("choice")) n.steps.push_back([&c] { c.barrier(); });
  return inTurn(n.steps);
}

#ifndef HYBRID
CALL(exact_add) {
  const Json &b = j["bufs"];
  const int width = c.config()["width"].num(), tokens = c.buffer(b["stream"]).n / width, inputs = c.buffer(b["in"]).n / tokens;
  const u16 *stream = c.at<u16>(b["stream"]), *x = c.at<u16>(b["in"]);
  const std::string site = b.has("choice") ? "long_stream" : "stream";
  const AnyCodes codes(c, b, "", site);
  REQUIRE(codes.n == (i64)tokens * width);
  const Weights w(c, {Matrix(c, b["weights"], inputs, width)});
  const Product<PLAIN> product(c, tokens, inputs, width);
  Matrix row = w.parts[0];  // An empty layer has a live stream too.
  row.n = codes.row == width ? codes.live : width;
  const Step dense = [=] { product.prepare(w), product.multiply(w, x, nullptr, tokens); };
  if (!b.has("choice")) return inTurn({dense, coding(c, tokens, row, Update<1>{{product.sums(w, 0, x, nullptr)}, stream, {c, b, "", site}})});

  const u16 *y = c.at<u16>(b["routed_in"]);
  const Weights experts(c, {Matrix(c, b["routed_weights"], inputs, width, true)});
  Product<PLAIN> routed = product;
  routed.keepApart(), routed.routeBy(b["choice"]);
  const Update<2> update{{product.sums(w, 0, x, nullptr), routed.sums(experts, 0, y, nullptr)}, stream, {c, b, "", site}};
  return inTurn({[=] { routed.route(experts, y, nullptr); }, dense, coding(c, tokens, row, update), [&c] { c.barrier(); }});
}
#endif

}  // namespace exact
