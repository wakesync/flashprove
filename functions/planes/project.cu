// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call ints_project for long requests. It follows ../ints/project.cu.
#include "../ints/linear.cuh"

#include "../ints/wide.cuh"
#include "common.cuh"

namespace ints::spread {

// A finer v's sums, from two digits of x and two of the weights. The cap on a line keeps them to a word.
struct StoreFiner {
  static constexpr int RADIX = 256;
  static constexpr bool TWO_MATRICES = true;
  Digits out;
  int lines;

  DEVICE StoreFiner tile(int, u32) const { return *this; }
  DEVICE void operator()(const i32 (&sums)[2][16], const Turn &turn) const {
    u32 w[16];
    uint4 digits[4];
    UNROLL for (int i = 0; i < 16; i++) w[i] = sums[0][i] + 256u * sums[1][i] + BIAS;
    toDigits(w, digits), turn.forth(digits);
    UNROLL for (int d = 0; d < 4; d++) {
      if (turn.live) __stcs((uint4 *)(out.p + d * out.n + (i64)turn.token * lines + turn.line), digits[d]);
    }
  }
};

namespace {

constexpr int THREADS = 128, FINER = 8;

// A warp's 32 runs, in shared memory.
struct Gathered {
  const Table &t;
  const int words = 32 / t.slots * t.rows, lane = threadIdx.x % 32, starts[2] = {t.offset(lane / 4 * 4 + lane / 2 % 2), t.offset(lane / 4 * 4 + lane / 2 % 2 + 2)};

  DEVICE u32 *places() const {
    extern __shared__ __align__(16) u32 shared[];
    return shared + threadIdx.x / 32 * words;
  }
  DEVICE void lay(int first, int planes, u32 (&w)[2][16]) const {
    if (t.width) layRun(places() + starts[0] + first, planes, w[0]), layRun(places() + starts[1] + first, planes, w[1]);
  }
  DEVICE void send() const {
    if (!t.width) return;
    for (int i = t.slots * t.width; i < t.rows && lane * t.rows < words; i++) places()[lane * t.rows + i] = 0;
    sendPlaces(lane == 0, t.p + (i64)((blockIdx.x * THREADS + threadIdx.x) / 32) * words, places(), words);
  }
};

// What long requests add (WHOLE.md): a factor for each chunk, and the remainders of the short vectors. Either may be absent.
struct Longer {
  const i64 *warmth;
  u32 chunk, period;  // The angles begin again after the last.
  Digits factor, mean;
  Field left;
  u32 half;  // of the units that it rounds to
};

// Rotates and rounds q or k. Four threads have a head, and each of them 16 pairs of coordinates.
struct Rounding {
  Digits sums, out;
  const short2 *angles;  // by position, kind of head and pair, or null
  const int *scale;
  Factors factors;
  u32 heads, positions, kinds;
  int shift;
  const u32 *layout;  // the span from which each span's positions count, or null if requests don't share slots
  const u32 *places;  // each row's position, if a call gives them
  Longer longer;
  bool begins;  // whether requests begin on this card

  DEVICE u32 position(u32 token) const { return places ? __ldg(places + token) : token % positions - (layout ? 32 * __ldg(layout + token / 32) : 0); }

  // Takes the sums' bytes.
  DEVICE void operator()(u32 token, u32 head, i64 at, u32 (&w)[2][16], const Gathered &planes) const {
    const u32 pair = threadIdx.x % 4 * 16, m = longer.warmth ? longer.warmth[(position(token) + 1) / longer.chunk] : factors[at / HEAD];
    const short2 *own = angles + ((longer.period ? position(token) % longer.period : position(token)) * kinds + (head & (kinds - 1))) * (HEAD / 2) + pair;
    u32 values[2][16];
    alignas(16) int factor[4];
    alignas(16) short2 angle[4] = {{1, 0}, {1, 0}, {1, 0}, {1, 0}};
    UNROLL for (int i = 0; i < 16; i++) {
      if (i % 4 == 0) *(int4 *)factor = __ldg((const int4 *)(scale + head * (HEAD / 2) + pair + i));
      if (i % 4 == 0 && angles) *(int4 *)angle = __ldg((const int4 *)(own + i));
      const int cos = factor[i % 4] * angle[i % 4].x, sin = factor[i % 4] * angle[i % 4].y, sum[2] = {int(w[0][i] - BIAS), int(w[1][i] - BIAS)};
      UNROLL for (int k = 0; k < 2; k++) {
        const u64 y = ((i64)cos * sum[k] + (i64)(k ? sin : -sin) * sum[1 - k]) * m + ((2ull * BIAS + 1) << (shift - 1));
        values[k][i] = __funnelshift_r(y, y >> 32, shift), w[k][i] = y;
      }
    }
    if (out.count) storeBytes(out.p + at, out.n, 2, values[0]), storeBytes(out.p + at + HEAD / 2, out.n, 2, values[1]);
    planes.lay(0, shift, w);
    if (!longer.factor.count) return;
    const u32 block = (token + (position(token) < 32) * positions - 32) / 128, times = longer.factor[at / HEAD];
    UNROLL for (int k = 0; k < 2; k++) {
      loadBytes(longer.mean.p + (block * heads + head) * HEAD + k * HEAD / 2 + pair, longer.mean.n, min(longer.mean.count, 2), w[k]);
      UNROLL for (int i = 0; i < 16; i++) w[k][i] = times * (values[k][i] - w[k][i]) + longer.half;
    }
    planes.lay(longer.left.first, longer.left.planes, w);
  }
};

DEVICE void loadSums(const i8 *p, i64 n, u32 (&w)[2][16], int count = 3) { loadBytes(p, n, count, w[0]), loadBytes(p + HEAD / 2, n, count, w[1]); }

__global__ void __launch_bounds__(THREADS) roundQueries(Rounding q, Table table) {
  const u32 row = (blockIdx.x * THREADS + threadIdx.x) / 4, token = row / q.heads, head = row % q.heads;
  const i64 at = ((i64)token * q.heads + head) * HEAD + threadIdx.x % 4 * 16;
  u32 w[2][16];
  loadSums(q.sums.p + at, q.sums.n, w);
  const Gathered planes{table};
  q(token, head, at, w, planes), planes.send();
}

struct Values {
  Digits sums, out;
  int shift, bits, top, finer;
};

// The sums may have only so many heads, which then repeat. They are written out in full, where there is a buffer for that.
__global__ void __launch_bounds__(THREADS) roundKeys(Rounding k, Values v, u32 heads, Digits fullK, Digits fullV, Digits firstK, Digits firstV, Table table) {
  const u32 row = (blockIdx.x * THREADS + threadIdx.x) / 4, token = row / k.heads, head = row % k.heads;
  const u32 pair = threadIdx.x % 4 * 16, first = head * HEAD + pair;
  const i64 at = ((i64)token * k.heads + head) * HEAD + pair, from = (i64)(token * heads + head % heads) * HEAD + pair;
  const bool starts = k.begins && k.position(token) == 0;
  u32 keys[2][16], values[2][16], codes[16];
  loadSums(starts ? firstK.p + first : k.sums.p + from, starts ? +firstK.n : +k.sums.n, keys);
  loadSums(starts ? firstV.p + first : v.sums.p + from, starts ? +firstV.n : +v.sums.n, values, 3 + (v.finer && !starts));
  const Gathered planes{table};
  if (v.finer) {
    u32 lowest[2][16];
    UNROLL for (int i = 0; i < 32; i++) {
      u32 &w = values[i / 16][i % 16];
      w = starts ? w << FINER | 128 : w, lowest[i / 16][i % 16] = w - BIAS;
    }
    planes.lay(k.shift, FINER, lowest);
  }
  UNROLL for (int h = 0; h < 2; h++) {
    const i64 own = at + h * (HEAD / 2);
    if (starts || heads < k.heads) storeBytes(fullK.p + own, fullK.n, fullK.count, keys[h]), storeBytes(fullV.p + own, fullV.n, fullV.count, values[h]);
    UNROLL for (int i = 0; i < 16; i++) {
      int half = 1 << (v.bits - 1), y = (int(values[h][i] - BIAS) >> v.finer) + (1 << (v.shift - 1)), code = (y >> v.shift) + half, excess = clamp(code, v.bits, v.top);
      values[h][i] = (excess << v.bits | code) << v.shift | (y & ((1 << v.shift) - 1)), codes[i] = code - half + BIAS;
    }
    storeBytes(v.out.p + own, v.out.n, v.out.count, codes);
  }
  planes.lay(k.shift + v.finer, k.longer.left.first - k.shift - v.finer, values);
  k(token, head, at, keys, planes), planes.send();
}

struct Angles {
  std::vector<short2> table;
};

__global__ void pairAngles(Digits cos, Digits sin, short2 *out) {
  int at = blockIdx.x * blockDim.x + threadIdx.x;
  out[at] = make_short2(cos[at], sin[at]);
}

}  // namespace

Step project(Card &c, const Json &j) {
  const Json &args = j["args"], &config = c.config();
  Digits features(c, j, "features"), firstK(c, j, "first_k"), firstV(c, j, "first_v"), cos(c, j, "cos"), sin(c, j, "sin");
  Table queries(c, j, "queries"), keys(c, j, "keys");
  const Share share(c, j);
  int tokens = share.tokens(), keyHeads = keyHeadsOf(c, j, firstK.n / HEAD) / share.parts;
  u32 positions = share.positions, kinds = cos.count || args.has("angles") ? 2 : 1;
  for (Digits *first : {&firstK, &firstV}) first->p += share.own * keyHeads * HEAD;
  i64 depth = features.n / tokens;

  std::vector<Step> steps;
  auto product = [&](std::string name) {
    Digits sums(c, j, name + "_sum"), weights(c, j, "w" + name);
    if (!weights.count) return sums;
    int lines = name == "q" ? weights.n / depth : keyHeads * HEAD, used = depth - spareOf(c, j["bufs"]["w" + name], 1);
    const bool finer = args[name].has("finer");
    if (sums.n != (i64)tokens * lines) sums.count = 3 + finer, sums.n = (i64)tokens * lines, sums.p = c.scratch<i8>(sums.count * sums.n);
    REQUIRE(sums.count == 3 + finer && weights.count == 1 + finer && depth % 16 == 0);
    const Digits x(c, j, "x");
    const int width = x.n / tokens;
    if (finer) steps.push_back([=, &c] { linear(c, {x.p, weights.p, tokens, lines, width, width, weights.n, width, x.n}, StoreFiner{sums, lines}); });
    else steps.push_back([=, &c] { linear(c, {features.p, weights.p, tokens, lines, (int)roundUp(used, 16), depth}, StoreSums{sums.p, sums.n, lines}); });
    return sums;
  };

  auto &table = c.state<Angles>().table;
  for (size_t i = table.size(); i < config["cos"].size(); i++) table.push_back(make_short2(config["cos"][i].num(), config["sin"][i].num()));
  const short2 *angles = cos.count ? c.scratch<short2>(cos.n) : args["rotary"].flag() && args["angles"].num() >= 0 ? c.constant(table) + args["angles"].num() * positions * HEAD : nullptr;
  if (cos.count) steps.push_back([=, &c] { pairAngles<<<2 * cos.n / HEAD, HEAD / 2, 0, c.stream>>>(cos, sin, (short2 *)angles); });
  auto rounding = [&](std::string name) {
    std::vector<i64> scale = share.of(args[name]["scale"], HEAD / 2);
    int shift = args[name]["shift"].num();
    REQUIRE(shift < 32 && std::ranges::max(scale) < 1 << (angles ? 16 : 30));
    bool idle = !args.has(name + "_norm") || ((skipsPadding(c) || args.has("angles")) && !args[name + "_norm"].has("weights"));
    u32 heads = 2 * scale.size() / HEAD;
    auto [factors, find] = normFactors(c, j, name, {c, j, name + "_sum"}, heads, idle);
    const bool warm = name == "q" && !angles && config.has("warmth");
    const Field left = fieldOf(j, name == "k" ? "keys" : "queries", "left");
    const int split = args["far"]["split"].num();
    std::vector<i64> warmth = config["warmth"].nums();
    u32 alike = config["chunk"].num();
    if (warm && !config["warm_from"].num(1)) {  // A step then falls one position later, so each position is listed.
      warmth.resize(1);
      for (u32 i = 0; i < std::max<u32>(positions, config["longest"].num()); i++) warmth.push_back(config["warmth"][i / alike].num());
      alike = 1;
    }
    const Longer longer{warm ? c.constant(warmth) : nullptr, alike, (u32)config["period"].num(config["chunk"].num()), {c, j, name + "_factor"},
                        name == "k" ? Digits(c, j, "mean") : Digits(), left, (1u << left.planes >> 1) + (split ? 1u << (left.planes - split - 1) : 0)};
    return std::pair{Rounding{product(name), Digits(c, j, name), angles, c.constant(std::vector<int>(scale.begin(), scale.end())), factors,
                              heads, positions, kinds, shift, j["bufs"].has("layout") ? c.at<u32>(j["bufs"]["layout"]) : nullptr,
                              j["bufs"].has("places") ? c.at<u32>(j["bufs"]["places"]) : nullptr, longer,
                              !config.has("spread") || share.parts > 1 || !c.id},
                     find};
  };
  auto q = rounding("q"), k = rounding("k");
  Values v{product("v"), Digits(c, j, "v"), (int)args["v"]["shift"].num(), (int)args["v"]["bits"].num(), (int)args["v"]["top"].num(),
           args["v"].has("finer") ? FINER : 0};
  REQUIRE(32 % (queries.slots * queries.skip) == 0 && 32 % (keys.slots * keys.skip) == 0 && k.first.longer.left.first <= k.first.shift + v.finer + 32);
  const int queryBlocks = tokens / 32 * q.first.heads, keyBlocks = tokens / 32 * k.first.heads;
  const int queryBytes = 4 * THREADS / queries.slots * queries.rows, keyBytes = 4 * THREADS / keys.slots * keys.rows;
  Digits fullK(c, j, "k_sum"), fullV(c, j, "v_sum");
  auto layKeys = [=, &c] { roundKeys<<<keyBlocks, THREADS, keyBytes, c.stream>>>(k.first, v, v.sums.n / tokens / HEAD, fullK, fullV, firstK, firstV, keys); };

  return [=, &c] {
    for (const Step &step : steps) step();
    if (k.first.factors.list) layKeys();  // for the full sums alone
    q.second(), k.second();
    roundQueries<<<queryBlocks, THREADS, queryBytes, c.stream>>>(q.first, queries);
    layKeys();
  };
}

}  // namespace ints::spread
