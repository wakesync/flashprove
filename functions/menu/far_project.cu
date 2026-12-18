// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call ints_project, for requests whose chunks lie in several slots (far.py). It is from ../ints/project.cu.
#include "../ints/linear.cuh"

#include "../ints/wide.cuh"
#include "deal.h"

namespace ints::dealt {
namespace {

constexpr int THREADS = 128, CHUNKS = 32, WARM = 1 << 11;  // The last two are joined.py's.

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

// Rotates and rounds q or k. Four threads have a head, and each of them 16 pairs of coordinates.
struct Rounding {
  Digits sums, out;
  const short2 *angles, *further;  // by position, kind of head and pair, or null; a second turn, by slot, kind and pair
  const int *scale;
  Factors factors;
  u32 heads, positions, kinds;
  int shift;

  // Takes the sums' bytes, and lays the remainders. With SOONER, the slots' last rows have the third and fourth of the second turns.
  template <bool SOONER = false> DEVICE void round(u32 token, u32 head, i64 at, u32 (&w)[2][16], const Gathered &planes) const {
    const u32 pair = threadIdx.x % 4 * 16, m = factors[at / HEAD], kind = head & (kinds - 1);
    const short2 *own = angles + (token % positions * kinds + kind) * (HEAD / 2) + pair, *late = further + ((token / positions + (SOONER && (token + 1) % positions == 0 ? 2 : 0)) * kinds + kind) * (HEAD / 2) + pair;
    u32 high[2][16];
    alignas(16) int factor[4];
    alignas(16) short2 angle[4] = {{1, 0}, {1, 0}, {1, 0}, {1, 0}}, more[4];
    UNROLL for (int i = 0; i < 16; i++) {
      if (i % 4 == 0) *(int4 *)factor = __ldg((const int4 *)(scale + head * (HEAD / 2) + pair + i));
      if (i % 4 == 0 && angles) *(int4 *)angle = __ldg((const int4 *)(own + i));
      if (i % 4 == 0) *(int4 *)more = __ldg((const int4 *)(late + i));
      const short2 a = angle[i % 4], b = more[i % 4];
      const u64 cos = (i64)factor[i % 4] * (a.x * b.x - a.y * b.y), sin = (i64)factor[i % 4] * (a.y * b.x + a.x * b.y);
      const i64 sum[2] = {int(w[0][i] - BIAS), int(w[1][i] - BIAS)};
      UNROLL for (int k = 0; k < 2; k++) {  // modulo 2^64, which holds all the bits that are kept
        const u64 y = (cos * sum[k] + (k ? sin : -sin) * sum[1 - k]) * m + ((2ull * BIAS + 1) << (shift - 1));
        w[k][i] = y, high[k][i] = y >> 32;
      }
    }
    UNROLL for (int k = 0; k < 2; k++) {
      u32 values[16];
      UNROLL for (int i = 0; i < 16; i++) values[i] = ((u64)high[k][i] << 32 | w[k][i]) >> shift;
      if (out.count) storeBytes(out.p + at + k * (HEAD / 2), out.n, 2, values);
    }
    planes.lay(0, shift, w), planes.lay(32, shift - 32, high);
  }
};

DEVICE void loadSums(const i8 *p, i64 n, u32 (&w)[2][16]) { loadBytes(p, n, 3, w[0]), loadBytes(p + HEAD / 2, n, 3, w[1]); }

template <bool SOONER> __global__ void __launch_bounds__(THREADS) roundQueries(Rounding q, Table table) {
  const u32 row = (blockIdx.x * THREADS + threadIdx.x) / 4;
  const i64 at = (i64)row * HEAD + threadIdx.x % 4 * 16;
  u32 w[2][16];
  loadSums(q.sums.p + at, q.sums.n, w);
  const Gathered planes{table};
  q.round<SOONER>(row / q.heads, row % q.heads, at, w, planes), planes.send();
}

struct Values {
  Digits sums, out;
  int shift, bits, top;
};

// The sums may have only so many heads, which then repeat. They are written out in full, where there is a buffer for that.
// If a request begins on this card, its first token has sums of its own.
__global__ void __launch_bounds__(THREADS) roundKeys(Rounding k, Values v, u32 heads, bool begins, Digits fullK, Digits fullV, Digits firstK, Digits firstV, Table table) {
  const u32 row = (blockIdx.x * THREADS + threadIdx.x) / 4, token = row / k.heads, head = row % k.heads, pair = threadIdx.x % 4 * 16;
  const i64 at = (i64)row * HEAD + pair, from = (i64)(token * heads + head % heads) * HEAD + pair;
  const bool starts = begins && token == 0;
  u32 keys[2][16], values[2][16], codes[16];
  loadSums(starts ? firstK.p + at : k.sums.p + from, starts ? +firstK.n : +k.sums.n, keys);
  loadSums(starts ? firstV.p + at : v.sums.p + from, starts ? +firstV.n : +v.sums.n, values);
  const Gathered planes{table};
  UNROLL for (int h = 0; h < 2; h++) {
    const i64 own = at + h * (HEAD / 2);
    if (starts || heads < k.heads) storeBytes(fullK.p + own, fullK.n, fullK.count, keys[h]), storeBytes(fullV.p + own, fullV.n, fullV.count, values[h]);
    UNROLL for (int i = 0; i < 16; i++) {
      int half = 1 << (v.bits - 1), y = int(values[h][i] - BIAS) + (1 << (v.shift - 1)), code = (y >> v.shift) + half, excess = clamp(code, v.bits, v.top);
      values[h][i] = (excess << v.bits | code) << v.shift | (y & ((1 << v.shift) - 1)), codes[i] = code - half + BIAS;
    }
    storeBytes(v.out.p + own, v.out.n, v.out.count, codes);
  }
  planes.lay(k.shift, table.width - k.shift, values);
  k.round(token, head, at, keys, planes), planes.send();
}

struct Angles {
  std::vector<short2> table;
};

}  // namespace

Step project(Card &c, const Json &j) {
  const Json &args = j["args"], &config = c.config();
  const Digits features(c, j, "features"), firstK(c, j, "first_k"), firstV(c, j, "first_v");
  const Table queries(c, j, "queries"), keys(c, j, "keys");
  const menu::Deal deal(c);
  const int tokens = tokensOf(c), keyHeads = keyHeadsOf(c, j, firstK.n / HEAD), positions = config["positions"].num(), kinds = 1 + args.has("angles");
  const i64 depth = features.n / tokens;
  REQUIRE(config["slots"].num() == 2 && !args["v"].has("finer"));
  for (const char *role : {"cos", "layout", "places"}) REQUIRE(!j["bufs"].has(role));

  std::vector<Step> steps;
  auto product = [&](std::string name) {
    Digits sums(c, j, name + "_sum"), weights(c, j, "w" + name);
    if (!weights.count) return sums;
    int lines = name == "q" ? weights.n / depth : keyHeads * HEAD, used = depth - spareOf(c, j["bufs"]["w" + name], 1);
    if (sums.n != (i64)tokens * lines) sums.count = 3, sums.n = (i64)tokens * lines, sums.p = c.scratch<i8>(sums.count * sums.n);
    REQUIRE(sums.count == 3 && weights.count == 1 && depth % 16 == 0);
    steps.push_back([=, &c] { linear(c, {features.p, weights.p, tokens, lines, (int)roundUp(used, 16), depth}, StoreSums{sums.p, sums.n, lines}); });
    return sums;
  };

  auto &table = c.state<Angles>().table;
  for (size_t i = table.size(); i < config["cos"].size(); i++) table.push_back(make_short2(config["cos"][i].num(), config["sin"][i].num()));
  const int listed = args["rotary"].flag() ? args["angles"].num() : -1;
  const short2 *angles = listed < 0 ? nullptr : c.constant(table) + (i64)listed * positions * HEAD;
  const bool sooner = config["warm_from"].flag();  // The factor on late queries then steps at a chunk's last row.
  auto rounding = [&](std::string name) {
    const std::vector<i64> scale = args[name]["scale"].nums();
    const int shift = args[name]["shift"].num();
    std::vector<short2> further;
    for (int seat = 0; seat < 2 << sooner; seat++)
      for (int i = 0; i < kinds * HEAD / 2; i++) {
        const size_t chunk = deal.chunk(seat % 2), at = (CHUNKS * listed + chunk) * HEAD + i;
        if (kinds == 1) further.push_back(make_short2(name == "k" ? 1 : angles ? WARM : config["warmth"][chunk + seat / 2].num(), 0));
        else further.push_back(angles ? make_short2(config["chunk_cos"][at].num(), config["chunk_sin"][at].num()) : make_short2(WARM, 0));
      }
    REQUIRE(shift <= 48 && std::ranges::max(scale) < 1 << 30);
    const bool idle = !args.has(name + "_norm") || (args.has("angles") && !args[name + "_norm"].has("weights"));
    const u32 heads = 2 * scale.size() / HEAD;
    auto [factors, find] = normFactors(c, j, name, {c, j, name + "_sum"}, heads, idle);
    return std::pair{Rounding{product(name), Digits(c, j, name), angles, c.constant(further), c.constant(std::vector<int>(scale.begin(), scale.end())), factors,
                              heads, (u32)positions, (u32)kinds, shift},
                     find};
  };
  const auto [q, findQ] = rounding("q");
  const auto [k, findK] = rounding("k");
  const Values v{product("v"), Digits(c, j, "v"), (int)args["v"]["shift"].num(), (int)args["v"]["bits"].num(), (int)args["v"]["top"].num()};
  REQUIRE(32 % (queries.slots * queries.skip) == 0 && 32 % (keys.slots * keys.skip) == 0 && keys.width <= k.shift + 32 && (i64)table.size() >= (listed + 1) * positions * kinds * HEAD / 2);
  const int queryBytes = 4 * THREADS / queries.slots * queries.rows, keyBytes = 4 * THREADS / keys.slots * keys.rows;
  const Digits fullK(c, j, "k_sum"), fullV(c, j, "v_sum");
  auto layKeys = [=, &c] { roundKeys<<<tokens / 32 * k.heads, THREADS, keyBytes, c.stream>>>(k, v, v.sums.n / tokens / HEAD, !deal.late(0), fullK, fullV, firstK, firstV, keys); };

  return [=, &c] {
    for (const Step &step : steps) step();
    if (k.factors.list) layKeys();  // for the full sums alone
    findQ(), findK();
    (sooner ? roundQueries<true> : roundQueries<false>)<<<tokens / 32 * q.heads, THREADS, queryBytes, c.stream>>>(q, queries);
    layKeys();
  };
}

}  // namespace ints::dealt
