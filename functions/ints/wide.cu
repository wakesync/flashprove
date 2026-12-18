// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The wide frame's own calls: the constant features, the further norms and the ranks of the experts.
#include "wide.cuh"

namespace ints {
namespace {

// Lays the fields of a run one after another.
struct Fields {
  Table table;
  int planes[8] = {};

  Fields(Card &c, const Json &j, const char *role) : table(c, j, role) {
    std::ranges::copy(j["args"]["tables"][role]["fields"].nums(), planes);
  }

  template <class... T> DEVICE void operator()(i64 run, T... values) const {
    u32 *out = table.p + table.offset(run);
    int first = 0, i = 0;
    ((lay(out, {first, planes[i]}, values), first += planes[i++]), ...);
    if (run / table.skip % table.slots == 0) layPadding(out, table);
  }
};

__global__ void writeOnes(i8 *features, int width, const i8 *ones) {
  features[((i64)blockIdx.x * blockDim.y + threadIdx.y + 1) * width - 32 + threadIdx.x] = ones[threadIdx.y];
}

// ---- The further norms

constexpr int MOST_HEADS = 128;

struct Squares {
  Digits sums, roots;
  const u32 *weights;
  u32 *factors;
  int heads, length, together;
  u128 eps;
  u64 target;
};

// A block takes a token, and a warp a head at a time.
__global__ void findFactors(Squares s) {
  __shared__ u128 totals[MOST_HEADS];
  int lane = threadIdx.x % 32;
  for (int head = threadIdx.x / 32; head < s.heads; head += blockDim.x / 32) {
    u128 total = 0;
    for (int at = head * s.length + 4 * lane; at < (head + 1) * s.length; at += 128) {
      i64 y[4];
      s.sums.load((i64)blockIdx.x * s.heads * s.length + at, y);
      UNROLL for (int i = 0; i < 4; i++) total += (i128)(y[i] * s.weights[at + i]) * y[i];
    }
    totals[head] = warpTotal(total);
  }
  __syncthreads();
  for (int head = threadIdx.x; head < s.heads; head += blockDim.x) {
    u128 total = s.eps;
    for (int first = head / s.together * s.together, i = first; i < min(first + s.together, s.heads); i++) total += totals[i];
    auto [root, rest] = rootOf(total);
    i64 at = (i64)blockIdx.x * s.heads + head;
    s.roots.set(2 * at, root), s.roots.set(2 * at + 1, rest), s.factors[at] = s.target / (root + 1);
  }
}

// A warp takes one norm of a span. These are the norms from "first" on, of "all".
__global__ void layNorms(Fields fields, Digits roots, const i64 *targets, int first, int all) {
  i64 span = blockIdx.x, at = (32 * span + threadIdx.x) * gridDim.y + blockIdx.y;
  u64 root = roots[2 * at], left = roots[2 * at + 1], target = targets[first + blockIdx.y], m = target / (root + 1), rest = target - m * (root + 1);
  fields(span * all + first + blockIdx.y, root, left, 2 * root - left, m, rest, root - rest);
}

// The same in two tables, for norms with one target.
__global__ void layNormWords(Fields roots, Fields factors, Digits found, u64 target) {
  i64 run = (i64)blockIdx.x * gridDim.y + blockIdx.y, at = (32ll * blockIdx.x + threadIdx.x) * gridDim.y + blockIdx.y;
  u64 root = found[2 * at], left = found[2 * at + 1], m = target / (root + 1), rest = target - m * (root + 1);
  roots(run, root, left, 2 * root - left), factors(run, m, rest, root - rest);
}

// ---- Ranks

constexpr int SHARE_SHIFT = 32, NEAR = 50, MOST_RANKS = 16, WARPS = 8;

// A curve as a list, for each cell below, in and above its window: the gates, and the product of the forms.
struct Cells {
  int low, over, digits, width, cell;
  i64 offset;
  const uint4 *list;

  Cells(Card &c, const Json &j) {
    const Curve curve(j);
    low = curve.low, over = curve.over, digits = curve.digits, width = curve.width, cell = curve.free, offset = curve.offset;
    for (auto *forms : {&curve.gates, &curve.forms}) {
      for (auto &form : *forms) {
        for (int i = 0; i < cell; i++) cell = form[i + 1] ? i : cell;
        for (int i = low + 2; i < digits; i++) REQUIRE(!form[i + 1]);
      }
    }
    REQUIRE(low - cell <= 20);
    auto &entries = c.state<std::map<std::string_view, std::vector<uint4>>>()[j.text];
    for (i64 cells = 1 << (low - cell), i = entries.size(); i < 3 * cells; i++) {
      u128 planes = curve.planes(((i - cells) << cell) - offset);
      u32 product = 1;
      for (auto &form : curve.forms) product *= Curve::apply(form, planes);
      entries.push_back({u32(planes >> digits), u32(planes >> digits >> 32), product});
    }
    list = c.constant(entries);
  }

  DEVICE int operator()(u32 *planes, i64 x) const {
    const i64 window = (x += offset) >> low;
    const int side = 1 + (window > 0) - (window < 0), cells = 1 << (low - cell);
    const uint4 entry = __ldg(list + side * cells + ((x >> cell) & (cells - 1)));
    lay(planes, {0, low}, x), lay(planes, {low, digits - low}, Curve::digitsOf(window, 0, over));
    lay(planes, {digits, width - digits}, (u64)entry.y << 32 | entry.x);
    return entry.z;
  }
};

// Its key is grade x 2^gapBits - gap.
struct Expert {
  i64 gap;
  int grade, number, sigmoid, power;
};

// A one-hot for each token and each of so many places, with the list of where it is.
struct Hot {
  Table table;
  u32 *list;
  size_t bytes;

  Hot(Card &c, const Json &j, const std::string &role)
      : table(c, j, role), list(table.width ? c.at<u32>(j["bufs"][role + "_list"]) : nullptr), bytes(table.width ? c.buffer(j["bufs"][role]).bytes : 0) {}

  DEVICE void set(i64 token, int place, int places, u32 number) const {
    atomicOr(table.p + (token / 32 * places + place) * table.rows + number, 1u << token % 32);
    list[token * places + place] = number;
  }
};

struct Ranks {
  Digits logits, powers, shares;
  Cells sigmoid, exp;
  Table lines;
  Hot picks, shelves, spots;
  Fields ranks, near, shared;  // The last may take the shares from the first.
  u32 *addresses;
  int2 *curves;  // by span, expert and token, like the logits
  i64 *orders;   // the same, for logits that break ties by the expert's number
  const i64 *bonus;
  const int *served, *places;  // each block's rank or -1, and its address for each expert
  int experts, count, chosen, blocks, gapBits, levelBits, bySigmoid;
  i64 lift, mix[3], total[3], byNear;
  int room, each, apart;  // as in norm.cu's Route

  DEVICE int number(int e) const { return e + e / each * apart; }
};

// A block takes a span, and a thread one of its tokens. The warps share the experts, and then the ranks.
__global__ void __launch_bounds__(32 * WARPS) rankExperts(Ranks r) {
  __shared__ Expert top[MOST_RANKS + 1][32];
  const int lane = threadIdx.x % 32, warp = threadIdx.x / 32, width = r.sigmoid.width + r.exp.width;
  const i64 span = blockIdx.x, token = 32 * span + lane, first = 32 * span * r.experts + lane;
  for (int e = warp; e < r.experts; e += WARPS) r.orders[first + 32 * e] = r.room * r.logits[first + 32 * e] - r.number(e);
  __syncthreads();
  auto order = [&](int e) { return r.orders[first + 32 * e]; };
  i64 best = order(0);
#pragma unroll 16
  for (int e = 0; e < r.experts; e++) best = max(best, order(e));
  const i64 highest = best + (-best % r.room + r.room) % r.room - r.room * r.lift;

  for (int e = warp; e < r.experts; e += WARPS) {
    u32 *out = r.lines.p + (span * r.experts + e) * r.lines.rows;
    const i64 gap = best - order(e);
    const int sigmoid = r.sigmoid(out, highest - gap), power = r.exp(out + r.sigmoid.width, gap);
    r.curves[first + 32 * e] = {sigmoid, power}, r.powers.set(first + 32 * e, power);
  }
  __syncthreads();
  if (warp == 0) {
    for (int e = 0; e < r.experts; e++) {
      auto [sigmoid, power] = r.curves[first + 32 * e];
      Expert x{best - order(e), int(r.bySigmoid * sigmoid + r.bonus[e]), e, sigmoid, power};
      auto beats = [&](const Expert &y) { return x.grade != y.grade ? x.grade > y.grade : x.gap < y.gap; };
      int i = min(e, r.count);
      for (; i > 0 && beats(top[i - 1][lane]); i--) top[i][lane] = top[i - 1][lane];
      top[i][lane] = x;
    }
    top[r.count][lane] = {1, -1};
  }
  __syncthreads();

  auto layKey = [&](u32 *out, int planes, int grade, i64 low) { lay(out, {0, r.gapBits}, low), lay(out, {r.gapBits, planes - r.gapBits}, grade + (low >> r.gapBits)); };
  const Expert last = top[r.count - 1][lane];
  for (int e = warp; e < r.experts; e += WARPS) {
    int grade = r.bySigmoid * r.curves[first + 32 * e].x + r.bonus[e];
    layKey(r.lines.p + (span * r.experts + e) * r.lines.rows + width, r.lines.rows - width, grade - last.grade + (1 << 14), last.gap - (best - order(e)));
  }

  auto score = [&](int i) { return (r.mix[0] + r.mix[1] * top[i][lane].sigmoid + r.mix[2] * top[i][lane].power) * (i < r.chosen); };
  auto level = [&](int i) { return (highest - top[i][lane].gap) >> (r.sigmoid.low - 16); };
  i64 common = r.total[0];
#pragma unroll 16
  for (int e = 0; e < r.experts; e++) common += r.total[1] * r.curves[first + 32 * e].y;
  for (int i = 0; i < r.count; i++) common += r.total[2] * score(i);
  for (int rank = warp; rank < r.count; rank += WARPS) {
    u64 total = common;
    for (int i = 0; rank < 2 && i < r.count; i++) {
      i64 both = (256ll << r.levelBits) + NEAR * (level(i) - level(rank)), upper = both + level(rank), lower = both - level(i);
      i64 on = (upper | lower) >> (r.levelBits + 8);
      r.near((2 * span + rank) * r.count + i, upper, lower, on);
      total += (on & (i >= rank)) * top[i][lane].power * r.byNear;
    }
    const Expert x = top[rank][lane], next = top[rank + 1][lane];
    const u64 share = (score(rank) << SHARE_SHIFT) / total, rest = (score(rank) << SHARE_SHIFT) - share * total;
    const i64 run = span * r.count + rank;
    if (r.shared.table.width) r.ranks(run, 0, x.sigmoid, level(rank) + (1ll << (r.levelBits - 1)), x.power, score(rank)), r.shared(run, share, rest, total - 1 - rest);
    else r.ranks(run, 0, x.sigmoid, level(rank) + (1ll << (r.levelBits - 1)), x.power, score(rank), share, rest, total - 1 - rest);
    __syncwarp();
    layKey(r.ranks.table.p + r.ranks.table.offset(run), r.ranks.planes[0], x.grade - next.grade, next.gap - x.gap - 1);
    r.picks.set(token, rank, r.count, r.number(x.number));
    if (r.shared.table.width && rank < r.blocks) r.addresses[token * r.blocks + rank] = x.number, r.shares.set(token * r.blocks + rank, share);
    for (int b = 0; b < r.blocks && !r.shared.table.width; b++) {
      if (max(r.served[b], 0) != rank) continue;
      const u32 address = r.addresses[token * r.blocks + b] = r.places[b * r.experts + x.number], spots = r.spots.table.slots;
      r.shelves.set(token, b, r.blocks, address / spots), r.spots.set(token, b, r.blocks, address % spots);
      r.shares.set(token * r.blocks + b, r.served[b] < 0 ? 0 : share);
    }
  }
}

}  // namespace

std::pair<Factors, Step> normFactors(Card &c, const Json &j, const std::string &name, const Digits &sums, int heads, bool idle) {
  const Json &norm = j["args"][name + "_norm"];
  Digits roots(c, j, name + "_roots");
  u128 eps = wide(norm["eps"].fe());
  if (!norm.has("target")) return {{(u32)j["args"]["weight"].num(1)}, [] {}};
  if (idle && !eps) return {{(u32)norm["target"].num()}, [=, &c] { clear(c, roots); }};

  int tokens = tokensOf(c);
  std::vector<i64> listed = norm["weights"].nums();
  std::vector<u32> weights(listed.begin(), listed.end());
  weights.resize(sums.n / tokens, name == "o" || name == "down");
  Squares s{sums, roots, c.constant(weights), c.scratch<u32>(tokens * heads), heads, (int)weights.size() / heads, (int)j["args"]["together"].num(1),
            eps, (u64)norm["target"].num()};
  REQUIRE(heads <= MOST_HEADS);
  return {{1, s.factors}, [=, &c] { findFactors<<<tokens, 32 * std::min(heads, WARPS), 0, c.stream>>>(s); }};
}

CALL(ints_ones) {
  std::vector<i64> list = j["args"]["ones"].nums();
  const i8 *ones = c.constant(std::vector<i8>(list.begin(), list.end()));
  Digits out(c, j, "out");
  int tokens = tokensOf(c), count = list.size();
  return [=, &c] { writeOnes<<<tokens, dim3(32, count), 0, c.stream>>>(out.p, out.n / tokens / count, ones); };
}

CALL(ints_norms) {
  Fields fields(c, j, "table");
  const i64 *targets = c.constant(j["args"]["targets"].nums());
  std::vector<Digits> parts{{c, j, "q_roots"}, {c, j, "k_roots"}, {c, j, "o_roots"}, {c, j, "down_roots"}};
  int tokens = tokensOf(c), all = j["args"]["targets"].size();
  return [=, &c] {
    int first = 0;
    for (const Digits &roots : parts) {
      layNorms<<<dim3(tokens / 32, roots.n / 2 / tokens), 32, 0, c.stream>>>(fields, roots, targets, first, all);
      first += roots.n / 2 / tokens;
    }
  };
}

CALL(ints_norm_words) {
  const Fields roots(c, j, "roots"), factors(c, j, "factors");
  const Digits found(c, j, "found");
  const int tokens = tokensOf(c);
  return [=, &c, target = j["args"]["target"].num()] { layNormWords<<<dim3(tokens / 32, found.n / 2 / tokens), 32, 0, c.stream>>>(roots, factors, found, target); };
}

CALL(ints_ranks) {
  const Json &args = j["args"], &config = c.config(), &bufs = j["bufs"];
  Ranks r{{c, j, "logits"}, {c, j, "powers"}, {c, j, "shares"}, {c, args["sigmoid"]}, {c, args["exp"]}, {c, j, "lines"}, {c, j, "picks"},
          {c, j, "shelves"}, {c, j, "spots"}, {c, j, "ranks"}, {c, j, "near"}, {c, j, "shares_words"}, c.at<u32>(bufs["addresses"])};
  int tokens = tokensOf(c), block = config["block"].num();
  r.experts = config["experts"].num(), r.count = config["ranks"].num(), r.blocks = r.shares.n / tokens;
  r.room = args["room"].num(r.experts), r.each = std::max(r.experts / c.cards, 1), r.apart = (r.room - r.experts) / c.cards;
  r.curves = c.scratch<int2>(r.logits.n), r.orders = c.scratch<i64>(r.logits.n);
  r.gapBits = fieldOf(j, "ranks", "step").planes - 15, r.levelBits = fieldOf(j, "ranks", "level").planes;
  r.bonus = c.constant(args["bonus"].nums()), r.chosen = args["chosen"].num();
  r.bySigmoid = args["by_sigmoid"].num(), r.byNear = args["near"].num(), r.lift = args["lift"].num();
  std::ranges::copy(args["mix"].nums(), r.mix), std::ranges::copy(args["total"].nums(), r.total);

  std::vector<int> served(r.blocks, -1), places(r.blocks * r.experts, r.shelves.table.slots * r.spots.table.slots - 1);
  for (const Json &run : args["runs"]) {
    for (int i = 0, b = run["first"].num() / block; i * block < run["count"].num(); i++, b++) {
      served.at(b) = run["rank"].num();
      for (int e = 0; e < r.experts; e++) places[b * r.experts + e] = run["addresses"][e].num() + i;
    }
  }
  r.served = c.constant(served), r.places = c.constant(places);
  REQUIRE(2 <= r.count && r.count <= std::min(MOST_RANKS, r.experts));
  REQUIRE(r.shared.table.width || std::ranges::max(served) < r.count && std::ranges::min(places) >= 0 && std::ranges::max(places) < r.shelves.table.slots * r.spots.table.slots);
  return [=, &c] {
    for (const Hot &hot : {r.picks, r.shelves, r.spots})
      if (hot.bytes) CUDA(cudaMemsetAsync(hot.table.p, 0, hot.bytes, c.stream));
    rankExperts<<<tokens / 32, 32 * WARPS, 0, c.stream>>>(r);
  };
}

}  // namespace ints
