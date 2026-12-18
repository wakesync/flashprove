// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A norm, with the router if there is one.
#include "gemm.h"
#include "sixteen.cuh"

namespace ints {
namespace {

constexpr int CARRY_BITS = 24, CARRY_SHIFT = 32, COEFS = 32 + 64;
constexpr int FEWER_THREADS = 320, MOST_THREADS = 352;

// A token's words of a table, and where each of them waits in shared memory.
struct Staged {
  uint4 *p;
  const ushort4 *from;
  int quads;
};

struct Norm {
  Digits sum, x, features, routedFeatures;
  Staged table, code;
  int width, bits, top, shift, shareBits, inputs, outputs, extra, unsignedExcess;
  u128 eps;
  u64 floor, target;
  const u32 *coefs;  // For each part, what an input's low five bits add to the features, a byte each; then its high six.
  Root *roots;
  Digits multipliers, shares;
  bool narrow;

  int room() const { return width <= 16 * FEWER_THREADS ? FEWER_THREADS : MOST_THREADS; }
};

DEVICE u128 squaresOf(const i64 (&V)[16]) {
  i64 lows = 0, mixed = 0, highs = 0;
  UNROLL for (int i = 0; i < 16; i++) {
    int low = V[i] & 0xfffffff, high = V[i] >> 28;
    lows += (i64)low * low, mixed += (i64)low * high, highs += (i64)high * high;
  }
  return lows + ((u128)mixed << 29) + ((u128)highs << 56);
}

// A block takes a token. Four threads take a run of channels in each half of it.
struct Channels {
  bool live;
  int part, first;

  DEVICE Channels(int width) : live(16 * threadIdx.x < width), part(threadIdx.x / 2 % 2), first(part * (width / 2) + live * (threadIdx.x / 4 * 32 + threadIdx.x % 2 * 16)) {}
};

// The inputs are the bits of w from the shift on.
DEVICE void encode(const Norm &a, const u32 *coefs, const Digits &out, const u32 (&w)[16], int shift) {
  const Channels own(a.width);
  coefs += COEFS * own.part * (a.inputs - 1);
  u32 f[16];
  UNROLL for (int i = 0; i < 16; i++) f[i] = coefs[(w[i] >> shift) % 32] + coefs[32 + (w[i] >> (shift + 5)) % 64];
  if (a.inputs == 2) {
    UNROLL for (int i = 0; i < 16; i++) f[i] += __shfl_xor_sync(~0u, f[i], 2);
  }
  int length = a.width >> (a.inputs - 1);
  if (own.live && own.part + a.inputs <= 2) storeBytes(out.p + (i64)blockIdx.x * a.outputs * length + own.first, length, a.outputs, f);
}

// The same for a narrow expert's inputs, as two digits of seven bits.
DEVICE void split(const Norm &a, const Digits &out, const u32 (&w)[16], int shift) {
  u32 f[16];
  UNROLL for (int i = 0; i < 16; i++) f[i] = (w[i] >> shift) % 128 + (w[i] >> (shift + 7)) % 128 * 256 + 0x4080;
  if (const Channels own(a.width); own.live) storeBytes(out.p + 2ll * blockIdx.x * a.width + own.first, a.width, 2, f);
}

// Inside a layer the norm runs in parts, since its table waits for its tick.
enum Parts { FEATURES = 1, PLANES = 2, ROUTED = 4 };

template <int PARTS, int THREADS> __global__ __launch_bounds__(THREADS, 3) void normKernel(Norm a) {
  extern __shared__ u32 staged[];  // A zero, then [word of a thread][thread].
  __shared__ u128 squares[THREADS / 32];
  __shared__ u64 multiplier;
  __shared__ u32 coefs[2 * COEFS];
  for (int i = threadIdx.x; i < 2 * COEFS; i += blockDim.x) coefs[i] = a.coefs[i];
  const Channels own(a.width);
  i64 token = blockIdx.x, at = token * a.width + own.first, V[16];

  u32 low[16], high[16], codes[16];
  loadBytes(a.sum.p + at, a.sum.n, a.sum.count, low), loadBytes(a.sum.p + at + 4 * a.sum.n, a.sum.n, a.sum.count - 4, high);
  UNROLL for (int i = 0; i < 16; i++) V[i] = ((u64)high[i] << 32 | low[i]) - ((u64)BIAS << 32 | BIAS);
  if (PARTS & FEATURES) {
    u128 total = warpTotal(squaresOf(V) & -(u128)own.live);
    if (threadIdx.x % 32 == 0) squares[threadIdx.x / 32] = total;
    __syncthreads();
  }
  if (threadIdx.x == 0) {
    u128 total = a.eps;
    for (int warp = 0; PARTS & FEATURES && warp < blockDim.x / 32; warp++) total += squares[warp];
    multiplier = PARTS & FEATURES ? a.target / max((a.roots[token] = rootOf(total)).root + 1, a.floor) : a.multipliers[token];
  }
  __syncthreads();

  // An entry is staged as its remainder, code and excess, and then any routed input.
  u64 m = multiplier, remainder = (1ull << a.shift) - 1;
  UNROLL for (int i = 0; i < 16; i++) {
    i64 product = m * V[i];
    int code = (int)(product >> a.shift) + (1 << (a.bits - 1)) + (1 << (a.extra - 1)), excess = clamp(code, a.bits, a.top);
    excess -= a.unsignedExcess & ~code >> (a.bits - 1);
    u64 entry = (product & remainder) | (u64)(u32)(excess << a.bits | code) << a.shift;
    low[i] = entry, high[i] = entry >> 32, codes[i] = code;
  }
  auto stage = [&](u32(&w)[16], int k) {
    turnRun(w);
    UNROLL for (int i = 0; i < 16; i++) staged[1 + (16 * k + i) * (THREADS + 1) + threadIdx.x] = w[i];
  };
  if (PARTS & PLANES) stage(low, 0), stage(high, 1);
  int middle = (1 << a.bits) + (1 << a.extra) - 1;
  if (a.x.p && own.live) {
    UNROLL for (int i = 0; i < 16; i++) low[i] = 2 * codes[i] + (BIAS - middle);
    storeBytes(a.x.p + at, a.x.n, 2, low);
  }

  if (PARTS & FEATURES) encode(a, coefs, a.features, codes, a.extra);
  if (PARTS & ROUTED) {
    int share = a.shares[token], cut = a.shareBits + (a.narrow ? a.bits - 12 : a.extra + 1);
    UNROLL for (int i = 0; i < 16; i++) codes[i] = 2 * share * codes[i] + ((1 << (a.bits + a.shareBits + a.narrow)) + (1 << (cut - 1)) - share * middle);
    stage(codes, 2);
  }
  if (!(PARTS & PLANES)) return;

  if (threadIdx.x == 0) staged[0] = 0;
  __syncthreads();
  auto flush = [&](const Staged &table) {
#pragma unroll 4
    for (int i = threadIdx.x; i < table.quads; i += blockDim.x) {
      ushort4 from = __ldg(table.from + i);
      __stcs(table.p + token * table.quads + i, uint4{staged[from.x], staged[from.y], staged[from.z], staged[from.w]});
    }
  };
  flush(a.table), flush(a.code);
}

// The routed features, from x.
__global__ void __launch_bounds__(MOST_THREADS) encodeRouted(Norm a) {
  u32 w[16];
  loadBytes(a.x.p + (i64)blockIdx.x * a.width + Channels(a.width).first, a.x.n, 2, w);
  const int share = a.shares[blockIdx.x], cut = a.shareBits + (a.narrow ? a.bits - 12 : a.extra + 1);
  UNROLL for (u32 &x : w) x = share * (x - BIAS) + (1 << (a.bits + a.shareBits + a.narrow)) + (1 << (cut - 1));
  if (a.narrow) split(a, a.routedFeatures, w, cut);
  else encode(a, a.coefs, a.routedFeatures, w, cut);
}

// The features again, from a table. Here a.bits counts an input's planes.
__global__ void __launch_bounds__(MOST_THREADS) encodePlanes(Norm a, const u32 *table, const u32 *starts) {
  const u32 *planes = table + (i64)blockIdx.x * starts[a.width / 32] + starts[Channels(a.width).first / 32];
  u32 w[16];
  UNROLL for (int i = 0; i < 16; i++) w[i] = i < 14 && i < a.bits ? __ldg(planes + i) : 0;
  UNROLL for (int i = 0; i < 8; i++) w[i] = __byte_perm(w[i], w[i + 8], threadIdx.x % 2 ? 0x7362 : 0x5140);
  toPlanes(w);  // It undoes itself.
  UNROLL for (int i = 0; i < 8; i++) w[i + 8] = w[i] >> 16;
  if (a.bits == 14) split(a, a.features, w, 0);
  else encode(a, a.coefs, a.features, w, 0);
}

Staged stagedTable(Card &c, const Json &j, const char *role, const Norm &a) {
  Table t(c, j, role);
  if (!t.p) return {};
  int runs = a.width / 32, end = a.shift + a.bits;
  std::vector<uint16_t> from(runs / t.slots * t.rows);
  for (auto [name, first] : {std::pair{"low", 0}, {"code", a.shift}, {"top", end - a.top}, {"excess", end}, {"routed", 64}}) {
    Field field = fieldOf(j, role, name);
    for (int i = 0; i < runs * field.planes; i++) {
      int run = i % runs, plane = first + i / runs, thread = run % (runs / 2) * 4 + run / (runs / 2) * 2 + plane / 16 % 2;
      from[t.offset(run) + field.first + i / runs] = 1 + (plane / 32 * 16 + plane % 16) * (a.room() + 1) + thread;
    }
  }
  return {(uint4 *)t.p, (const ushort4 *)c.constant(from), (int)from.size() / 4};
}

template <int PARTS> Step norm(Card &c, const Norm &a) {
  int tokens = tokensOf(c), bytes = PARTS & PLANES ? 4 * (PARTS & ROUTED ? 48 : 32) * (a.room() + 1) : 0;
  auto kernel = a.room() == FEWER_THREADS ? normKernel<PARTS, FEWER_THREADS> : normKernel<PARTS, MOST_THREADS>;
  CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes));
  return [=, &c] { kernel<<<tokens, roundUp(a.width / 16, 32), bytes, c.stream>>>(a); };
}

struct Words {
  Table length, scale;
  Field root, rootRest, rootRoom, shortOf, past, m, rest, room, fraction, carry, over;
  Digits carries, multipliers;
  u64 gain, most;
};

// A warp takes 32 tokens.
__global__ void wordsKernel(Words w, const Root *roots, u64 floor, u64 target) {
  i64 span = blockIdx.x, token = 32 * span + threadIdx.x;
  auto [root, rest] = roots[token];
  u32 *out = w.length.p + span * w.length.rows;
  u64 length = max(root + 1, floor), m = target / length;
  lay(out, w.root, root), lay(out, w.rootRest, rest), lay(out, w.rootRoom, 2 * root - rest), layPadding(out, w.length);
  lay(out, w.shortOf, length - root - 1), lay(out, w.past, length - floor);

  out = w.scale.p + span * w.scale.rows, rest = target - m * length;
  lay(out, w.m, m), lay(out, w.rest, rest), lay(out, w.room, length - 1 - rest), layPadding(out, w.scale);
  u128 exact = (u128)w.gain * length + (1ull << (CARRY_SHIFT - 1));
  u64 whole = exact >> CARRY_SHIFT, carry = min(whole, w.most);
  lay(out, w.fraction, exact), lay(out, w.carry, carry), lay(out, w.over, whole - carry);
  w.carries.set(token, carry), w.multipliers.set(token, m);
}

struct Route {
  const i32 *sums;  // [digit of x][token][digit of the weights][expert]
  i64 tokens, offset;
  int experts, low, over, digits;
  const i64 *forms;  // the gates', then the sigmoid's
  Table choice, share;
  u32 *chosen;
  Digits shares, logits;
  const i64 *bias;
  int room, each, apart;  // In a room for more experts, those of each card are numbered so much further apart.

  DEVICE int number(int e) const { return e + e / each * apart; }
};

constexpr int ROUTE_WARPS = 8;

// A block takes 32 tokens, and its warps share the experts.
__global__ void __launch_bounds__(32 * ROUTE_WARPS) routeKernel(Route r) {
  __shared__ i64 leaders[ROUTE_WARPS][32];
  i64 span = blockIdx.x, token = 32 * span + threadIdx.x, leader = INT64_MIN;
  auto eachLogit = [&](auto visit) {
    const int4 *low = (const int4 *)r.sums + token * r.experts / 2, *high = low + r.tokens * r.experts / 2;
    for (int n = r.experts / 4, e = n * threadIdx.y / ROUTE_WARPS; e < n * (threadIdx.y + 1) / ROUTE_WARPS; e++) {
      int4 a = low[e], b = low[n + e], c = high[e], d = high[n + e];
      auto one = [&](int i, i64 a, i64 b, i64 c, i64 d) { visit(4 * e + i, r.bias[4 * e + i] + a + 256 * (b + c + 256 * d)); };
      one(0, a.x, b.x, c.x, d.x), one(1, a.y, b.y, c.y, d.y), one(2, a.z, b.z, c.z, d.z), one(3, a.w, b.w, c.w, d.w);
    }
  };
  eachLogit([&](int e, i64 logit) {
    r.logits.set(32 * (span * r.experts + e) + threadIdx.x, logit);
    leader = max(leader, r.experts * logit - e);
  });
  leaders[threadIdx.y][threadIdx.x] = leader;
  __syncthreads();
  for (auto &other : leaders) leader = max(leader, other[threadIdx.x]);
  const int chosen = (-leader % r.experts + r.experts) % r.experts;
  const i64 best = (leader + chosen) / r.experts;
  const int runs = r.chosen ? r.experts : 1;  // The wide frame lays only the expert's number.
  u32 *places = r.choice.p + r.choice.offset(span * runs);
  if (r.chosen) {
    eachLogit([&](int e, i64 logit) {
      u64 gap = r.room * (best - logit) + r.number(e) - r.number(chosen);
      lay(places + r.choice.offset(e), {0, r.choice.width}, gap | (u64)(e == chosen) << (r.choice.width - 1));
    });
  }
  if (threadIdx.y) return;
  if (r.chosen) r.chosen[token] = chosen;
  else lay(places, {0, r.choice.width}, r.number(chosen));
  for (int i = 0; i < runs / r.choice.slots; i++) layPadding(places + i * r.choice.rows, r.choice);

  u64 digits = Curve::digitsOf(best + r.offset, r.low, r.over), gates = 0;
  const i64 *coef = r.forms;
  i64 value;
  for (int g = 0; g <= r.share.width - r.digits; g++) {
    value = *coef++;
    for (int i = 0; i < r.digits; i++) value += *coef++ * (i64)(digits >> i & 1);
    for (int i = 0; i < g; i++) value += *coef++ * (i64)(gates >> i & 1);
    gates |= (u64)(value >> 1) << g;
  }
  u32 *place = r.share.p + span * r.share.rows;
  lay(place, {0, r.digits}, digits), lay(place, {r.digits, r.share.width - r.digits}, gates), layPadding(place, r.share);
  r.shares.set(token, value);
}

std::vector<u32> featureTables(const Json &code) {
  std::vector<u32> tables(2 * COEFS);
  for (int i = 0; i < 2 * COEFS; i++) {
    int input = i / COEFS % code["coefs"].size(), high = i % COEFS >= 32, bits = high ? (i % COEFS - 32) << 5 : i % COEFS;
    for (size_t j = 0; j < code["constant"].size(); j++) {
      const Json &coefs = code["coefs"][input][j];
      i64 feature = input || high ? 0 : code["constant"][j].num() + 128;
      for (size_t b = 0; b < coefs.size(); b++) feature += (bits >> b & 1) * coefs[b].num();
      tables[i] += feature << 8 * j;
    }
  }
  return tables;
}

Norm describe(Card &c, const Json &j) {
  const Json &args = j["args"];
  i64 tokens = tokensOf(c);
  Norm a{{c, j, "sum"}, {c, j, "x"}, {c, j, "features"}, {c, j, "routed_features"}};
  a.width = a.sum.n / tokens, a.bits = args["bits"].num(), a.top = args["top"].num(), a.shift = args["shift"].num();
  a.narrow = args["narrow"].flag(), a.extra = args["extra"].num(3), a.unsignedExcess = args["unsigned"].num();
  a.shareBits = args["share_bits"].num(), a.table = stagedTable(c, j, "table", a), a.code = stagedTable(c, j, "code", a);
  a.inputs = args["code"]["coefs"].size(), a.outputs = args["code"]["constant"].size();
  a.eps = wide(args["eps"].fe()), a.floor = args["floor"].num(), a.target = args["target"].num();
  a.coefs = c.constant(featureTables(args["code"])), a.multipliers = {c, j, "multipliers"}, a.shares = {c, j, "shares"};
  REQUIRE(a.width % 64 == 0 && a.width <= 16 * MOST_THREADS && a.sum.count < 8 && a.shift + a.bits + fieldOf(j, "table", "excess").planes <= 64);
  REQUIRE(a.bits <= 14 && a.outputs <= 3 && a.shareBits + a.bits < 30);
  return a;
}

// The last 32 channels are "ones", unless that is 0.
__global__ void headInput(Digits x, Digits out, int width, int ones) {
  for (int channel = 4 * threadIdx.x; channel < width; channel += 4 * blockDim.x) {
    i64 at = (i64)blockIdx.x * width + channel, v[4];
    x.load(at, v);
    UNROLL for (i64 &n : v) n = ones && channel >= width - 32 ? ones : (n + 3) >> 3;
    out.store(at, v);
  }
}

}  // namespace

CALL(ints_head_input) {
  Digits x(c, j, "x"), out(c, j, "out");
  int tokens = tokensOf(c), ones = j["args"]["ones"].num();
  return [=, &c] { headInput<<<tokens, 256, 0, c.stream>>>(x, out, x.n / tokens, ones); };
}

CALL(ints_norm) {
  const Json &args = j["args"];
  i64 tokens = tokensOf(c);
  Norm a = describe(c, j);
  a.roots = c.scratch<Root>(tokens);
  auto length = [&](const char *name) { return fieldOf(j, "length", name); };
  auto scale = [&](const char *name) { return fieldOf(j, "scale", name); };
  Words w{{c, j, "length"}, {c, j, "scale"}, length("root"), length("rest"), length("room"), length("short"), length("past"),
          scale("m"), scale("rest"), scale("room"), scale("fraction"), scale("carry"), scale("over"), {c, j, "carry"}, a.multipliers, (u64)args["gain"].num(), (1ull << args["carry"].num(CARRY_BITS)) - 1};
  auto words = [=, &c] { wordsKernel<<<tokens / 32, 32, 0, c.stream>>>(w, a.roots, a.floor, a.target); };
  if (!args.has("sigmoid")) {
    return [=, run = a.code.p ? norm<FEATURES | PLANES>(c, a) : norm<FEATURES>(c, a)] { run(), words(); };
  }

  Digits router(c, j, "router");
  Curve sigmoid(args["sigmoid"]);
  std::vector<i64> forms;
  for (auto &gate : sigmoid.gates) forms.insert(forms.end(), gate.begin(), gate.end());
  forms.insert(forms.end(), sigmoid.forms[0].begin(), sigmoid.forms[0].end());
  int experts = router.n / a.width, room = args["room"].num(experts);
  i32 *sums = c.scratch<i32>(4 * tokens * experts);
  std::vector<i64> bias = args["bias"].nums();
  bias.resize(experts);
  Route r{sums, tokens, sigmoid.offset, experts, sigmoid.low, sigmoid.over, sigmoid.digits, c.constant(forms),
          {c, j, "choice"}, {c, j, "share"}, j["bufs"].has("experts") ? c.at<u32>(j["bufs"]["experts"]) : nullptr, a.shares,
          {c, j, "logits"}, c.constant(bias), room, std::max(experts / c.cards, 1), (room - experts) / c.cards};
  REQUIRE(experts % 8 == 0 && r.choice.width <= 64 && sigmoid.digits <= 64);
  const Gemm *logits = Gemm::prepare(c, {2 * tokens, 2 * experts, a.width});
  return [=, &c, before = norm<FEATURES>(c, a)] {
    before(), words();
    logits->run(a.x.p, router.p, sums, c.stream);
    routeKernel<<<tokens / 32, dim3(32, ROUTE_WARPS), 0, c.stream>>>(r);
    encodeRouted<<<tokens, roundUp(a.width / 16, 32), 0, c.stream>>>(a);
  };
}

CALL(ints_features) {
  const Json &code = j["args"]["code"];
  const Table table(c, j, "code");
  const int tokens = tokensOf(c);
  Norm a{.features{c, j, "features"}, .bits = (int)code["coefs"][0][0].size(), .inputs = (int)code["coefs"].size(), .outputs = (int)code["constant"].size()};
  a.width = a.features.n / tokens / a.outputs * a.inputs, a.coefs = c.constant(featureTables(code));
  const u32 *planes = table.p + j["args"]["first"].num();
  return [=, &c, starts = table.starts(c, a.width / 32)] { encodePlanes<<<tokens, roundUp(a.width / 16, 32), 0, c.stream>>>(a, planes, starts); };
}

CALL(ints_inner_table) {
  Norm a = describe(c, j);
  return a.shares.p ? norm<PLANES | ROUTED>(c, a) : norm<PLANES>(c, a);
}

}  // namespace ints
