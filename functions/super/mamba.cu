// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A Mamba block before and after its scan: the convolutions and the gated norm.
#include "../ints/linear.cuh"
#include "conv.cuh"
#include "scan.cuh"

namespace super {
namespace {

// ---- x, B and C

// A warp takes 128 lines through 32 tokens. Without STORES it writes no wide table and no stored tensor.
template <bool STORES, Silu S, int SHIFT> __global__ void __launch_bounds__(256) convKernel(Conv<S, SHIFT> c, int tokens, int lines, int each) {
  const int warp = blockIdx.x * 8 + threadIdx.x / 32, lane = threadIdx.x % 32, across = lines / 128;
  const int line = warp % across * 128 + 4 * lane, first = warp / across * c.TOKENS;
  if (first >= tokens) return;
  i32 tap[4][TAPS], bias[4], recent[TAPS][4] = {}, coming[4];
  i64 at = (i64)first * lines + line;
  UNROLL for (int i = 0; i < 4; i++) c.taps.load(TAPS * (c.far.own(line, each) + i), tap[i]);
  c.biases.load(c.far.own(line, each), bias), c.sums.load(at, coming);
  bool goesOn = !c.starts.at(first / 32);
  i64 behind = at;  // the tokens before
  if (c.far.chunks && !goesOn) {
    const int number = c.far.number(line / each, first > 0), before = max(number - 1, 0);
    goesOn = number & (c.far.chunks - 1);
    behind = (i64)(c.far.slot(before) + 1) * (tokens / 2) * lines + c.far.group(before) * each + line % each;
  }
  UNROLL for (int k = 1; k < TAPS; k++) {
    if (goesOn) c.sums.load(behind - (TAPS - k) * lines, recent[k]);
  }
  const u64 limits[2] = {(u64)c.limits[lane], (u64)c.limits[min(lane + 32, c.CHOICES - 1)]};
  u64 own = 0;
  int chosen = 0;
#pragma unroll TAPS
  for (int t = 0; t < c.TOKENS; t++, at += lines) {
    i64 a[4];
    UNROLL for (int i = 0; i < 4; i++) {
      a[i] = (i64)bias[i] << CONV_BIAS;
      UNROLL for (int k = 0; k < TAPS; k++) {
        recent[k][i] = k + 1 < TAPS ? recent[(k + 1) % TAPS][i] : coming[i];
        a[i] = addProduct(a[i], tap[i][k], recent[k][i]);
      }
    }
    c.sums.load(at + lines * (t + 1 < c.TOKENS), coming);
    u64 squares;
    const int choice = c.template lay<STORES>(at, a, limits, warp % 2, squares);
    if (lane == t) own = squares, chosen = choice;
  }
  if constexpr (SHIFT > 0) {
    const u64 limit = c.limits[chosen], floor = c.limits[max(chosen - 1, 0)] * (chosen > 0);
    if (c.words.p) c.words.store(32 * warp + lane, markers<c.CHOICES - 1>(chosen) + field<c.ROOM>(limit - 1 - own) + field<c.ROOM>(own - floor));
    if (c.exponents) c.exponents[32 * warp + lane] = c.octaves[chosen];
  }
}

template <Silu S, int SHIFT> Step convolve(Card &c, const Json &j) {
  const Conv<S, SHIFT> conv(c, j, j["bufs"]);
  const auto kernel = conv.table.p || conv.shifted.p || conv.silu.wanted() ? convKernel<true, S, SHIFT> : convKernel<false, S, SHIFT>;
  const i64 n = conv.sums.n, lines = conv.biases.n, each = lines / c.config()["groups"].num();
  return [=, &c] { kernel<<<ceilDiv(n, 8 * 128 * conv.TOKENS), 256, 0, c.stream>>>(conv, n / lines, lines, each); };
}

// ---- The gated norm

constexpr int planes(Root r) { return 3 * r.bits + 2 * r.cut + 2; }

DEVICE double nearly(u128 a) { return (double)(u64)(a >> 64) * 0x1p64 + (double)(u64)a; }

template <Root R> DEVICE Bits<planes(R)> rooted(u128 a, u64 &out) {
  const u128 high = a >> 2 * R.cut;
  u64 r = sqrt(nearly(high)) * (1 - 0x1p-50);
  r += (u64)(nearly(high - (u128)r * r) / (2.000001 * r + 2));
  r += high - (u128)r * r > 2 * r;
  const u128 over = a - ((u128)r * r << 2 * R.cut);
  out = r + 1;
  return field<R.bits>(r) + field<2 * R.cut + R.bits + 1>(over) + field<R.bits + 1>(2 * r - u64(over >> 2 * R.cut));
}

// A head's multiplier, and the words that lead to it. total adds a number over the group's heads.
template <End E> struct Multiplier {
  static constexpr int LENGTH = HEAD_ROOT.bits + GAIN_BITS, GROUP = INVERSE_BITS + 2 * GROUP_ROOT.bits;
  static constexpr int OWN = INVERSE_BITS + GAIN_BITS;
  Bits<planes(HEAD_ROOT)> first;
  Bits<LENGTH> length;
  Bits<planes(GROUP_ROOT)> second;
  Bits<GROUP> group;
  Bits<OWN> own;
  i64 value;

  DEVICE Multiplier(u128 squares, u64 gain, u64 epsilon, auto total) {
    u64 root, factor;
    first = rooted<HEAD_ROOT>(squares, root);
    const u128 weighed = (u128)root * gain + (1ull << (E.lengthCut - 1));
    const u64 cut = weighed >> E.lengthCut;
    second = rooted<GROUP_ROOT>(total((u128)cut * cut) + epsilon, root);
    length = field<LENGTH>(weighed);
    group = divided<INVERSE_BITS, GROUP_ROOT.bits>((u64)E.root << (INVERSE - 8), root, factor);
    own = field<OWN>((u128)factor * gain);
    value = i64((u128)factor * gain >> (INVERSE + E.lengthCut + HEAD_ROOT.cut - E.bits - E.cut)) + E.plus;
  }
};

template <Silu S, End E> struct Gate {
  static constexpr int PLANES = Y_CUT + SiluCurve<S>::PLANES + E.cut, CUT = E.cut, BITS = E.bits | 7, SHIFT = S.shift;
  using Multiplier = super::Multiplier<E>;
  Shape shape;
  Digits<39> y;
  Digits<23> z;
  Digits<BITS> normed, note;
  Digits<7> scale;
  Digits<GATED> sums;
  Digits<2 * GATED + 6> squares;
  u32 *rest;
  i64 *gain, *multiplier;
  SiluCurve<S> silu;
  Table<PLANES> table;
  Table<planes(HEAD_ROOT)> lengths;
  Table<Multiplier::LENGTH> length;
  u64 epsilon;
  Table<planes(GROUP_ROOT)> roots;
  Table<Multiplier::GROUP> factors;
  Table<Multiplier::OWN> multipliers;

  Gate(Card &c, const Json &j, const Json &b)
      : shape(c, j), y(optional<39>(c, b, "y")), z(optional<23>(c, b, "z")), normed(optional<BITS>(c, b, "normed")), note(optional<BITS>(c, b, "note")),
        scale(optional<7>(c, b, "scale")), sums(optional<GATED>(c, b, "sums")), squares(optional<2 * GATED + 6>(c, b, "squares")), silu(c, j),
        table(c, b[finer(j) ? "" : "table"], z.n), lengths(c, b["lengths"], shape.words()), length(c, b["length"], shape.words()),
        epsilon(c.config()["group_epsilon"].num((u64(CHANNELS * inGroup()) << 2 * LENGTH_UNIT) / c.config()["epsilon"].num(EPSILON))),
        roots(c, b["root"], shape.words() / inGroup()), factors(c, b["factor"], shape.words() / inGroup()), multipliers(c, b["multipliers"], shape.words()) {
    auto list = [&](const char *role) { return b.has(role) ? c.at<u32>(b[role]) : nullptr; };
    rest = list("rest"), gain = (i64 *)list("gain"), multiplier = (i64 *)list("multiplier");
    REQUIRE(16 % inGroup() == 0 && shape.words() % 64 == 0 && !(epsilon >> 33));
  }

  static bool finer(const Json &j) { return byScan(j, [](int fine) { return fine > 0; }); }

  // In place of table and rest, after a finer scan.
  struct Finer {
    Table<PLANES + FINER> table;
    Digits<Y_CUT + FINER> rest;
  };

  HD int inGroup() const { return shape.heads / shape.groups; }
  HD int own(int channel) const { return shape.far.own(channel, inGroup() * CHANNELS); }
};

// Entries of an int buffer, in registers.
template <int BITS> struct Sixteen {
  uint4 digits[Digits<BITS>::COUNT];

  Sixteen() = default;
  DEVICE Sixteen(const Digits<BITS> &from, u32 at) {
    UNROLL for (int d = 0; d < from.COUNT; d++) digits[d] = __ldg((const uint4 *)(from.p + d * from.n + at));
  }
  DEVICE Digits<BITS> own() { return {(u8 *)digits, 16}; }
};

// Two threads take a head, so a warp has whole groups.
template <class Gate> __global__ void __launch_bounds__(128, 4) normKernel(Gate g) {
  const u32 word = blockIdx.x * 64 + threadIdx.x / 2, head = word % g.shape.heads, first = threadIdx.x % 2 * 16, at = word * CHANNELS + first;
  const u64 gain = g.gain[g.shape.word(word / g.shape.heads, head)];
  i64 gated[2][4][4];
  u128 squares = 0;
  UNROLL for (int half = 0; half < 2; half++) {
    Sixteen<39> ys(g.y, at + 32 * half);
    Sixteen<23> zs(g.z, at + 32 * half);
    Sixteen<7> scales(g.scale, g.own(head * CHANNELS) + first + 32 * half);
    UNROLL for (int q = 0; q < 4; q++) {
      i32 z[4], scale[4], s[4];
      Bits<g.silu.PLANES> unused[4];
      ys.own().load(4 * q, gated[half][q]), zs.own().load(4 * q, z), scales.own().load(4 * q, scale);
      UNROLL for (int i = 0; i < 4; i++) z[i] *= scale[i];
      g.silu.template lay<false>(0, z, unused, s);
      UNROLL for (int i = 0; i < 4; i++) {
        const u64 size = abs(gated[half][q][i] *= s[i]);
        squares += (u128)size * size;
      }
    }
  }
  auto other = [](u128 v, int across) { return (u128)__shfl_xor_sync(~0u, (u64)(v >> 64), across) << 64 | __shfl_xor_sync(~0u, (u64)v, across); };
  squares += other(squares, 1);
  if (g.squares.p && !first) g.squares.set(word, squares);
  const typename Gate::Multiplier m(squares, gain, g.epsilon, [&](u128 v) {
    for (int across = g.inGroup(); across > 1; across /= 2) v += other(v, across);
    return v;
  });
  UNROLL for (int half = 0; half < 2 && g.note.p; half++) {
    Sixteen<Gate::BITS> note;
    UNROLL for (int q = 0; q < 4; q++) {
      i32 out[4];
      UNROLL for (int i = 0; i < 4; i++) shifted<Gate::CUT>(gated[half][q][i] * m.value, out[i]);
      note.own().store(4 * q, out);
    }
    UNROLL for (int d = 0; d < g.note.COUNT; d++) *(uint4 *)(g.note.p + d * g.note.n + at + 32 * half) = note.digits[d];
  }
}

// A block has a group of one span, and a warp one of its heads.
template <class Gate> __global__ void __launch_bounds__(512) gateWordsKernel(Gate g) {
  __shared__ u128 parts[512];
  const u32 at = blockIdx.x * blockDim.x + threadIdx.x, lane = at % 32, heads = g.shape.heads;
  const u32 position = threadIdx.x / g.inGroup(), head = threadIdx.x % g.inGroup();  // Neighbours read neighbours.
  parts[32 * head + position] = g.squares[(at / 32 / heads * 32 + position) * heads + blockIdx.x * g.inGroup() % heads + head];
  __syncthreads();
  const typename Gate::Multiplier m(parts[threadIdx.x], g.gain[at], g.epsilon, [&](u128 v) {
    parts[threadIdx.x] = v, v = 0;
    __syncthreads();
    for (u32 i = lane; i < blockDim.x; i += 32) v += parts[i];
    return v;
  });
  if (g.lengths.p) g.lengths.store(at, m.first);
  if (g.length.p) g.length.store(at, m.length);
  if (g.roots.p && threadIdx.x < 32) g.roots.store(32 * blockIdx.x + lane, m.second);
  if (g.factors.p && threadIdx.x < 32) g.factors.store(32 * blockIdx.x + lane, m.group);
  if (g.multipliers.p) g.multipliers.store(at, m.own);
  if (g.multiplier) g.multiplier[at] = m.value;
}

// Lays the table, or else writes the stored tensors.
template <bool LAYS, class Gate, int FINE = 0> __global__ void __launch_bounds__(256) gateKernel(Gate g, typename Gate::Finer finer) {
  const u32 at = 4 * (blockIdx.x * 256 + threadIdx.x), width = g.shape.heads * CHANNELS, channel = at % width;
  const i64 multiplier = g.multiplier[g.shape.word(at / width, channel / CHANNELS)];
  const uint4 four = LAYS && !FINE ? *(const uint4 *)(g.rest + at) : uint4{};
  Int<Y_CUT + FINE> rest[4] = {(i32)four.x, (i32)four.y, (i32)four.z, (i32)four.w};
  if constexpr (FINE > 0) {
    finer.rest.load(at, rest);
  }
  i64 gated[4];
  i32 z[4], scale[4], s[4], out[4];
  Bits<g.silu.PLANES> curve[4];
  Bits<g.PLANES + FINE> all[4];
  g.y.load(at, gated), g.z.load(at, z), g.scale.load(g.own(channel), scale);
  UNROLL for (int i = 0; i < 4; i++) z[i] *= scale[i];
  g.silu.template lay<!LAYS>(at, z, curve, s);
  UNROLL for (int i = 0; i < 4; i++) all[i] = field<Y_CUT + FINE>(rest[i]) + curve[i] + shifted<Gate::CUT>((gated[i] *= s[i]) * multiplier, out[i]);
  if constexpr (FINE > 0) {
    finer.table.store(at, all);
  } else if (LAYS) {
    g.table.store(at, all);
  }
  if (!LAYS && g.sums.p) g.sums.store(at, gated);
  if (!LAYS && g.normed.p) g.normed.store(at, out);
}

// As lanefolds, for the form that normed or silu adds to its product. A warp takes a token.
// Weights and values meet in limbs, so that nothing carries.
template <bool OF_NORMED, class Gate> __global__ void __launch_bounds__(256, 2) gateFoldKernel(Gate g, const Fe *weights, Fe *out) {
  constexpr int LIMB = 22, LIMBS = 6, MASK = (1 << LIMB) - 1;
  __shared__ __align__(16) i32 limbs[256][8];
  const u32 width = g.shape.heads * CHANNELS, token = blockIdx.x * 8 + threadIdx.x / 32, lane = threadIdx.x % 32;
  UNROLL for (int l = 0; l < LIMBS; l++) limbs[threadIdx.x][l] = wide(weights[threadIdx.x % (width / 32)]) >> LIMB * l & MASK;
  __syncthreads();
  i64 sums[4][LIMBS + OF_NORMED] = {};
#pragma unroll 4
  for (u32 first = 0; first < width; first += 128) {
    const u32 channel = first + 4 * lane, at = token * width + channel, ahead = token * width + min(first + 1024, width - 128) + lane % 4 * 32;
    const u8 *coming = OF_NORMED ? g.sums.p + min(lane / 4, Gate::CUT / 8) * g.sums.n : g.z.p + min(lane / 4, 2) * g.z.n;
    asm volatile("prefetch.global.L2 [%0];" ::"l"(coming + ahead));
    i32 values[2][4];
    if constexpr (OF_NORMED) {
      constexpr i64 HALF = 1ll << (Gate::CUT - 1);
      const u64 multiplier = g.multiplier[g.shape.word(token, channel / CHANNELS)];
      i64 low[4];
      Digits<Gate::CUT>(g.sums.p, g.sums.n).load(at, low);
      UNROLL for (int i = 0; i < 4; i++) {
        const i64 value = HALF - (low[i] * multiplier + HALF) % (2 * HALF);
        values[0][i] = value & MASK, values[1][i] = value >> LIMB;
      }
    } else {
      i32 z[4], scale[4], s[4];
      Bits<g.silu.PLANES> unused[4];
      g.z.load(at, z), g.scale.load(g.own(channel), scale);
      UNROLL for (int i = 0; i < 4; i++) z[i] *= scale[i];
      g.silu.template lay<false>(0, z, unused, s, values[1]);
      UNROLL for (int i = 0; i < 4; i++) values[0][i] = (s[i] << Gate::SHIFT) - values[1][i];
    }
    UNROLL for (int l = 0; l < LIMBS; l++)
      UNROLL for (int i = 0; i < 4 + 4 * OF_NORMED; i++) ::addProduct(sums[i % 4][l + i / 4], values[i / 4][i % 4], limbs[channel / 32][l]);
  }
  Fe total{};
  UNROLL for (int l = LIMBS + OF_NORMED - 1; l >= 0; l--) {
    auto trade = [&](i64 a, i64 b, int across) { return (lane & across ? b : a) + __shfl_xor_sync(~0u, lane & across ? a : b, across); };
    total = mulAdd(total, Fe{1 << LIMB}, fromSigned(trade(trade(sums[0][l], sums[1][l], 8), trade(sums[2][l], sums[3][l], 8), 16)));
  }
  out[32 * token + lane % 8 * 4 + lane / 8] = total;
}

// Field elements that stand for small integers, as signed digits.
__global__ void digitsKernel(const Fe *in, u8 *out, i64 n, int digits) {
  const i64 at = blockIdx.x * 256ll + threadIdx.x;
  if (at >= n) return;
  const Fe x = in[at];
  const u64 bias = 0x8080808080808080, bytes = (x.lo + (x.hi >> 63) * ((9ull << 32) - 1) + bias) ^ bias;
  for (int d = 0; d < digits; d++) out[d * n + at] = bytes >> 8 * d;
}

}  // namespace

CALL(super_digits) {
  const Json &b = j["bufs"];
  const i64 n = c.buffer(b["out"]).n, digits = c.buffer(b["out"]).digits;
  REQUIRE(c.buffer(b["elements"]).kind == Buffer::Field && c.buffer(b["elements"]).n == n && digits <= 8);
  return [=, &c, in = c.at<Fe>(b["elements"]), out = c.at<u8>(b["out"])] { digitsKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(in, out, n, digits); };
}

CALL(super_sums) {
  const Json &b = j["bufs"];
  const Digits<23> out(c, b["sums"]);
  const int length = CODE_BYTES * c.config()["width"].num(), lines = c.buffer(b["lines"]).n / length;
  const ints::Operands operands{c.at<i8>(b["features"]), c.at<i8>(b["lines"]), (int)(out.n / lines), lines, length};
  return [=, &c] { ints::linear(c, operands, ints::StoreSums{(i8 *)out.p, out.n, lines}); };
}

CALL(super_conv) {
  const std::string curve = j["args"]["curve"].str();
  return curve == "bc" ? convolve<BC_CONV, STATE_SHIFT>(c, j) : curve == "x" ? convolve<X_CONV, 0>(c, j) : convolve<FINER_CONV, 0>(c, j);
}

template <Silu S, End E> static Step gate(Card &c, const Json &j) {
  if (j["bufs"].has("y")) c.attached<EntryRange>(j["bufs"]["y"]).bits = GATED + 1 - S.held - S.slope + S.shift;
  using Gate = Gate<S, E>;
  const Json &b = j["bufs"];
  const Gate g(c, j, b);
  typename Gate::Finer finer{};
  if (g.finer(j) && b.has("table")) finer = {{c, b["table"], g.z.n}, {c, b["rest"]}};
  return [=, &c] {
    const int words = g.shape.words();
    if (g.note.p || (g.squares.p && g.y.p)) normKernel<<<words / 64, 128, 0, c.stream>>>(g);
    if (g.squares.p && (g.multiplier || !g.y.p)) gateWordsKernel<<<words / 32 / g.inGroup(), 32 * g.inGroup(), 0, c.stream>>>(g);
    if (g.table.p) gateKernel<true><<<words / 16, 256, 0, c.stream>>>(g, finer);
    if (finer.table.p) gateKernel<true, Gate, FINER><<<words / 16, 256, 0, c.stream>>>(g, finer);
    if (g.sums.p || g.normed.p || g.silu.wanted()) gateKernel<false><<<words / 16, 256, 0, c.stream>>>(g, finer);
  };
}

template <class Gate> static Step gateFold(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const Gate g(c, j, b);
  const auto kernel = j["args"]["of"].str() == "normed" ? gateFoldKernel<true, Gate> : gateFoldKernel<false, Gate>;
  REQUIRE(g.shape.heads % 2 == 0 && g.shape.heads <= 128);
  return [=, &c, weights = c.at<Fe>(b["weights"]), out = c.at<Fe>(b["out"])] {
    kernel<<<g.shape.texts * g.shape.positions / 8, 256, 0, c.stream>>>(g, weights, out);
  };
}

CALL(super_gate) { return (j["args"]["curve"].str() == "z" ? gate<GATE, NARROW> : gate<FINER_GATE, WIDE>)(c, j); }
CALL(super_gate_fold) { return (j["args"]["curve"].str() == "z" ? gateFold<Gate<GATE, NARROW>> : gateFold<Gate<FINER_GATE, WIDE>>)(c, j); }

}  // namespace super
