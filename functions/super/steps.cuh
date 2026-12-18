// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// All of the steps but the order in which the walk takes its tokens.
#pragma once
#include "gadgets.cuh"

namespace super {
namespace {

constexpr int POINT = LOG_STEP.unit, OCTAVE = 1 << POINT;
constexpr i64 RAISED = i64(16 - FULL) << (TOTAL_BITS - 4);

template <Doubling P> struct Doubler {
  static constexpr int CUT = P.bits - P.low, FINE = POINT - P.coarse, STEPS = 1 << P.coarse, OCTAVES = P.high - P.low + P.held;
  static constexpr int PLANES = FINE + STEPS - 1 + 6 + OCTAVES;
  const i64 *steps;

  Doubler(Card &c, int which) : steps(c.constant(c.config()["curves"]["doubling"][which].nums())) {}

  DEVICE static int piece(i32 a, int more = 0) { return max(min(a >> POINT, P.high) - P.low + more + 1, 0); }

  DEVICE Unsigned<CUT + P.high + 1> operator()(i32 a) const {
    const u32 factor = steps[(a >> FINE) & (STEPS - 1)] + ((a & ((1 << FINE) - 1)) >> (POINT - P.bits));
    return factor * (Unsigned<CUT + P.high + 1>(1) << piece(a) >> 1);
  }

  // With LOW, Lower of gadgets.py.
  template <bool LOW> DEVICE Unsigned<CUT + P.high + 1> value(i32 a) const {
    if constexpr (LOW) {
      constexpr u32 LOG2_E = 94548;  // in units of 2^-16
      const int below = piece(a, LOWER) - 1;
      const u32 shorter = (steps[(a >> FINE) & (STEPS - 1)] + (1 << (P.bits - P.coarse - 1)) + 8) >> 4;
      const u32 mean = ((LOG2_E << (P.bits - LOWER + (below & 3))) + (1 << 15)) >> 16;
      return (*this)(a) + (below < 0 || below >= LOWER ? 0 : below < 4 ? mean : shorter << (below & 3));
    } else {
      return (*this)(a);
    }
  }

  template <int MORE = 0> DEVICE Bits<PLANES + MORE> lay(i32 a) const {
    const int octave = a >> POINT;
    return field<FINE>(a) + markers<STEPS - 1>((a >> FINE) & (STEPS - 1)) + field<6>(octave - max(P.low - MORE, min(octave, P.high))) +
           markers<OCTAVES + MORE>(piece(a, MORE));
  }
};

constexpr int DEEPER = Doubler<DECAY>::CUT - POINT;  // The depth has so many more low bits.

struct alignas(16) State {
  i64 depth, total;
  i32 near, age, length;
  u16 far;
  u8 jump, forced;
};

// What the walk takes from a token. At the depth 0, its gain would lie so far above its floor.
struct alignas(16) Given {
  i64 decay;
  i32 height, above;
};

struct Heads {
  const i32 *sums, *exponents;
  Digits<7> scale, floor;
  Digits<23> bias, rate, skip;
  int positions, heads, groups;
  Straight<LOG_STEP> curve;
  Doubler<DECAY> decay;
  Doubler<WEIGHT> weight;
  Doubler<GAIN> gain;
  State *states;  // on (token, head)
  Starts starts;
  Far far;

  DEVICE int own(int head) const { return far.own(head, heads / groups); }
  DEVICE auto logarithm(int token, int head, i64 &out) const { return curve.lay(scale[own(head)] * sums[token * heads + head] + bias[own(head)], out); }
  DEVICE i32 exponent(int token, int head, int side) const {
    return OCTAVE * (side ? GAIN_OCTAVES - SURFACE : SURFACE) + exponents[((token / 32 * groups + head / (heads / groups)) * 2 + side) * 32 + token % 32];
  }
};

// Leaves what is given in the place of each state.
template <bool LOW> __global__ void heightsKernel(Heads h, int tokens) {
  const int at = blockIdx.x * blockDim.x + threadIdx.x, token = at / h.heads, head = at % h.heads;
  if (token >= tokens) return;
  i64 log;
  h.logarithm(token, head, log);
  *(Given *)(h.states + at) = {(i64)h.decay.value<LOW>(log + (h.rate[h.own(head)] << RATE)), i32(log + h.exponent(token, head, 0)), h.exponent(token, head, 1) - OCTAVE * h.floor[h.own(head)]};
}

constexpr i64 STRIDE = i64(BUCKET * OCTAVE) << DEEPER;

struct Walk {
  i64 depth = -STRIDE, total = 0;
  i32 age = 0, length = 0;

  template <bool LOW = false> DEVICE State step(const Heads &h, const Given &given) {
    constexpr int CUT = Doubler<WEIGHT>::CUT;
    const auto [decay, height, above] = given;
    const i32 forced = (total + RAISED) >> TOTAL_BITS, cut = (depth -= decay) >> DEEPER;
    const i32 jump = max(forced, (max(((height - cut) >> POINT) - WEIGHT.high, ~((above + cut) >> POINT)) + BUCKET) / BUCKET);
    const i64 before = jump ? total >> BUCKET : total;
    depth += STRIDE * jump;
    total = before + h.weight.value<LOW>(height - i32(depth >> DEEPER));
    length = jump > 1 ? 0 : jump ? age + 1 : length;
    age = jump ? 0 : age + 1;
    auto step = [&](int cut) { return i32((total >> cut) - (before >> cut)); };
    return {depth, total, step(CUT), age, length, (u16)step(CUT + BUCKET), (u8)jump, (u8)forced};
  }
};

// Those that aren't wanted are null.
template <int POSITION, int LOW = 0, int FINE = 0> struct Words {
  static constexpr bool LONG = 1 << POSITION > LONGEST, FAR = 1 << POSITION > VERY_LONGEST;
  static constexpr int DEPTH = POINT + DEEPER + 6, TOTAL = TOTAL_BITS + 1;
  Table<DEPTH + 11 + GAIN_BITS + 2 * TOTAL + 5 * POSITION + FAR> state;
  Table<Straight<LOG_STEP>::PLANES + Doubler<DECAY>::PLANES + LOW> steps;
  Table<Doubler<WEIGHT>::PLANES + LOW> heights;
  Table<Doubler<GAIN>::PLANES + 7 + SKIP_BITS + 1 + 2 * (GAIN.bits + 1)> gains;
  Table<FAR ? 256 : LONG ? 192 : 128> marks;
  Digits<WEIGHT.high + FINE> weights;
  Digits<23> summed;
  i64 *gain, *skips;
  u32 *notes, *top, *upper, *high, *low;

  // An edge's digits but the lowest, in slots of so many positions.
  static DEVICE uint3 digits(u32 edge, u32 positions) {
    const u32 most = FAR ? min(positions, 1024) : 1024, within = FAR ? edge % positions : edge;
    return {FAR ? edge / positions : 0, within / most, within % most / 32};
  }

  // The one-hots of a position's digits, whose planes take turns.
  static DEVICE auto marked(u32 edge, u32 positions) {
    if constexpr (FAR) {
      const uint3 d = digits(edge, positions);
      return field<128>(u128(1) << d.x * 4 | u128(2) << d.y * 4 | u128(4) << d.z * 4 | u128(8) << edge % 32 * 4);
    } else if constexpr (LONG) {
      return field<96>(u128(1) << edge / 1024 * 3 | u128(2) << edge / 32 % 32 * 3 | u128(4) << edge % 32 * 3);
    } else {
      return field<64>(1ull << edge / 32 * 2 | 2ull << edge % 32 * 2);
    }
  }
};

// A warp lays one head's words for a span.
template <int POSITION, int LOW, int FINE> __global__ void __launch_bounds__(256) wordsKernel(Heads h, Words<POSITION, LOW, FINE> w, int tokens) {
  const int at = blockIdx.x * 256 + threadIdx.x, head = at / 32 % h.heads, token = at / 32 / h.heads * 32 + at % 32;
  if (token >= tokens) return;
  const int members = h.heads / h.groups, number = w.FAR ? h.far.number(head / members, token / h.positions) : 0;
  const int row = token % h.positions, position = number * h.positions + row, twice = 2 * at - at % 32;
  const auto s = h.states[token * h.heads + head];
  const i32 depth = s.depth >> DEEPER, level = depth + h.exponent(token, head, 1), above = (level >> POINT) - h.floor[h.own(head)], high = above >= BUCKET;
  const int jump = min(s.jump, 2), start = position - s.age, before = start - s.length;
  i64 log;
  const auto argument = h.logarithm(token, head, log);
  const i32 height = log + h.exponent(token, head, 0) - depth;
  i32 near = s.near;
  u16 far = s.far;
  if constexpr (FINE > 0) {
    constexpr int CUT = Doubler<WEIGHT>::CUT - FINE;
    const i64 carried = s.total - h.weight.value<(LOW > 0)>(height);
    auto step = [&](int cut) { return i32((s.total >> cut) - (carried >> cut)); };
    near = step(CUT), far = step(CUT + BUCKET);
  }
  if (w.state.p) {
    int next = (token - row + (row + 1) % h.positions) * h.heads + head;
    if (const int chunk = (number + 1) % (2 * h.groups); w.FAR && row + 1 == h.positions) {
      next = h.far.slot(chunk) * h.positions * h.heads + h.far.group(chunk) * members + head % members;
    }
    const int coming = min(h.states[next].jump, 2);
    const auto raised = s.total + RAISED, none = 0 * raised;
    w.state.store(at, field<w.DEPTH>(s.depth) + field<4>(s.jump - jump) + markers<2>(jump) + field<1>(s.forced) +
                          field<2>((height < OCTAVE * (WEIGHT.high - BUCKET)) + high) + markers<2>(coming) + field<GAIN_BITS>(h.gain(level)) +
                          field<w.TOTAL>(coming ? none : raised) + field<w.TOTAL>(coming ? raised : none) +
                          field<POSITION>(s.age * (coming == 0)) + field<POSITION>(s.age * (coming == 1)) + field<POSITION>(s.age * (coming == 2)) +
                          field<POSITION>(s.length * (coming == 0)) + field<POSITION>(s.length * (coming > 0)) +
                          field<w.FAR>(s.depth >> w.DEPTH));
  }
  if (w.steps.p) w.steps.store(at, argument + h.decay.lay<LOW>(log + (h.rate[h.own(head)] << RATE)));
  if (w.heights.p) w.heights.store(at, h.weight.lay<LOW>(height));
  u64 within = h.gain(level & (OCTAVE - 1)), skip = (i64)h.skip[h.own(head)] << (2 * BC_UNIT + GAIN_OCTAVES + GAIN.bits - SKIP - max(h.gain.piece(level) - 1, 0));
  const auto quotient = divided<SKIP_BITS + 1, GAIN.bits + 1>(skip + (within << SKIP_BITS), within, skip);
  if (w.gains.p) w.gains.store(at, h.gain.lay(level) + field<6>(above - BUCKET * high) + field<1>(high) + quotient);
  if (w.skips) w.skips[at] = (skip - (1ll << SKIP_BITS)) << FINE;
  if (w.marks.p) w.marks.store(at, w.marked(start, h.positions) + w.marked(before, h.positions));
  if (w.gain) w.gain[at] = h.gain(level);
  if (w.weights.p) w.weights.set(twice, near), w.weights.set(twice + 32, far);
  using Note = Unsigned<FINE ? 64 : 32>;
  if (w.notes) ((Note *)w.notes)[at] = near | Note(jump | far << 2) << (WEIGHT.high + FINE);
  const uint3 first = w.digits(start, h.positions), second = w.digits(before, h.positions);
  if (w.summed.p) w.summed.set(token * h.heads + head, h.sums[token * h.heads + head]);
  if (w.top) w.top[twice] = first.x, w.top[twice + 32] = second.x;
  if (w.upper) w.upper[twice] = first.y, w.upper[twice + 32] = second.y;
  if (w.high) w.high[twice] = first.z, w.high[twice + 32] = second.z;
  if (w.low) w.low[twice] = start % 32, w.low[twice + 32] = before % 32;
}

// walk(heads, low) returns the step that goes from what is given to the states.
template <bool FAR = false> Step stepsAround(Card &c, const Json &j, auto walk) {
  const Json &b = j["bufs"], &config = c.config();
  const int n = c.buffer(b["sums"]).n, positions = config["positions"].num(), heads = config["heads"].num(), tokens = n / heads;
  const Far far(c, j);
  auto around = [&](auto bits, auto low, auto fine) -> Step {
    const Heads h{c.at<i32>(b["sums"]), c.at<i32>(b["exponents"]), {c, b["scale"]}, {c, b["floor"]}, {c, b["bias"]}, {c, b["rate"]}, {c, b["skip"]},
                  positions, heads, (int)config["groups"].num(), {c, "log_step"}, {c, 0}, {c, 1}, {c, 2}, c.scratch<State>(n), {c, b}, far};
    Words<bits, low, fine> w{};
    auto table = [&](auto &t, const char *role) {
      if (b.has(role)) t = {c, b[role], n};
    };
    auto list = [&](const char *role) { return b.has(role) ? c.at<u32>(b[role]) : nullptr; };
    table(w.state, "state"), table(w.steps, "step_words"), table(w.heights, "weight_words"), table(w.gains, "gain_words"), table(w.marks, "marks");
    if (b.has("weights")) w.weights = {c, b["weights"]};
    w.summed = optional<23>(c, b, "summed"), w.top = list("top");
    w.gain = (i64 *)list("gain"), w.skips = (i64 *)list("skips");
    w.notes = list("steps"), w.upper = list("upper"), w.high = list("high"), w.low = list("low");
    return [=, &c, walk = walk(h, low)] {
      heightsKernel<(low > 0)><<<ceilDiv(n, 256), 256, 0, c.stream>>>(h, tokens);
      walk();
      wordsKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(h, w, tokens);
    };
  };
  return byLength<16 * VERY_LONGEST>(c, [&](auto bits) -> Step {
    const std::integral_constant<int, 0> none;
    if constexpr (FAR && 1 << bits > VERY_LONGEST) {
      REQUIRE(far.chunks);
      const bool lower = j["args"]["far"]["lower"].flag();
      return byScan(j, [&](auto fine) { return lower ? around(bits, std::integral_constant<int, LOWER>(), fine) : around(bits, none, fine); });
    } else {
      REQUIRE(!far.chunks);
      return around(bits, none, none);
    }
  }, far.chunks ? std::max(far.chunks * positions, 2 * VERY_LONGEST) : 0);
}

}  // namespace
}  // namespace super
