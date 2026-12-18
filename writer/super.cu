// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Super's calls that look at earlier positions. Each gives what the proof's call gives, and lays no table.
#include "../functions/super/conv.cuh"
#include "../functions/super/falling.cuh"
#include "../functions/super/scan.cuh"
#include "../functions/super/steps.cuh"
#include "seats.h"

namespace super {
namespace {

// Later calls work on all rows, so the idle ones get a value in range.
template <int BITS> void clearIdle(Card &c, const Seated &s, Digits<BITS> out) {
  const i64 used = out.n / c.config()["positions"].num() * s.rows;
  if (used < out.n) CUDA(cudaMemset2DAsync(out.p + used, out.n, 0, out.n - used, out.COUNT, c.stream));
}

// ---- The convolution. A seat keeps its last sums, each in the place of its position modulo their number.

constexpr int KEPT = TAPS - 1;

// A block has 128 lines of a stint, and its warps take turns at the tokens.
template <class Conv> __global__ void __launch_bounds__(256) convolveSeated(Conv c, Seated s, int4 *kept) {
  const Stint stint = s.stints[blockIdx.y];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, lines = c.biases.n, line = 128 * blockIdx.x + 4 * lane;
  auto place = [&](int i) -> int4 & { return kept[((i64)stint.seat * KEPT + (stint.position + i) % KEPT) * (lines / 4) + line / 4]; };
  auto entry = [&](int i) { return (i64)(stint.row + i) * lines + line; };
  i32 tap[4][TAPS], bias[4];
  UNROLL for (int i = 0; i < 4; i++) c.taps.load(TAPS * (line + i), tap[i]);
  c.biases.load(line, bias);
  const u64 limits[2] = {(u64)c.limits[lane], (u64)c.limits[min(lane + 32, c.CHOICES - 1)]};
  for (int i = warp; i < stint.count; i += 8) {
    i64 a[4];
    UNROLL for (int l = 0; l < 4; l++) a[l] = (i64)bias[l] << CONV_BIAS;
    UNROLL for (int k = 0; k < TAPS; k++) {
      const int from = i + k - KEPT;
      alignas(16) i32 sums[4] = {};
      if (from >= 0) {
        c.sums.load(entry(from), sums);
      } else if (stint.position + from >= 0) {
        *(int4 *)sums = place(from);
      }
      UNROLL for (int l = 0; l < 4; l++) a[l] = addProduct(a[l], tap[l][k], sums[l]);
    }
    u64 squares;
    const int choice = c.template lay<false>(entry(i), a, limits, blockIdx.x % 2, squares), row = stint.row + i;
    if (c.exponents && lane == 0) c.exponents[(row / 32 * gridDim.x + blockIdx.x) * 32 + row % 32] = c.octaves[choice];
  }
  __syncthreads();
  if (const int last = stint.count - 1 - warp; warp < KEPT && last >= 0) {
    alignas(16) i32 sums[4];
    c.sums.load(entry(last), sums);
    place(last) = *(int4 *)sums;
  }
}

template <Silu S, int SHIFT> Step convolve(Card &c, const Json &j) {
  const Conv<S, SHIFT> conv(c, j, j["bufs"]);
  Seats &seats = c.state<Seats>();
  return [=, &c, &s = seats.now, kept = seats.state(c, 4 * KEPT * conv.biases.n)] {
    if (s.count) convolveSeated<<<dim3(conv.biases.n / 128, s.count), 256, 0, c.stream>>>(conv, s, (int4 *)*kept);
  };
}

// ---- The walk

template <bool LOW> __global__ void __launch_bounds__(32) walkSeated(Heads h, Seated s, longlong2 *kept) {
  const Stint stint = s.stints[blockIdx.y];
  const int head = blockIdx.x * 32 + threadIdx.x;
  if (head >= h.heads) return;
  longlong2 &own = kept[stint.seat * h.heads + head];
  Walk walk;
  if (stint.position) walk.depth = own.x, walk.total = own.y;
  State *states = h.states + stint.row * h.heads + head;
  for (int i = 0; i < stint.count; i++, states += h.heads) {
    Given given = *(Given *)states;
    if constexpr (LOW) {
      i64 log;
      h.logarithm(stint.row + i, head, log);
      given.decay = h.decay.value<LOW>(log + (h.rate[head] << RATE));
    }
    *states = walk.step<LOW>(h, given);
  }
  own = {walk.depth, walk.total};
}

// The notes of a finer scan.
using Finer = Weighing<FINER>;

template <bool LOW> __global__ void finerNotes(Heads h, Shape shape, Finer *notes) {
  constexpr int CUT = Doubler<WEIGHT>::CUT - FINER;
  const int row = blockIdx.x, head = threadIdx.x;
  const State own = h.states[row * h.heads + head];
  i64 log;
  h.logarithm(row, head, log);
  const i64 carried = own.total - h.weight.value<LOW>(log + h.exponent(row, head, 0) - i32(own.depth >> DEEPER));
  auto step = [&](int cut) { return u64((own.total >> cut) - (carried >> cut)); };
  notes[shape.word(row, head)] = {step(CUT) | (min(own.jump, 2) | step(CUT + BUCKET) << 2) << Finer::NEAR};
}

// ---- The scan

// Half a head's states. With their signs "now" has 53 bits and "later" 45 (format.py), which makes three words and two bits.
// A thread has 16 states of one channel.
struct Half {
  static constexpr int THREADS = 256, EACH = 16, LANES = STATES / EACH, LATER = 52 - BUCKET + 1;
  static_assert(THREADS / LANES * 2 == CHANNELS && 2 * LATER + BUCKET == 98);
  uint4 words[3][EACH / 4][THREADS];
  u32 tops[THREADS];

  DEVICE void load(i64 (&now)[EACH], i64 (&later)[EACH]) const {
    const u32 top = tops[threadIdx.x];
    UNROLL for (int q = 0; q < EACH / 4; q++) {
      const uint4 w[3] = {words[0][q][threadIdx.x], words[1][q][threadIdx.x], words[2][q][threadIdx.x]};
      UNROLL for (int i = 0; i < 4; i++) {
        const u64 low = (&w[0].x)[i], middle = (&w[1].x)[i], high = (&w[2].x)[i];
        later[4 * q + i] = i64((middle << 32 | low) << (64 - LATER)) >> (64 - LATER);
        now[4 * q + i] = i64((u64)(top >> 2 * (4 * q + i)) << 62 | high << 30 | middle >> 2) >> (LATER - 34);
      }
    }
  }

  DEVICE void store(const i64 (&now)[EACH], const i64 (&later)[EACH]) {
    u32 top = 0;
    UNROLL for (int q = 0; q < EACH / 4; q++) {
      uint4 w[3];
      UNROLL for (int i = 0; i < 4; i++) {
        const i64 a = now[4 * q + i], b = later[4 * q + i];
        (&w[0].x)[i] = b, (&w[1].x)[i] = a << (LATER - 32) | (b >> 32 & ((1 << (LATER - 32)) - 1)), (&w[2].x)[i] = a >> (64 - LATER);
        top |= u32(a >> (96 - LATER) & 3) << 2 * (4 * q + i);
      }
      UNROLL for (int k = 0; k < 3; k++) words[k][q][threadIdx.x] = w[k];
    }
    tops[threadIdx.x] = top;
  }
};

__global__ void __launch_bounds__(Half::THREADS) scanSeated(Shape shape, Seated s, Half *kept, const Weight *weights, const i64 *skips,
                                                            Digits<22> xs, Digits<15> bc, Digits<39> y) {
  constexpr int EACH = Half::EACH, LOW = 26;
  const Stint stint = s.stints[blockIdx.y];
  const int head = blockIdx.x / 2, channel = (blockIdx.x * Half::THREADS + threadIdx.x) / Half::LANES, lane = threadIdx.x % Half::LANES;
  Half &own = kept[(i64)stint.seat * gridDim.x + blockIdx.x];
  i64 now[EACH] = {}, later[EACH] = {};
  if (stint.position) own.load(now, later);
  for (int row = stint.row; row < stint.row + stint.count; row++) {
    const Weight w = weights[shape.word(row, head)];
    const i64 at = (i64)row * shape.heads * CHANNELS + channel, sides = shape.state(row, head / (shape.heads / shape.groups)) + EACH * lane;
    const i32 x = xs[at], far = w.far() * x;
    const i64 near = (i64)w.near() * x;
    i64 low = 0, high = 0;
    UNROLL for (int first = 0; first < EACH; first += 4) {
      i32 b[4], c[4];
      bc.load(sides + first, b), bc.load(sides + STATES + first, c);
      UNROLL for (int i = first; i < first + 4; i++) {
        now[i] = (w.jump() == 0 ? now[i] : w.jump() == 1 ? later[i] : 0) + near * b[i % 4];
        later[i] = addProduct(w.jump() == 0 ? later[i] : 0, far, b[i % 4]);
        low = addProduct(low, now[i] & ((1 << LOW) - 1), c[i % 4]), high = addProduct(high, now[i] >> LOW, c[i % 4]);
      }
    }
    UNROLL for (int across = 1; across < Half::LANES; across *= 2) low += __shfl_xor_sync(~0u, low, across), high += __shfl_xor_sync(~0u, high, across);
    const i128 sum = ((i128)high << LOW) + low + (i128)skips[shape.word(row, head)] * x;
    if (lane == 0) y.set(at, (sum + (1 << (Y_CUT - 1))) >> Y_CUT);
  }
  own.store(now, later);
}

// The same with finer weights, whose states take 64 bits each.
struct FinerHalf {
  i64 states[2][Half::EACH][Half::THREADS];
};

__global__ void __launch_bounds__(Half::THREADS) scanFiner(Shape shape, Seated s, FinerHalf *kept, const Finer *weights, const i64 *skips,
                                                           Digits<22> xs, Digits<15> bc, Digits<39> y) {
  constexpr int EACH = Half::EACH, LOW = 26, CUT = Y_CUT + FINER;
  const Stint stint = s.stints[blockIdx.y];
  const int head = blockIdx.x / 2, channel = (blockIdx.x * Half::THREADS + threadIdx.x) / Half::LANES, lane = threadIdx.x % Half::LANES;
  FinerHalf &own = kept[(i64)stint.seat * gridDim.x + blockIdx.x];
  i64 now[EACH] = {}, later[EACH] = {};
  UNROLL for (int i = 0; i < EACH && stint.position; i++) now[i] = own.states[0][i][threadIdx.x], later[i] = own.states[1][i][threadIdx.x];
  for (int row = stint.row; row < stint.row + stint.count; row++) {
    const Finer w = weights[shape.word(row, head)];
    const i64 at = (i64)row * shape.heads * CHANNELS + channel, sides = shape.state(row, head / (shape.heads / shape.groups)) + EACH * lane;
    const i64 x = xs[at], near = w.near() * x, far = w.far() * x;
    const u32 jump = w.jump();
    i64 low = 0, high = 0;
    UNROLL for (int first = 0; first < EACH; first += 4) {
      i32 b[4], c[4];
      bc.load(sides + first, b), bc.load(sides + STATES + first, c);
      UNROLL for (int i = first; i < first + 4; i++) {
        now[i] = (jump == 0 ? now[i] : jump == 1 ? later[i] : 0) + near * b[i % 4];
        later[i] = (jump == 0 ? later[i] : 0) + far * b[i % 4];
        low = addProduct(low, now[i] & ((1 << LOW) - 1), c[i % 4]), high = addProduct(high, now[i] >> LOW, c[i % 4]);
      }
    }
    UNROLL for (int across = 1; across < Half::LANES; across *= 2) low += __shfl_xor_sync(~0u, low, across), high += __shfl_xor_sync(~0u, high, across);
    const i128 sum = ((i128)high << LOW) + low + (i128)skips[shape.word(row, head)] * (x << FINER);
    if (lane == 0) y.set(at, (sum + (1ll << (CUT - 1))) >> CUT);
  }
  UNROLL for (int i = 0; i < EACH; i++) own.states[0][i][threadIdx.x] = now[i], own.states[1][i][threadIdx.x] = later[i];
}

// ---- Attention. A position keeps both digits of k, and then those of v.

constexpr int FEW = 4;
using Total = unsigned long long;

__global__ void keepKeys(Seated s, u32 *cache, Digits<KEY.bits> k, Digits<VALUE.bits> v) {
  const int words = blockDim.x, row = blockIdx.x;
  u32 *to = cache + s.entry(s.seats[row], s.positions[row]) * 4 * words + threadIdx.x;
  UNROLL for (int d = 0; d < 4; d++) to[d * words] = ((const u32 *)((d < 2 ? k.p : v.p) + d % 2 * k.n))[row * words + threadIdx.x];
}

// A block has a few queries of one row and key head.
__global__ void __launch_bounds__(256) attendSeated(Seated s, u8 *cache, int queries, Falling falling, Digits<QUERY.bits> q, Digits<VALUE.bits> o) {
  extern __shared__ int4 found[];  // by key: the scores, and then the weights
  __shared__ i32 tops[FEW];
  __shared__ Total totals[FEW], sums[FEW][HEAD];
  const int row = blockIdx.x, head = blockIdx.y, first = FEW * blockIdx.z, line = gridDim.y * HEAD, keys = s.positions[row] + 1;
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, part = threadIdx.x % 8 * 16;
  auto query = [&](int i) { return ((i64)row * queries + min(first + i, queries - 1)) * line + head * HEAD; };
  auto cached = [&, seat = s.seats[row]](int key) { return cache + s.entry(seat, key) * 4 * line + head * HEAD; };
  if (threadIdx.x < FEW) tops[threadIdx.x] = 0, totals[threadIdx.x] = 0;
  for (int i = threadIdx.x; i < FEW * HEAD; i += 256) sums[i / HEAD][i % HEAD] = 0;
  __syncthreads();

  // Eight threads share a key.
  int4 digits[FEW][2];
  i32 best[FEW];
  UNROLL for (int i = 0; i < 2 * FEW; i++) digits[i / 2][i % 2] = *(const int4 *)(q.p + i % 2 * q.n + query(i / 2) + part), best[i / 2] = FLOOR;
  for (int from = 0; from < keys; from += 32) {
    const int key = min(from + threadIdx.x / 8, keys - 1);
    const int4 k[2] = {*(const int4 *)(cached(key) + part), *(const int4 *)(cached(key) + line + part)};
    i32 score[FEW];
    UNROLL for (int i = 0; i < FEW; i++) {
      auto times = [&](int4 u, int4 v) { return __dp4a(u.x, v.x, __dp4a(u.y, v.y, __dp4a(u.z, v.z, __dp4a(u.w, v.w, 0)))); };
      score[i] = times(digits[i][0], k[0]) + 256 * (times(digits[i][0], k[1]) + times(digits[i][1], k[0]) + 256 * times(digits[i][1], k[1]));
      UNROLL for (int across = 1; across < 8; across *= 2) score[i] += __shfl_xor_sync(~0u, score[i], across);
      best[i] = max(best[i], score[i]);
    }
    if (part == 0) found[key] = {score[0], score[1], score[2], score[3]};
  }
  UNROLL for (int i = 0; i < FEW; i++) {
    best[i] = __reduce_max_sync(~0u, best[i]);
    if (lane == 0) atomicMax(tops + i, best[i] - FLOOR);
  }
  __syncthreads();

  Total total = 0;
  for (int i = threadIdx.x; i < FEW * keys; i += 256) {
    i32 &entry = ((i32 *)found)[i];
    total += entry = falling(tops[i % FEW], entry, true).weight();
  }
  atomicAdd(totals + threadIdx.x % FEW, total);
  __syncthreads();

  // A warp takes a key, and a thread four coordinates.
  i64 mixed[FEW][4] = {};
  for (int key = warp; key < keys; key += 8) {
    const int4 weights = found[key];
    i32 v[4];
    Digits<VALUE.bits>(cached(key) + 2 * line, line).load(4 * lane, v);
    UNROLL for (int i = 0; i < 4 * FEW; i++) mixed[i / 4][i % 4] = addProduct(mixed[i / 4][i % 4], (&weights.x)[i / 4], v[i % 4]);
  }
  UNROLL for (int i = 0; i < 4 * FEW; i++) atomicAdd(&sums[i / 4][4 * lane + i % 4], mixed[i / 4][i % 4]);
  __syncthreads();

  if (warp >= FEW || first + warp >= queries) return;
  const i64 factor = (1ull << AVERAGE) / totals[warp];
  i32 out[4];
  UNROLL for (int i = 0; i < 4; i++) rounded<MIXED>(factor * (i64)sums[warp][4 * lane + i], out[i]);
  o.store(query(warp) + 4 * lane, out);
}

}  // namespace

CALL(cached_super_conv) {
  const std::string curve = j["args"]["curve"].str();
  return curve == "bc" ? convolve<BC_CONV, STATE_SHIFT>(c, j) : curve == "x" ? convolve<X_CONV, 0>(c, j) : convolve<FINER_CONV, 0>(c, j);
}

CALL(cached_super_steps) {
  const bool lower = j["args"]["far"]["lower"].flag(), finer = byScan(j, [](int fine) { return fine > 0; });
  Step notes;
  const Step steps = stepsAround(c, j, [&](const Heads &h, auto) -> Step {
    Seats &seats = c.state<Seats>();
    notes = [=, &c, &s = seats.now, shape = Shape(c), out = c.at<Finer>(j["bufs"]["steps"]), kernel = lower ? finerNotes<true> : finerNotes<false>] {
      if (finer && s.rows) kernel<<<s.rows, h.heads, 0, c.stream>>>(h, shape, out);
    };
    return [=, &c, &s = seats.now, kept = seats.state(c, sizeof(longlong2) * h.heads), kernel = lower ? walkSeated<true> : walkSeated<false>] {
      if (s.count) kernel<<<dim3(ceilDiv(h.heads, 32), s.count), 32, 0, c.stream>>>(h, s, (longlong2 *)*kept);
    };
  });
  return [=] { steps(), notes(); };
}

CALL(cached_super_scan) {
  const Json &b = j["bufs"];
  const Shape shape(c);
  const Digits<22> x(c, b["x"]);
  const Digits<15> bc(c, b["bc"]);
  const Digits<39> y(c, b["y"]);
  Seats &seats = c.state<Seats>();
  if (byScan(j, [](int fine) { return fine > 0; })) {
    return [=, &c, &s = seats.now, kept = seats.state(c, 2 * shape.heads * sizeof(FinerHalf)), weights = c.at<Finer>(b["steps"]),
            skips = c.at<i64>(b["skips"])] {
      clearIdle(c, s, y);
      if (s.count) scanFiner<<<dim3(2 * shape.heads, s.count), Half::THREADS, 0, c.stream>>>(shape, s, (FinerHalf *)*kept, weights, skips, x, bc, y);
    };
  }
  return [=, &c, &s = seats.now, kept = seats.state(c, 2 * shape.heads * sizeof(Half)), weights = c.at<Weight>(b["steps"]), skips = c.at<i64>(b["skips"])] {
    clearIdle(c, s, y);
    if (s.count) scanSeated<<<dim3(2 * shape.heads, s.count), Half::THREADS, 0, c.stream>>>(shape, s, (Half *)*kept, weights, skips, x, bc, y);
  };
}

CALL(cached_super_attend) {
  const Json &b = j["bufs"];
  const int heads = c.config()["key_heads"].num(), queries = c.config()["queries"].num() / heads, room = sizeof(int4) * c.config()["longest"].num();
  const Digits<QUERY.bits> q(c, b["q"]);
  const Digits<KEY.bits> k(c, b["k"]);
  const Digits<VALUE.bits> v(c, b["v"]), o(c, b["o"]);
  const Falling falling(c, b);
  Seats &seats = c.state<Seats>();
  CUDA(cudaFuncSetAttribute(attendSeated, cudaFuncAttributeMaxDynamicSharedMemorySize, room));
  return [=, &c, &s = seats.now, cache = seats.cache(c, 4 * heads * HEAD)] {
    clearIdle(c, s, o);
    if (!s.rows) return;
    keepKeys<<<s.rows, heads * HEAD / 4, 0, c.stream>>>(s, (u32 *)*cache, k, v);
    attendSeated<<<dim3(s.rows, heads, ceilDiv(queries, FEW)), 256, room, c.stream>>>(s, *cache, queries, falling, q, o);
  };
}

}  // namespace super
