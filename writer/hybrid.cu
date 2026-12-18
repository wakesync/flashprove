// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The state-space block of functions/hybrid, from its normed input to g, in long numbers.
//
// A seat keeps its last inputs, and their sums are taken again, so each row has TAPS rows in the product.
// x and B are kept for all positions, as in attention.
#include "../functions/exact/linear.cuh"
#include "../functions/hybrid/scan_steps.cuh"
#include "seats.h"

namespace exact {
namespace {

constexpr int KEPT = TAPS - 1;

struct Walk {
  u64 depth;
  int jumps;
};

// For each position and head.
struct Key {
  u16 x[CHANNELS];
  int jumps, octave;
};

struct Factors {
  u64 decay;
  int log;
  u32 up, down, query;
};

// A row of B or C.
struct States {
  i16 at[STATES];
  int floor;
};

struct Job {
  Stepping steps;
  int width, groups, own, heads;  // The last counts the live ones.
  const u16 *in, *taps[2], *biases[2], *skips;
  const u32 *factors;
  u16 *out, *rows;
  u32 *rowFactors;
  Factors *words;
  States *queries;
  Scaled sums[3], z;
};

struct Kept : Seated {
  u16 *inputs;
  u32 *factors;
  Walk *walks;
  Key *keys;
  States *states;

  DEVICE i64 entryOf(int row) const { return entry(seats[row], positions[row]); }
};

__global__ void gather(const Job *copy, const Kept s) {
  const Job &job = *copy;
  const int row = blockIdx.x, back = min(KEPT - blockIdx.y, s.positions[row]), seat = s.seats[row], to = TAPS * row + blockIdx.y;
  const bool here = row >= back && s.seats[row - back] == seat;
  const i64 from = here ? row - back : seat * KEPT + (s.positions[row] - back) % KEPT;
  for (int i = threadIdx.x; i < job.width; i += blockDim.x) job.rows[(i64)to * job.width + i] = (here ? job.in : s.inputs)[from * job.width + i];
  job.rowFactors[to] = (here ? job.factors : s.factors)[from];
}

__global__ void keep(const Job *copy, const Kept s) {
  const Job &job = *copy;
  const int row = blockIdx.x, seat = s.seats[row], to = seat * KEPT + s.positions[row] % KEPT;
  if (row + KEPT < s.rows && s.seats[row + KEPT] == seat) return;
  for (int i = threadIdx.x; i < job.width; i += blockDim.x) s.inputs[(i64)to * job.width + i] = job.in[(i64)row * job.width + i];
  s.factors[to] = job.factors[row];
}

// A thread has a head.
__global__ void __launch_bounds__(256) findDecays(const Job *copy, const Kept s) {
  const Job &job = *copy;
  Long sum, t;
  u32 place;
  job.sums[2].add(sum, TAPS * blockIdx.x + KEPT, threadIdx.x), t.add(sum, job.steps.octaves, -23), job.steps.find(t, threadIdx.x, place);
  job.words[blockIdx.x * job.heads + threadIdx.x] = {job.steps.decayAt(place, threadIdx.x), job.steps.log(place)};
}

__global__ void __launch_bounds__(256) walk(const Job *copy, const Kept s) {
  const Job &job = *copy;
  const Stint stint = s.stints[blockIdx.x];
  Walk &w = s.walks[stint.seat * job.heads + threadIdx.x];
  for (int row = stint.row; row < stint.row + stint.count; row++) {
    Factors &own = job.words[row * job.heads + threadIdx.x];
    const u64 total = w.depth + own.decay;
    w = s.positions[row] ? Walk{total % WHOLE_BUCKET, w.jumps + int(total / WHOLE_BUCKET)} : Walk{};
    const int depth = w.depth >> (DEPTH - LOG), log = own.log + depth;
    own.up = job.steps.up.at(log), own.down = job.steps.down.at(log), own.query = job.steps.queryAt(depth);
    Key &key = s.keys[s.entryOf(row) * job.heads + threadIdx.x];
    key.jumps = w.jumps, key.octave = keyOctave(log);
  }
}

__device__ __noinline__ Number<2> convolved(const Job &job, int part, int row, int column, int position) {
  const Scaled &in = job.sums[part];
  Long S(fromBf16(job.biases[part][column]));
  for (int k = KEPT - min(KEPT, position); k < TAPS; k++)
    in.sums.addWhole(S, TAPS * row + k, column, in.sums.times(in.factor(TAPS * row + k), job.taps[part][TAPS * column + k]));
  return valueOf(GATE, takeCell(GATE, S));
}

__global__ void __launch_bounds__(CHANNELS) convolveValues(const Job *copy, const Kept s) {
  const Job &job = *copy;
  const int row = blockIdx.x, head = blockIdx.y;
  Long S(convolved(job, 0, row, head * CHANNELS + threadIdx.x, s.positions[row]) * numberOf<1>(job.words[row * job.heads + head].up, UP_GRID));
  s.keys[s.entryOf(row) * job.heads + head].x[threadIdx.x] = bf16Of(takeCell(STORE, S));
}

__global__ void __launch_bounds__(STATES) convolveStates(const Job *copy, const Kept s) {
  const Job &job = *copy;
  __shared__ int floor;
  const int row = blockIdx.x, group = blockIdx.y, side = blockIdx.z;
  if (!threadIdx.x) floor = 0;
  __syncthreads();
  const Number<2> value = convolved(job, 1, row, (side * job.groups + group) * STATES + threadIdx.x, s.positions[row]);
  atomicMax(&floor, value.length() - GRID - WHOLE_BITS);
  __syncthreads();
  Long S(Number<2>{value.m, value.e - GRID - floor});
  States &to = side ? job.queries[row * gridDim.y + group] : s.states[s.entryOf(row) * gridDim.y + group];
  to.at[threadIdx.x] = Numbers(WHOLE, takeCell(WHOLE, S)).size, to.floor = floor;
}

// A block has a row and head, and goes back through all keys. A thread takes a key's score and then a channel. Limb l counts 2^(32 l).
__global__ void __launch_bounds__(CHANNELS) scan(const Job *copy, const Kept s) {
  const Job &job = *copy;
  constexpr int BELOW = BUCKET * WINDOWS, SPAN = (BELOW + 64 + 256 + 256) / 32 + 1;
  __shared__ i128 limbs[SPAN][CHANNELS];
  __shared__ i64 scores[CHANNELS];
  __shared__ int powers[CHANNELS];
  __shared__ const Key *keys[CHANNELS];
  const int row = blockIdx.x, head = blockIdx.y, t = threadIdx.x, group = head / job.own, groups = job.heads / job.own;
  const States &C = job.queries[row * groups + group];
  const Key &own = s.keys[s.entryOf(row) * job.heads + head];
  for (auto &limb : limbs) limb[t] = 0;
  for (int last = s.positions[row]; last >= 0; last -= CHANNELS, __syncthreads()) {
    const i64 entry = s.entry(s.seats[row], max(last - t, 0));
    const States &B = s.states[entry * groups + group];
    const Key &key = *(keys[t] = s.keys + entry * job.heads + head);
    const int since = own.jumps - key.jumps;
    i64 score = 0;
    for (int i = 0; i < STATES; i++) score += B.at[i] * C.at[i];
    scores[t] = score & -i64(since < WINDOWS), powers[t] = key.octave + B.floor + BELOW - GRID - BUCKET * min(since, WINDOWS);
    __syncthreads();
    for (int j = 0; j < min(last + 1, CHANNELS); j++) {
      const Number<1> x = fromBf16(keys[j]->x[t]);
      const u32 at = min(x.e + powers[j], 32 * SPAN - 1);
      limbs[at / 32][t] += (i128)(scores[j] * (i32)x.m.w[0]) << at % 32;
    }
  }
  const Factors words = job.words[row * job.heads + head];
  Long y, g;
#pragma unroll 1
  for (int l = 0; l < SPAN; l++) y.add(numberOf<4>(limbs[l][t], 32 * l - BELOW + 3 * GRID + LEAST + QUERY_GRID + C.floor), words.query);
  y.add(numberOf<1>(words.down, DOWN_GRID) * fromBf16(job.skips[head]) * fromBf16(own.x[t]));
  job.z.add(g, row, head * CHANNELS + t);
  const Number<2> gate = valueOf(GATE, takeCell(GATE, g));
  g.low = g.high, g.add(y, (i64)gate.m.w[1] << 32 | gate.m.w[0], gate.e);
  const Cell cell = g.length() > GATED_UNIT + 12 ? takeCell(STORE, g) : Cell{GATED_KEY, int(g.window(GATED_UNIT - 1))};
  job.out[(row * job.groups * job.own + head) * CHANNELS + t] = gatedBf16(cell);
}

}  // namespace

CALL(cached_scan) {
  const Json &b = j["bufs"];
  const ScanShape shape(c);
  const int rows = shape.positions, width = c.buffer(b["gain"]).n;
  auto words = [&](const char *role) { return c.at<u16>(b[role]); };
  auto matrix = [&](const char *role) { return Matrix(c, b[role], width, c.buffer(b[role]).n / width); };
  const int live = ceilDiv(matrix("x").n, shape.own * CHANNELS), heads = live * shape.own;
  const Step clear = [&c, out = words("out"), bytes = 2 * c.buffer(b["out"]).n] { CUDA(cudaMemsetAsync(out, 0, bytes, c.stream)); };
  if (!live) return clear;
  Job job{{c, b, c.config()["scan"]}, width, shape.groups, shape.own, heads, words("in"), {words("x_taps"), words("bc_taps")}, {words("x_bias"), words("bc_bias")},
          words("skip"), c.at<u32>(b["factor"]), words("out"), c.scratch<u16>(TAPS * rows * width), c.scratch<u32>(TAPS * rows),
          c.scratch<Factors>(rows * heads), c.scratch<States>(rows * live)};
  REQUIRE(heads <= 256 && c.config()["scan"]["gated_key"].num() == GATED_KEY);
  const Weights first(c, {matrix("x"), matrix("bc"), matrix("step")}), second(c, {matrix("z")});
  const Product<NORMED> product(c, TAPS * rows, width, std::max(first.n, second.n));
  for (int i = 0; i < 3; i++) job.sums[i] = {product.sums(first, i, job.rows, words("gain")), job.rowFactors};
  job.z = {product.sums(second, 0, job.in, words("gain")), job.factors};
  Seats &seats = c.state<Seats>();
  return [=, &c, &seats, copy = c.constant(&job, 1), gain = words("gain"), inputs = seats.state(c, 2 * KEPT * width), factors = seats.state(c, 4 * KEPT),
          walks = seats.state(c, sizeof(Walk) * heads), keys = seats.cache(c, sizeof(Key) * heads), states = seats.cache(c, sizeof(States) * live)] {
    const Kept s{seats.now, (u16 *)*inputs, (u32 *)*factors, (Walk *)*walks, (Key *)*keys, (States *)*states};
    clear();
    const int used = s.rows;
    if (!used) return;
    gather<<<dim3(rows, TAPS), 256, 0, c.stream>>>(copy, s), keep<<<used, 256, 0, c.stream>>>(copy, s);
    product.prepare(first), product.multiply(first, job.rows, gain, TAPS * rows);
    findDecays<<<used, heads, 0, c.stream>>>(copy, s), walk<<<s.count, heads, 0, c.stream>>>(copy, s);
    convolveValues<<<dim3(used, heads), CHANNELS, 0, c.stream>>>(copy, s), convolveStates<<<dim3(used, live, 2), STATES, 0, c.stream>>>(copy, s);
    product.prepare(second), product.multiply(second, job.in, gain, rows);
    scan<<<dim3(used, heads), CHANNELS, 0, c.stream>>>(copy, s);
  };
}

}  // namespace exact
