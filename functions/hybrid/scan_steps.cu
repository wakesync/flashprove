// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Steps, decays and buckets, for each token and head (scan_model.py).
#include "../exact/codes.cuh"
#include "scan_steps.cuh"

namespace exact {
namespace {

struct alignas(16) State {
  u64 depth;  // at first the decay
  u16 before[WINDOWS], jump;

  DEVICE int age(int k) const { return jump > k ? 0 : (k == jump ? before[0] : k == jump + 1 ? before[1] : before[2]) + 1; }
};

struct Job : Stepping {
  ScanShape s;
  Codes<2> sums;
  Codes<3> margins;
  const u32 *layout;
  int far, seats, ageBits, marks;
  ScanLists lists;
  u32 *high, *low, *places;
  State *states;
  BitTable stepTable, curveTable, stateTable, markTable;
};

// A block takes a token.
__global__ void __launch_bounds__(256) findSteps(const Job *copy) {
  const Job &job = *copy;
  const u32 head = threadIdx.x, i = blockIdx.x * job.s.heads + head, seat = blockIdx.x * job.seats + head;
  if (head >= job.s.heads) {
    for (u32 at = job.s.heads + head; at < job.seats; at += blockDim.x - job.s.heads) job.margins.put(blockIdx.x * job.seats + at, {wordsOf<3>(0), job.margins.site.last, {0, 0}});
    return;
  }
  Long t, above;
  u32 place;
  job.sums.addDistance(t, i, (i64)job.sums.factor(i) * job.octaves, -23);
  const int found = job.find(t, head, place), shift = (place >> 22 & 15) - job.step.places;
  t.add(-i64(place % (1 << 22)), shift), above.add(t, -1), above.add(!!found, shift), above.add(found == job.pieces - 1, job.far), t.add(!found, job.far);
  job.margins.put(seat, job.margins.encode<SIGN>(seat, t)), job.margins.put(seat + job.s.heads, job.margins.encode<SIGN>(seat + job.s.heads, above));
  job.states[i].depth = job.decayAt(job.places[i] = place, head);
}

// A thread goes through one head of a slot.
__global__ void __launch_bounds__(32) walkBuckets(const ScanShape s, State *states, const u32 *layout) {
  const int head = 32 * blockIdx.x + threadIdx.x;
  if (head >= s.heads) return;
  State last = {};
  states += blockIdx.y * s.positions * s.heads + head;
  for (int first = 0; first < s.positions; first += 32, states += 32 * s.heads) {
    u64 decays[32];
    UNROLL for (int i = 0; i < 32; i++) decays[i] = states[i * s.heads].depth;
    if (first / 32 == (layout ? layout[(blockIdx.y * s.positions + first) / 32] : 0)) decays[0] = LOST, last = {.jump = WINDOWS};
    UNROLL for (int i = 0; i < 32; i++) {
      const u64 total = last.depth + decays[i];
      states[i * s.heads] = last = {total % WHOLE_BUCKET, {u16(last.age(0)), u16(last.age(1)), u16(last.age(2))}, u16(total / WHOLE_BUCKET)};
    }
  }
}

// A warp has a head in one span.
__global__ void __launch_bounds__(128) laySteps(const Job job) {
  const u32 lane = threadIdx.x % 32, item = 4 * blockIdx.x + threadIdx.x / 32, head = item % job.s.heads, token = item / job.s.heads * 32 + lane, i = token * job.s.heads + head;
  const State state = job.states[i];
  const u32 place = job.places[i];
  const int depth = state.depth >> (DEPTH - LOG);
  BitWriter s(job.stepTable, item), m(job.curveTable, item), d(job.stateTable, item);
  s.hot(place >> 26, job.step.count - 1), s.hot(place >> 22 & 15, POWERS - 1), s.put(place % (1 << 22), job.step.places);
  const int log = job.log(place, &s), key = log + depth, octave = keyOctave(key);
  s.hot(octave, KEYS - 1), s.end(), m.hot(job.up.pieceOf(key), job.up.count - 1), m.put(job.up.rest(key), job.up.places);
  job.lists.key[i] = job.up.at(key, &m) + (octave << 16), job.lists.down[i] = job.down.at(key, &m);

  const int rated = job.rated(log, head), held = heldOctave(rated);
  m.hot(held + 1 - FAINT, FULL - FAINT + 1), m.put(u8(max(held - (rated >> LOG), 0)), 8), m.put(u8(max((rated >> LOG) - held, 0)), 8);
  m.hot(job.decay.pieceOf(rated), job.decay.count - 1), m.put(job.decay.rest(rated), job.decay.places), job.decay.at(rated, &m), m.end();
  d.put(state.depth % (1 << (DEPTH - LOG)), DEPTH - LOG), d.put(job.query.rest(depth), job.query.places);
  d.hot(job.query.pieceOf(depth), job.query.count - 1), d.hot(depth >> LOG, BUCKET - 1);
  const u32 u = job.queryAt(depth, &d);
  d.put(u, 1 - QUERY_GRID), d.hot(state.jump, JUMPS - 1), job.lists.query[i] = u + (state.jump << 24);
  UNROLL for (int k = 0; k < WINDOWS; k++) d.put(state.before[k], job.ageBits);
  d.end();

  UNROLL for (int k = 0; k < WINDOWS; k++) {
    const u32 first = (state.jump <= k) * (token % job.s.positions) - state.age(k), edge = WINDOWS * item + k;
    job.high[32 * edge + lane] = first / 32, job.low[32 * edge + lane] = first % 32;
    for (int mark = 0; mark < job.marks; mark += 32) {
      const uint2 planes = {turnBits(__funnelshift_lc(0, 1, first / 32 - mark)), mark ? 0 : turnBits(1u << first % 32)};
      if (mark + lane >= job.marks) continue;
      uint2 *to = (uint2 *)job.markTable.at(edge * job.marks + mark + lane);
      if (*to = planes; job.markTable.abreast % 2 && (edge * job.marks + mark + lane + 1) % job.markTable.abreast == 0) to[1] = {};
    }
  }
}

}  // namespace

CALL(scan_steps) {
  const Json &b = j["bufs"], &scan = c.config()["scan"];
  Job job{{c, b, scan}, ScanShape(c), {c, b, "sums", "bare_sums"}, {c, b, "margin_", "scan_margin"}};
  const ScanShape s = job.s;
  const i64 n = (i64)s.tokens() * s.heads, items = n / 32;
  job.far = scan["far"].num();
  job.seats = roundUp(2 * s.heads, 128), job.ageBits = bitLength(s.positions), job.marks = std::max(s.positions / 32, 32);
  REQUIRE(s.heads % 4 == 0 && s.heads < 256 && job.sums.n == n && job.margins.n == (i64)s.tokens() * job.seats);
  if (b.has("layout")) job.layout = c.at<u32>(b["layout"]);
  job.lists = {c, b}, job.high = c.at<u32>(b["high"]), job.low = c.at<u32>(b["low"]), job.places = c.scratch<u32>(n), job.states = c.scratch<State>(n);
  auto read = [](const Curve &x) { return x.count - 1 + x.places + x.width; };
  job.stepTable = {c, b["steps"], items, u32(read(job.step) + POWERS - 1 + KEYS - 1)};
  job.curveTable = {c, b["curves"], items, u32(read(job.up) + job.down.width + FULL - FAINT + 17 + read(job.decay))};
  job.stateTable = {c, b["state"], items, u32(DEPTH - LOG + BUCKET - 1 + read(job.query) - QUERY_GRID + JUMPS + WINDOWS * job.ageBits)};
  job.markTable = {c, b["marks"], items * WINDOWS * job.marks, 2};
  return [=, &c, copy = c.constant(&job, 1)] {
    job.margins.clear(c);
    findSteps<<<s.tokens(), s.heads / 32 * 32 + 32, 0, c.stream>>>(copy);
    walkBuckets<<<dim3(ceilDiv(s.heads, 32), s.slots), 32, 0, c.stream>>>(s, job.states, job.layout);
    laySteps<<<items / 4, 128, 0, c.stream>>>(job);
  };
}

}  // namespace exact
