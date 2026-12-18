// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The folds that the scan's proof needs (scan_folds.py), after ../super/scan_folds.cu.
// A recurrence keeps one sum for the bucket at hand, and one for each later bucket that its keys still reach.
#define MOD_Q
#include "scan.cuh"

namespace exact {
using ::operator+, ::operator*, ::operator-;
namespace {

constexpr int ODD = 1 << 13, OWN = 4, TEAMS = 4;

__global__ void __launch_bounds__(64) invert(Fe *out) { out[64 * blockIdx.x + threadIdx.x] = inverse(Fe(128 * blockIdx.x + 2 * threadIdx.x + 1)); }

__global__ void __launch_bounds__(128) divide(ScanShape s, ScanLists lists, const Fe *inverses, const Fe *in, Fe *out) {
  const u32 at = 128 * blockIdx.x + threadIdx.x, head = at / 32 % s.heads, token = at / 32 / s.heads * 32 + at % 32;
  const u32 u = lists.query[token * s.heads + head] % (1 << 24), zeros = __ffs(u) - 1;
  out[at] = in[at] * inverses[(u >> zeros) % ODD / 2] * twoTo(133 - QUERY_GRID - int(zeros + lists.floor[s.side(token, head / s.own, 1)]));
}

// The same work for every jump, in code of its own. The empty asm keeps the cases apart.
DEVICE void byJump(int jump, auto step) {
  auto apart = [&](int jump) {
    asm volatile("// %0" ::"r"(jump) : "memory");
    step(jump);
    asm volatile("// %0" ::"r"(jump) : "memory");
  };
  static_assert(WINDOWS == 3);
  jump == 0 ? apart(0) : jump == 1 ? apart(1) : jump == 2 ? apart(2) : apart(3);
}

// A key's weights, in signed words.
struct Weighed {
  int4 at[WINDOWS];
};

__global__ void __launch_bounds__(128) weighKeys(ScanShape s, ScanLists lists, const Fe *x, const Fe *weights, Weighed *out) {
  constexpr u128 HALVES = ~u128(0) / ~0u << 31;
  const u32 at = 128 * blockIdx.x + threadIdx.x, head = at / 32 % s.heads, token = at / 32 / s.heads * 32 + at % 32;
  const int e = (lists.key[token * s.heads + head] >> 16) + lists.floor[s.side(token, head / s.own, 0)];
  const Fe a = x[at] * weights[head % s.own];
  UNROLL for (int w = 0; w < WINDOWS; w++) {
    const u128 words = (wide(a * twoTo(e + LEAST - 133 - BUCKET * w)) + HALVES) ^ HALVES;
    out[at].at[w] = {i32(words), i32(words >> 32), i32(words >> 64), i32(words >> 96)};
  }
}

// Word k counts 2^(32 k).
DEVICE Fe joined(const i64 (&w)[4]) {
  const i128 low = w[0] + ((i128)w[1] << 32), high = w[2] + ((i128)w[3] << 32) + (low >> 64);
  return reduceSigned((u128)high << 64 | (u64)low, high >> 64);
}

// A block has 32 states of a group in one slot, a warp four heads, and a thread one state.
__global__ void __launch_bounds__(32 * TEAMS) addStates(ScanShape s, ScanLists lists, const Weighed *weighed, Wholes bc, Fe *out) {
  __shared__ Weighed keys[OWN * TEAMS][32];
  __shared__ int b[32][32];
  __shared__ longlong2 partial[TEAMS][TEAMS][2][32];
  const int team = threadIdx.x / 32, lane = threadIdx.x % 32, group = blockIdx.y, state = 32 * blockIdx.x + lane;
  i64 sums[OWN][WINDOWS][4] = {};
  for (u32 first = blockIdx.z * s.positions; first < (blockIdx.z + 1) * s.positions; first += 32) {
    u32 odd[OWN], upper[OWN];
    UNROLL for (int h = 0; h < OWN; h++) {
      const int member = OWN * team + h, head = group * s.own + min(member, s.own - 1), jump = lists.jump((first + lane) * s.heads + head);
      const int4 *from = weighed[s.word(first, head)].at;
      UNROLL for (int w = 0; w < WINDOWS; w++) keys[member]->at[32 * w + lane] = member < s.own ? __ldg(from + 32 * w + lane) : int4{};
      odd[h] = __ballot_sync(~0u, jump & 1), upper[h] = __ballot_sync(~0u, jump & 2);
    }
    UNROLL for (int t = team; t < 32; t += TEAMS) b[t][lane] = bc[s.side(first + t, group, 0) * STATES + state];
    __syncthreads();

#pragma unroll 1
    for (int t = 0; t < 32; t++) {
      const int own = b[t][lane];
      UNROLL for (int h = 0; h < OWN; h++) {
        const Weighed key = keys[OWN * team + h][t];
        byJump((odd[h] >> t & 1) + 2 * (upper[h] >> t & 1), [&](int jump) {
          UNROLL for (int i = 0; i < 4 * WINDOWS; i++) sums[h][i / 4][i % 4] = (i / 4 + jump < WINDOWS ? sums[h][(i / 4 + jump) % WINDOWS][i % 4] : 0) + (i64)(&key.at[i / 4].x)[i % 4] * own;
        });
      }
      auto all = [&](int k) { return sums[0][0][k] + sums[1][0][k] + sums[2][0][k] + sums[3][0][k]; };
      UNROLL for (int k = 0; k < 2; k++) partial[t % TEAMS][team][k][lane] = {all(2 * k), all(2 * k + 1)};
      if (t % TEAMS < TEAMS - 1) continue;
      __syncthreads();
      i64 words[4] = {};
      UNROLL for (int i = 0; i < 2 * TEAMS; i++) {
        const longlong2 two = partial[team][i / 2][i % 2][lane];
        words[i % 2 * 2] += two.x, words[i % 2 * 2 + 1] += two.y;
      }
      out[((first + t + team + 1 - TEAMS) * s.groups + group) * STATES + state] = joined(words);
      __syncthreads();
    }
  }
}

__global__ void __launch_bounds__(32) weighQueries(const Fe *weights, Fe *out) {
  const u32 i = 32 * blockIdx.x + threadIdx.x;
  UNROLL for (int w = 0; w < WINDOWS; w++) out[WINDOWS * i + w] = weights[i] * twoTo(-BUCKET * w);
}

// A thread goes back through one head of a slot.
__global__ void __launch_bounds__(32) addReach(ScanShape s, ScanLists lists, const Fe *__restrict__ weights, Fe *__restrict__ out) {
  const int head = 32 * blockIdx.x + threadIdx.x;
  if (head >= s.heads) return;
  Fe sums[WINDOWS] = {};
  for (int end = s.positions; end; end -= 16) {
    const u32 last = blockIdx.y * s.positions + end - 1;
    u32 jumps = 0;
    UNROLL for (int i = 0; i < 16; i++) jumps |= lists.jump((last - i) * s.heads + head) << 2 * i;
    UNROLL for (int i = 0; i < 16; i++, jumps /= 4) {
      UNROLL for (int w = 0; w < WINDOWS; w++) sums[w] += weights[WINDOWS * (end - 1 - i) + w];
      out[s.word(last - i, head)] = sums[0];
      UNROLL for (int by = 1; by < 3; by++) {
        UNROLL for (int w = 0; w < WINDOWS; w++) sums[w] = !(jumps & by) ? sums[w] : w + by < WINDOWS ? sums[(w + by) % WINDOWS] : Fe{};
      }
    }
  }
}

}  // namespace

CALL(scan_divided) {
  const Json &b = j["bufs"];
  const ScanShape s(c);
  return [=, &c, lists = ScanLists(c, b), inverses = c.scratch<Fe>(ODD / 2), in = c.at<Fe>(b["in"]), out = c.at<Fe>(b["out"])] {
    invert<<<ODD / 128, 64, 0, c.stream>>>(inverses);
    divide<<<s.tokens() * s.heads / 128, 128, 0, c.stream>>>(s, lists, inverses, in, out);
  };
}

CALL(scan_states) {
  const Json &b = j["bufs"];
  const ScanShape s(c);
  const int live = s.groups - c.attached<IdleGroups>(b["bc"]).count;
  const i64 n = (i64)s.tokens() * s.groups * STATES;
  REQUIRE(s.own <= OWN * TEAMS && s.positions <= 8192 && s.heads % 4 == 0 && c.buffer(b["out"]).n == n && c.buffer(b["bc"]).n == 2 * n);
  return [=, &c, lists = ScanLists(c, b), weighed = c.scratch<Weighed>(s.tokens() * s.heads), x = c.at<Fe>(b["x"]), weights = c.at<Fe>(b["weights"]),
          bc = Wholes(c, b["bc"]), out = c.at<Fe>(b["out"])] {
    if (live < s.groups) CUDA(cudaMemsetAsync(out, 0, n * sizeof(Fe), c.stream));
    if (!live) return;
    weighKeys<<<s.tokens() * s.heads / 128, 128, 0, c.stream>>>(s, lists, x, weights, weighed);
    addStates<<<dim3(STATES / 32, live, s.slots), 32 * TEAMS, 0, c.stream>>>(s, lists, weighed, bc, out);
  };
}

CALL(scan_reach) {
  const Json &b = j["bufs"];
  const ScanShape s(c);
  return [=, &c, lists = ScanLists(c, b), scaled = c.scratch<Fe>(WINDOWS * s.positions), weights = c.at<Fe>(b["weights"]), out = c.at<Fe>(b["out"])] {
    weighQueries<<<s.positions / 32, 32, 0, c.stream>>>(weights, scaled);
    addReach<<<dim3(ceilDiv(s.heads, 32), s.slots), 32, 0, c.stream>>>(s, lists, scaled, out);
  };
}

}  // namespace exact
