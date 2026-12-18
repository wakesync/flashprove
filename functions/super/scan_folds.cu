// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The folds that the scan's proof needs (scan.py).
#include <array>
#include <numeric>

#include "scan.cuh"

namespace super {
namespace {

// A part's public weights, by token and head or by token and group.
struct Part {
  const Fe *p;
  bool byHead;
};

template <int FINE> struct Words {
  using Weight = Weighing<FINE>;
  const Weight *weights;

  Words(Card &c, const Json &b) : weights(c.at<Weight>(b["steps"])) {}
};

std::vector<Part> parts(Card &c, const Json &b) {
  std::vector<Part> all;
  const i64 words = Shape(c).words();
  REQUIRE(!b.has("part10"));
  for (std::string role = "part0"; b.has(role); role.back()++) {
    for (i64 n = c.buffer(b[role]).n, at = 0; at < n; at += words) all.push_back({c.at<Fe>(b[role]) + at, n >= words});
  }
  return all;
}

DEVICE Fe scaled(Fe a, u32 b) {
  const u128 low = (u128)a.lo * b, high = (u128)a.hi * b + (u64)(low >> 64);
  return reduceShort(high << 64 | (u64)low, high >> 64);
}

// Word k counts 2^(32 k).
DEVICE Fe joined(const i64 (&words)[4]) {
  const i128 low = words[0] + ((i128)words[1] << 32), high = words[2] + ((i128)words[3] << 32);
  return fromSigned(low + (high >> 64) * (i64)WRAP) + Fe{0, (u64)high};
}

// ---- Each head's channels, folded. A warp has one part of a head in one text, and a thread a token of each span.

__global__ void __launch_bounds__(256, 2) channelsKernel(Shape s, int parts, Digits<23> x, const Fe *weights, Fe *out) {
  __shared__ __align__(16) u32 bytes[8][CHANNELS / 4][16];  // byte k of four weights
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, part = (blockIdx.x * 8 + warp) % parts, head = (blockIdx.x * 8 + warp) / parts % s.heads;
  const int members = s.heads / s.groups, own = s.far.chunks ? part * members + head % members : part * s.heads + head;
  for (int i = lane; i < 16 * CHANNELS; i += 32) ((u8 *)&bytes[warp][i / 64][i % 16])[i / 16 % 4] = ((const u8 *)(weights + own * CHANNELS))[i];
  __syncthreads();
  for (int token = 32 * blockIdx.y + lane; token < s.texts * s.positions; token += 32 * gridDim.y) {
    uint4 given[3][CHANNELS / 16];
    UNROLL for (int i = 0; i < 12; i++) given[i % 3][i / 3] = __ldg((const uint4 *)(x.p + i % 3 * x.n + ((i64)token * s.heads + head) * CHANNELS) + i / 3);
    i32 sums[18] = {};
    asm volatile("" ::: "memory");  // keeps the weights out of the registers
    UNROLL for (int q = 0; q < CHANNELS / 4; q++)
      UNROLL for (int k = 0; k < 16; k++)
        UNROLL for (int d = 0; d < 3; d++) asm("dp4a.s32.u32 %0, %1, %2, %0;" : "+r"(sums[k + d]) : "r"(((u32 *)given[d])[q]), "r"(bytes[warp][q][k]));
    i64 words[4] = {};
    UNROLL for (int k = 0; k < 18; k++) words[min(k / 4, 3)] += (i64)sums[k] << (8 * k - 32 * min(k / 4, 3));
    out[part * s.words() + s.word(token, head)] = joined(words);
  }
}

// ---- The states of folded channels, weighed and added over a group's heads
// An element is four signed words, and a state their four sums.

constexpr int GROUP = 16, OWN = 2, TEAMS = GROUP / OWN;
static_assert(LONGEST * (STATE_LENGTH + 6) < 1 << 21);

// Leaves the words of near x and of far x, so far apart.
DEVICE void stage(Fe x, auto w, double2 *out, int apart) {
  constexpr u64 HALVES = 0x8000000080000000;
  const u128 near = wide(scaled(x, w.near()) + Fe{HALVES, HALVES}), far = wide(scaled(x, w.far()) + Fe{HALVES, HALVES});
  UNROLL for (int k = 0; k < 4; k++) out[k * apart] = {tiny(near >> 32 * k) - tiny(1u << 31), tiny(far >> 32 * k) - tiny(1u << 31)};
}

// After LONGEST tokens a state's words pass on what they have above 32 bits, so that as many more tokens fit.
DEVICE void carried(double *state) {
  i64 v[4], carry = 0;
  UNROLL for (int k = 0; k < 4; k++) {
    v[k] = bits(state[k]) - bits(ZERO) + carry;
    carry = (v[k] + (1ll << 31)) >> 32, v[k] -= carry << 32;
  }
  v[0] += carry * (i32)WRAP, v[1] += carry * (i64)((WRAP + 1) >> 32);
  UNROLL for (int k = 0; k < 4; k++) state[k] = __longlong_as_double(v[k] + bits(ZERO));
}

// Far requests go in runs of tokens, side by side. A first pass finds what each run adds to the states, and how far it jumps.
// These then give way to the states at its start.
struct Runs {
  int tokens;
  double *states;  // on (run, group, block of heads, now or later, word, thread)
  u32 *jumps;      // on (run, group, block of heads, 16 words, thread)

  static DEVICE u32 block() { return (blockIdx.z * gridDim.y + blockIdx.y) * gridDim.x + blockIdx.x; }
  template <int N> DEVICE void load(double *now, double *later) const {
    UNROLL for (int i = 0; i < 2 * N; i++) (i < N ? now : later)[i % N] = states[(block() * 2 * N + i) * blockDim.x + threadIdx.x];
  }
  template <int N> DEVICE void store(double *now, double *later, const u32 *jumped) const {
    UNROLL for (int i = 0; i < N; i += 4) carried(now + i), carried(later + i);
    UNROLL for (int i = 0; i < 2 * N; i++) states[(block() * 2 * N + i) * blockDim.x + threadIdx.x] = (i < N ? now : later)[i % N];
    UNROLL for (int i = 0; i < N / 16; i++) jumps[(block() * N / 16 + i) * blockDim.x + threadIdx.x] = jumped[i];
  }
};

// A block has one element of a unit's states, for each thread of the passes.
__global__ void startsKernel(Shape s, Runs r, int blocks, int words) {
  const int element = blockIdx.x % (words / 4), block = blockIdx.x / (words / 4);
  double now[4] = {ZERO, ZERO, ZERO, ZERO}, later[4] = {ZERO, ZERO, ZERO, ZERO};
  for (int position = 0; position < s.length(); position += r.tokens) {
    const int2 place = s.place(blockIdx.y, position);
    const u32 own = (place.x / r.tokens * s.groups + place.y) * blocks + block, jumped = r.jumps[(own * words / 16 + element / 4) * blockDim.x + threadIdx.x];
    UNROLL for (int k = 0; k < 4; k++) {
      double &a = r.states[(own * 2 * words + 4 * element + k) * blockDim.x + threadIdx.x], &b = (&a)[words * blockDim.x];
      const double first = a, second = b;
      a = now[k], b = later[k];
      now[k] = __longlong_as_double(bits(first) + bits(jumped == 0 ? now[k] : jumped == 1 ? later[k] : ZERO) - bits(ZERO));
      later[k] = __longlong_as_double(bits(second) + bits(jumped == 0 ? later[k] : ZERO) - bits(ZERO));
    }
    carried(now), carried(later);
  }
}

struct Staged {
  double2 weighed[GROUP][4][32], b[32][2][32];
  ulonglong2 partial[4][TEAMS][4][2][33];  // of two pairs of tokens
};

// For weights by group. A block has a group of one run, a warp two heads, and a thread four states.
template <bool FIRST, int FINE> __global__ void __launch_bounds__(32 * TEAMS) statesKernel(Shape s, Runs r, Words<FINE> w, const Fe *part, const Fe *x, Digits<15> bc, bool add, Fe *out) {
  extern __shared__ Staged staged[];
  const int team = threadIdx.x / 32, lane = threadIdx.x % 32, group = blockIdx.x, heads = s.heads / s.groups;
  double now[OWN][16], later[OWN][16];
  UNROLL for (int i = 0; i < 16 * OWN; i++) now[i / 16][i % 16] = later[i / 16][i % 16] = ZERO;
  if (!FIRST && r.states) r.load<16 * OWN>(now[0], later[0]);
  u32 jumped[OWN] = {};

  for (int first = blockIdx.y * r.tokens; first < (blockIdx.y + 1) * r.tokens; first += 32) {
    if (first % s.positions % LONGEST == 0) {
      UNROLL for (int i = 0; i < 16 * OWN; i += 4) carried(now[i / 16] + i % 16), carried(later[i / 16] + i % 16);
    }
    u32 ones[OWN], twos[OWN];
    i32 v[4][4];
    UNROLL for (int t = 0; t < 4; t++) bc.load(s.state(first + 4 * team + t, group) + 4 * lane, v[t]);
    UNROLL for (int h = 0; h < OWN; h++) {
      const int head = OWN * team + h, at = s.word(first + lane, group * heads + min(head, heads - 1));
      const Weighing<FINE> weight{w.weights[at].note * (head < heads)};
      stage(x[at], weight, &staged->weighed[head][0][lane], 32);
      ones[h] = __ballot_sync(~0u, weight.jump() == 1), twos[h] = __ballot_sync(~0u, weight.jump() == 2);
      jumped[h] += __popc(ones[h]) + 2 * __popc(twos[h]);
    }
    UNROLL for (int i = 0; i < 8; i++) staged->b[4 * team + i / 2][i % 2][lane] = {toDouble(v[i / 2][i % 2 * 2]), toDouble(v[i / 2][i % 2 * 2 + 1])};
    __syncthreads();

#pragma unroll 1
    for (int pair = 0; pair < 32; pair += 2) {
      const int token = first + pair + threadIdx.x / STATES, n = threadIdx.x % STATES;
      Fe &result = out[s.state(token, group) / 2 + n];
      const Fe factor = part[s.groupWord(token, group)], old = add && !FIRST ? result : Fe{};
      UNROLL for (int second = 0; second < 2; second++) {
        const u32 t = pair + second;
        const double2 low = staged->b[t][0][lane], high = staged->b[t][1][lane];
        const double b[4] = {low.x, low.y, high.x, high.y};
        double2 weighed[OWN][4];
        UNROLL for (int i = 0; i < 4 * OWN; i++) weighed[i / 4][i % 4] = staged->weighed[OWN * team + i / 4][i % 4][t];
        UNROLL for (int h = 0; h < OWN; h++) {
          byJump((ones[h] >> t & 1) + 2 * (twos[h] >> t & 1),
                 [&](int jump) { UNROLL for (int i = 0; i < 16; i++) update(now[h][i], later[h][i], jump, b[i / 4], weighed[h][i % 4]); });
        }
        auto both = [&](int i) { return bits(now[0][i]) + bits(now[1][i]); };
        UNROLL for (int i = 0; i < 8 && !FIRST; i++) staged->partial[t % 4][team][i / 2][i % 2][lane] = {both(2 * i), both(2 * i + 1)};
      }
      if (FIRST) continue;
      __syncthreads();
      i64 words[4];
      UNROLL for (int k = 0; k < 4; k++) words[k] = -GROUP * bits(ZERO);
      UNROLL for (int i = 0; i < 2 * TEAMS; i++) {
        const ulonglong2 two = staged->partial[token % 4][i / 2][n % 4][i % 2][n / 4];
        words[i % 2 * 2] += two.x, words[i % 2 * 2 + 1] += two.y;
      }
      result = mulAdd(joined(words), factor, old);
    }
    if (FIRST) __syncthreads();
  }
  if (FIRST) r.store<16 * OWN>(now[0], later[0], jumped);
}

// Each failed try means that another of the group's heads has had its turn.
DEVICE void addShared(Fe *to, Fe a) {
  Fe seen = atomicCAS(to, Fe{}, Fe{});
  for (int i = 0; i <= 2 * GROUP; i++) {
    const Fe found = atomicCAS(to, seen, seen + a);
    if (found == seen) return;
    seen = found;
  }
}

// For weights by head, which belong to drawn places, so that most are 0. A warp has N parts of one head, and a thread four states.
template <int N, bool FIRST, int FINE> __global__ void __launch_bounds__(128, 3) drawnStatesKernel(Shape s, Runs r, Words<FINE> w, std::array<Part, N> parts, const Fe *x, Digits<15> bc, Fe *out) {
  __shared__ double2 weighed[4][4 * N][32], bs[32][2][32];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, group = blockIdx.y, heads = s.heads / s.groups, h = 4 * blockIdx.x + warp;
  double now[16 * N], later[16 * N];
  UNROLL for (int i = 0; i < 16 * N; i++) now[i] = later[i] = ZERO;
  if (!FIRST && r.states) r.load<16 * N>(now, later);
  u32 jumped = 0;

  for (int first = blockIdx.z * r.tokens; first < (blockIdx.z + 1) * r.tokens; first += 32) {
    if (first % s.positions % LONGEST == 0) {
      UNROLL for (int i = 0; i < 16 * N; i += 4) carried(now + i), carried(later + i);
    }
    const int at = s.word(first, group * heads + min(h, heads - 1));
    const auto weight = w.weights[at + lane];
    const u32 ones = __ballot_sync(~0u, weight.jump() == 1), twos = __ballot_sync(~0u, weight.jump() == 2);
    jumped += __popc(ones) + 2 * __popc(twos);
    u32 drawn[N];
    UNROLL for (int p = 0; p < N; p++) {
      stage(x[p * s.words() + at + lane], weight, &weighed[warp][4 * p][lane], 32);
      drawn[p] = __ballot_sync(~0u, (parts[p].p[at + lane] != Fe{}) & (h < heads));
    }
    UNROLL for (int t = warp; t < warp + 32; t += 4) {
      i32 v[4];
      bc.load(s.state(first + t, group) + 4 * lane, v);
      UNROLL for (int k = 0; k < 2; k++) bs[t][k][lane] = {toDouble(v[2 * k]), toDouble(v[2 * k + 1])};
    }
    __syncthreads();

#pragma unroll 1
    for (int t = 0; t < 32; t++) {
      byJump((ones >> t & 1) + 2 * (twos >> t & 1), [&](int jump) {
        const double2 low = bs[t][0][lane], high = bs[t][1][lane];
        const double b[4] = {low.x, low.y, high.x, high.y};
        UNROLL for (int k = 0; k < 4 * N; k++) {
          const double2 v = weighed[warp][k][t];
          UNROLL for (int n = 0; n < 4; n++) update(now[4 * N * n + k], later[4 * N * n + k], jump, b[n], v);
        }
      });
      UNROLL for (int p = 0; p < N && !FIRST; p++) {
        if (~drawn[p] >> t & 1) continue;
        const Fe factor = parts[p].p[at + t];
        UNROLL for (int n = 0; n < 4; n++) {
          i64 words[4];
          UNROLL for (int k = 0; k < 4; k++) words[k] = bits(now[4 * (N * n + p) + k]) - bits(ZERO);
          addShared(out + s.state(first + t, group) / 2 + 4 * lane + n, joined(words) * factor);
        }
      }
    }
    __syncthreads();
  }
  const u32 each[2] = {jumped, jumped};
  if (FIRST) r.store<16 * N>(now, later, each);
}

// ---- For each token, the weights of the later ones in its bucket, and of those in the next bucket
// A block has one head of a unit. With WEIGHED the two are added under the token's own weights.

template <bool WEIGHED, bool FAR, int FINE> __global__ void __launch_bounds__(LONGEST) reachKernel(Shape s, Words<FINE> w, Part part, const Fe *groups, Fe *room, Fe *out) {
  extern __shared__ Fe shared[];
  __shared__ Fe spans[32];  // the totals of each span in a turn
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, turn = blockDim.x, length = s.length();
  Fe *onward = FAR ? room + (blockIdx.y * gridDim.x + blockIdx.x) * (length + 1) : shared;  // the totals from each token on
  // A bit for each token whose jump isn't 0, and is 1; the next span with a start.
  u32 *starts = (u32 *)(shared + (FAR ? 0 : length + 1)), *kept = starts + length / 32 + 1, *coming = kept + length / 32 + 1;
  auto word = [&](int2 place) { return s.word(place.x, place.y * gridDim.x + blockIdx.x); };
  auto fromLaneOn = [&](Fe a) {
    UNROLL for (int step = 1; step < 32; step *= 2) {
      const Fe other{__shfl_down_sync(~0u, a.lo, step), __shfl_down_sync(~0u, a.hi, step)};
      a += lane + step < 32 ? other : Fe{};
    }
    return a;
  };
  if (threadIdx.x == 0) onward[length] = {}, starts[length / 32] = 1, kept[length / 32] = 0;
  for (int end = length; end > 0; end -= turn) {
    const int position = end - turn + threadIdx.x;
    const int2 place = s.place(blockIdx.y, position);
    const int at = word(place), byGroup = s.groupWord(place.x, place.y);
    const u32 jump = w.weights[at].jump();
    const Fe own = fromLaneOn(part.p[part.byHead ? at : byGroup] * groups[byGroup]);
    const u32 jumps = __ballot_sync(~0u, jump), ones = __ballot_sync(~0u, jump == 1);
    if (lane == 0) spans[warp] = own, starts[position / 32] = jumps, kept[position / 32] = ones;
    __syncthreads();
    if (warp == 0) {
      const Fe later = fromLaneOn(32 * (lane + 1) < turn ? spans[min(lane + 1, 31)] : Fe{}) + onward[end];
      __syncwarp(), spans[lane] = later;
    }
    __syncthreads();
    onward[position] = own + spans[warp];
    __syncthreads();
  }
  for (int end = length / 32, next = end; warp == 0 && end > 0; end -= 32) {
    const int span = end - 32 + lane;
    const u32 found = __ballot_sync(~0u, span >= 0 && starts[max(span, 0)]), after = found & ~1u << lane;
    if (span >= 0) coming[span] = after ? end - 33 + __ffs(after) : next;
    next = found ? end - 33 + __ffs(found) : next;
  }
  __syncthreads();

  auto nextStart = [&](int position) {
    const u32 rest = starts[position / 32] & ~1u << position % 32, span = rest ? position / 32 : coming[position / 32];
    return 32 * span + __ffs(rest ? rest : starts[span]) - 1;
  };
  for (int position = threadIdx.x; position < length; position += turn) {
    const int at = word(s.place(blockIdx.y, position));
    const int end = nextStart(position), further = nextStart(kept[end / 32] >> end % 32 & 1 ? end : position);
    const Fe near = onward[position] - onward[end], far = onward[end] - onward[further];
    if constexpr (WEIGHED) {
      const auto weight = w.weights[at];
      out[at] = scaled(near, weight.near()) + scaled(far, weight.far());
    } else {
      out[2 * at - lane] = near, out[2 * at - lane + 32] = far;
    }
  }
}

template <bool WEIGHED, int FINE> Step reach(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const Shape s(c, j);
  const int length = s.length(), members = s.heads / s.groups, turn = 32 * std::gcd(length / 32, length > LONGEST ? 32 : 0);
  const int bytes = (s.far.chunks ? 0 : length + 1) * sizeof(Fe) + 12 * (length / 32 + 1);
  const auto kernel = s.far.chunks ? reachKernel<WEIGHED, true, FINE> : reachKernel<WEIGHED, (FINE > 0), FINE>;
  REQUIRE(s.far.chunks || !FINE);
  Fe *room = s.far.chunks ? c.scratch<Fe>(members * s.units() * (length + 1)) : nullptr;
  CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes));
  return [=, &c, w = Words<FINE>(c, b), all = parts(c, b), groups = c.at<Fe>(b["groups"]), out = c.at<Fe>(b["out"])] {
    for (size_t i = 0; i < all.size(); i++) {
      kernel<<<dim3(members, s.units()), turn, bytes, c.stream>>>(s, w, all[i], groups, room, out + i * s.words());
    }
  };
}

__global__ void skippedKernel(Shape s, Part part, const i64 *skip, Fe *out) {
  const int at = blockIdx.x * 256 + threadIdx.x;
  if (at < s.words()) out[at] = fromSigned(skip[at]) * part.p[part.byHead ? at : at / 32 / (s.heads / s.groups) * 32 + at % 32];
}

__global__ void seenKernel(Shape s, const u32 *top, const u32 *upper, const u32 *high, const u32 *low, const Fe *past, const Fe *before, Fe *out) {
  const int at = blockIdx.x * 256 + threadIdx.x, twice = 2 * at - at % 32;
  if (at >= s.words()) return;
  const int token = at / 32 / s.heads * 32 + at % 32, group = at / 32 % s.heads / (s.heads / s.groups), tokens = s.texts * s.positions;
  auto edge = [&](int i) { return (top ? s.positions * top[i] : 0) + (upper ? min(s.positions, 1024) * upper[i] : 0) + 32 * high[i] + low[i]; };
  out[at] = past[top ? group * tokens + token : token % s.positions] + before[edge(twice)] + before[(top ? s.groups * tokens : s.positions) + edge(twice + 32)];
}

}  // namespace

CALL(super_skipped) {
  const Json &b = j["bufs"];
  return [&c, s = Shape(c), all = parts(c, b), skip = c.at<i64>(b["skips"]), out = c.at<Fe>(b["out"])] {
    for (size_t i = 0; i < all.size(); i++) skippedKernel<<<ceilDiv(s.words(), 256), 256, 0, c.stream>>>(s, all[i], skip, out + i * s.words());
  };
}

CALL(super_channels) {
  const Json &b = j["bufs"];
  const Shape s(c, j);
  const int parts = c.buffer(b["out"]).n / s.words();
  return [=, &c, x = Digits<23>(c, b["x"]), weights = c.at<Fe>(b["weights"]), out = c.at<Fe>(b["out"])] {
    channelsKernel<<<dim3(ceilDiv(parts * s.heads, 8), c.sms), 256, 0, c.stream>>>(s, parts, x, weights, out);
  };
}

template <int FINE> static Step states(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const Shape s(c, j);
  const int tokens = s.far.chunks ? std::clamp(s.positions / 8, 32, LONGEST) : s.positions, runs = s.texts * s.positions / tokens;
  const dim3 byGroups(s.groups, runs), byHeads(ceilDiv(s.heads / s.groups, 4), s.groups, runs);
  const int threads = s.far.chunks ? 128 * std::max(byHeads.x, 2u) * s.groups * runs : 0;
  const Runs r{tokens, threads ? c.scratch<double>(64 * threads) : nullptr, threads ? c.scratch<u32>(2 * threads) : nullptr};
  REQUIRE(s.heads <= GROUP * s.groups && tokens % 32 == 0 && s.positions % tokens == 0);
  for (auto kernel : {statesKernel<false, FINE>, statesKernel<true, FINE>}) CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Staged)));
  return [=, &c, w = Words<FINE>(c, b), all = parts(c, b), x = c.at<Fe>(b["x"]), bc = Digits<15>(c, b["bc"]), out = c.at<Fe>(b["out"])] {
    if (all[0].byHead) CUDA(cudaMemsetAsync(out, 0, bc.n / 2 * sizeof(Fe), c.stream));
    auto inRuns = [&](auto first, auto second, dim3 blocks, int threads, int bytes, int words, auto... args) {
      if (r.states) {
        const int each = blocks.x * blocks.y * blocks.z / s.groups / runs;
        first<<<blocks, threads, bytes, c.stream>>>(s, r, w, args...);
        startsKernel<<<dim3(each * words / 4, s.units()), threads, 0, c.stream>>>(s, r, each, words);
      }
      second<<<blocks, threads, bytes, c.stream>>>(s, r, w, args...);
    };
    for (size_t i = 0; i < all.size(); i++) {
      const Fe *own = x + i * s.words();
      if (!all[i].byHead) {
        inRuns(statesKernel<true, FINE>, statesKernel<false, FINE>, byGroups, 32 * TEAMS, sizeof(Staged), 16 * OWN, all[i].p, own, bc, i > 0, out);
      } else if (i + 1 < all.size() && all[i + 1].byHead) {
        inRuns(drawnStatesKernel<2, true, FINE>, drawnStatesKernel<2, false, FINE>, byHeads, 128, 0, 32, std::array{all[i], all[i + 1]}, own, bc, out), i++;
      } else {
        inRuns(drawnStatesKernel<1, true, FINE>, drawnStatesKernel<1, false, FINE>, byHeads, 128, 0, 16, std::array{all[i]}, own, bc, out);
      }
    }
  };
}

CALL(super_states) {
  return byScan(j, [&](auto fine) { return states<fine>(c, j); });
}
CALL(super_keys) {
  return byScan(j, [&](auto fine) { return reach<true, fine>(c, j); });
}
CALL(super_reach) {
  return byScan(j, [&](auto fine) { return reach<false, fine>(c, j); });
}

CALL(super_seen) {
  const Json &b = j["bufs"];
  auto list = [&](const char *role) { return b.has(role) ? c.at<u32>(b[role]) : nullptr; };
  return [&c, s = Shape(c), top = list("top"), upper = list("upper"), high = list("high"), low = list("low"), past = c.at<Fe>(b["past"]),
          before = c.at<Fe>(b["before"]), out = c.at<Fe>(b["out"])] {
    seenKernel<<<ceilDiv(s.words(), 256), 256, 0, c.stream>>>(s, top, upper, high, low, past, before, out);
  };
}

}  // namespace super
