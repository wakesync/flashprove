// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls far_reach, far_codes, far_lay and far_values (CALLS.md). In the middle two a thread has a run of 32 entries, as planes.
//
#include "looks.cuh"
#include "padding.h"
#include "refusal.cuh"
#include "tasks.h"
#include "total.h"

namespace far {
namespace {

constexpr int REACH = 126, REACH_UNIT = 48, LIFT_ZERO = 99, CODE_BITS = 20, CODE_PLANES = 75;

struct Side {
  bool keys;

  HD int rankOfZero(int lift) const { return keys ? -lift : lift - 113 - LIFT_ZERO; }  // of X = 0
  HD int floor() const { return keys ? 18 : 12; }
};

// ---- Reach. A block has a run of 32 rows, and a warp four of these.

struct Reach {
  u32 slots, positions, heads, sources, allSlots, card, rowsAbreast, keysAbreast;
  const uint2 *q, *k;
  const u32 *tops;
  Requests layout;
  const u16 *hot, *far;
  u32 *rows, *keys, *copies, *qLifts, *kLifts;
  u32 *largest;  // X, by slot and source
  unsigned long long *longest, *squares;
  Peers<u32> allLargest;
  Peers<unsigned long long> allLongest;
  Refusal refuse;
  int reach;

  DEVICE u32 slotOf(u32 run, u32 width) const { return run / width * 32 / positions; }
  template <class T> DEVICE T ofRequest(const Peers<T> &all, u32 slot, u32 source) const {
    T most = 0;
    for (u32 s = threadIdx.x % 32; s < allSlots; s += 32)
      if (layout.request(s) == layout.request(card * slots + slot)) most = max(most, all.p[s / slots][s % slots * sources + source]);
    for (int mask = 16; mask; mask /= 2) most = max(most, __shfl_xor_sync(~0u, most, mask));
    return most;
  }
  DEVICE int lift(u32 slot, u32 source) const { return max(int(ofRequest(allLargest, slot, source)) - 126 + LIFT_ZERO, 0); }

  DEVICE void forVectors(const uint2 *x, u32 width, auto use) const {
    const u32 first = blockIdx.x / width * 32 + threadIdx.x / 32 * 4;
    uint2 four[4];
    UNROLL for (int i = 0; i < 4; i++) four[i] = __ldg(x + ((u64)(first + i) * width + blockIdx.x % width) * 32 + threadIdx.x % 32);
    UNROLL for (int i = 0; i < 4; i++) use(threadIdx.x / 32 * 4 + i, four[i]);
  }
  DEVICE u64 square(uint2 four, Side side, int lift, u32 slot) const {
    u64 sum = 0;
    UNROLL for (int i = 0; i < 4; i++) {
      const u32 x = (i < 2 ? four.x : four.y) >> i % 2 * 16, h = (x >> 4 & 7) + 9;
      const int rank = int(x >> 7 & 255) + side.rankOfZero(lift);
      if (rank > RANKS) refuse(slot * positions);
      sum += u64(h * h) << 2 * min(max(rank - side.floor(), 0), 24);
    }
    for (int mask = 16; mask; mask /= 2) sum += __shfl_xor_sync(~0u, sum, mask);
    return sum;
  }
  // The first warp has a row's bits in each lane.
  static DEVICE void put(u32 *table, u32 width, u32 abreast, u128 bits, u64 beyond = 0) {
    const u32 R = roundUp(abreast * width, 4), end = blockIdx.x % abreast + 1 < abreast ? width : R - (abreast - 1) * width;
    u32 *to = table + blockIdx.x / abreast * R + blockIdx.x % abreast * width;
    UNROLL for (u32 i = 0; i < 6; i++) {
      const u32 plane = turnBits(i < 4 ? u32(bits >> 32 * i) : u32(beyond >> 32 * (i % 2)));
      if (32 * i + threadIdx.x < end) to[32 * i + threadIdx.x] = plane;
    }
  }
};

__global__ void __launch_bounds__(256) largestKernel(const Reach job) {
  u32 most = 0;
  job.forVectors(job.k, job.sources, [&](int, uint2 x) { most = max(most, max(max(x.x & 0x7f80, x.x >> 16 & 0x7f80), max(x.y & 0x7f80, x.y >> 16 & 0x7f80))); });
  for (int mask = 16; mask; mask /= 2) most = max(most, __shfl_xor_sync(~0u, most, mask));
  if (threadIdx.x % 32 == 0) atomicMax(job.largest + job.slotOf(blockIdx.x, job.sources) * job.sources + blockIdx.x % job.sources, most >> 7);
}

__global__ void __launch_bounds__(256) longestKernel(const Reach job) {
  const u32 slot = job.slotOf(blockIdx.x, job.sources), source = blockIdx.x % job.sources;
  const int lift = job.lift(slot, source);
  unsigned long long most = 0;
  job.forVectors(job.k, job.sources, [&](int i, uint2 x) {
    const unsigned long long square = job.square(x, {true}, lift, slot);
    most = max(most, square);
    job.squares[blockIdx.x * 32 + i] = square, job.kLifts[(blockIdx.x / job.sources * 32 + i) * job.sources + source] = lift;
  });
  if (threadIdx.x % 32 == 0) atomicMax(job.longest + slot * job.sources + source, most);
}

__global__ void __launch_bounds__(32) keyWordsKernel(const Reach job) {
  const u32 slot = job.slotOf(blockIdx.x, job.sources), source = blockIdx.x % job.sources;
  const u64 longest = job.ofRequest(job.allLongest, slot, source);
  job.put(job.keys, 76, job.keysAbreast, job.lift(slot, source) | (u128)longest << 8 | u128(longest - job.squares[blockIdx.x * 32 + threadIdx.x]) << 42);
  const u32 R = roundUp(2 * job.sources, 4);
  for (u32 i = threadIdx.x; !blockIdx.x && i < job.heads * R; i += 32)
    job.copies[i] = i % R < 2 * job.sources && (i % 2 ? job.far[0] : job.hot[i / R * job.sources + i % R / 2]) & 0x7fff ? ~0u : 0;
}

__global__ void __launch_bounds__(256) rowWordsKernel(const Reach job) {
  __shared__ u64 squares[32];
  const u32 slot = job.slotOf(blockIdx.x, job.heads), head = blockIdx.x % job.heads, row = (blockIdx.x / job.heads * 32 + threadIdx.x % 32) * job.heads + head;
  u32 source = NO_SOURCE;
  for (u32 s = job.sources; s--;) source = job.hot[head * job.sources + s] & 0x7fff ? s : source;
  const bool live = source < NO_SOURCE;
  const int lift = live ? job.lift(slot, source) : LIFT_ZERO;
  job.forVectors(job.q, job.heads, [&](int i, uint2 x) { squares[i] = job.square(x, {false}, lift, slot); });
  __syncthreads();
  if (threadIdx.x >= 32) return;
  const int top = job.tops[row] - (1 << 16), left = job.reach - abs(top), n = 7;
  const u64 square = squares[threadIdx.x], longest = live ? job.ofRequest(job.allLongest, slot, source) : 0;
  const i128 room = ((i128)left * left << REACH_UNIT) - (i128)longest * square;
  if (left < 0 || room < 0 || square >> 45) job.refuse(slot * job.positions);
  job.qLifts[row] = lift;
  const int at = 66;
  job.put(job.rows, 128, job.rowsAbreast, max(top, 0) | (u128)max(-top, 0) << n | (u128)left << 2 * n | (u128)square << 3 * n | (u128)room << at, room >> 128 - at);
}

// ---- Codes

struct Coding {
  Side side;
  u32 runs;
  const u16 *in;
  const u32 *carries, *lifts;
  uint4 *bits;
  u8 *mantissa, *power;
  Refusal refuse;
  u32 ofToken;  // runs
};

__global__ void __launch_bounds__(128) codesKernel(const Coding job) {
  __shared__ uint4 staged[5 * 128];
  const u32 run = blockIdx.x * 128 + threadIdx.x;
  Lanes<u16> words;
  words.load(job.in + 32ull * run);
  const u32 carry = job.carries[run];
  const Planes<16> x = words.planes();
  const Planes<10> rank = x.part<8>(7).part<10>(0) + Planes<10>::all(job.side.rankOfZero(job.lifts[run / 4]));
  const u32 lowest = x.part<8>(7).is(0), whole = x.part<7>(0).is(0), sign = x[15] & ~(lowest & whole), ranked = ~rank[9] & ~rank.is(0);
  const u32 f0 = ~x[7], f1 = x[8] ^ f0;
  const Planes<3> p = {{lowest & sign | ~lowest & f0, ~lowest & ~f1, ~lowest & (f1 ^ carry)}};
  const Planes<8> size = rank.part<8>(0).negated(rank[9]);
  if (lowest & ranked) job.refuse(run / job.ofToken);
  const u32 out[CODE_BITS] = {x[0], x[1], x[2], x[3], x[4], x[5], x[6], sign, p[0], p[1], p[2], size[0], size[1], size[2], size[3], size[4], size[5], size[6], size[7], ranked};
  UNROLL for (int i = 0; i < CODE_BITS / 4; i++) staged[5 * threadIdx.x + i] = {out[4 * i], out[4 * i + 1], out[4 * i + 2], out[4 * i + 3]};
  __syncthreads();
  UNROLL for (int i = 0; i < CODE_BITS / 4; i++) job.bits[640ull * blockIdx.x + 128 * i + threadIdx.x] = staged[128 * i + threadIdx.x];

  if (job.mantissa) {
    Planes<8> low = x.part<8>(0), high = Planes<8>::all(255, sign & ~whole);
    low[7] = ~0u, high[0] |= ~sign;
    Lanes<u8>().store(job.mantissa + 32ull * run, low.negated(sign)), Lanes<u8>().store(job.mantissa + 32ull * (job.runs + run), high);
  }
  if (job.power) Lanes<u8>().store(job.power + 32ull * run, {{0, p.is(2) | lowest, p.is(3), p.is(4), p.is(5), p.is(6), 0, 0}});
}

// ---- Planes. A block has eight tokens, and some of their runs.

constexpr int RUNS = 24;  // a multiple of four, and of the runs in a place

struct Laying {
  Side side;
  u32 abreast, rows, width, worked;  // The last two count runs of a token.
  u64 n;
  const uint4 *bits;
  u32 *table, *looks;
  u8 *scale, *top;
};

__global__ void __launch_bounds__(8 * RUNS) layKernel(const Laying job) {
  constexpr int BITS = 5;
  extern __shared__ uint4 shared[];
  u32 *staged = (u32 *)shared;
  const u32 blocks = ceilDiv(job.worked, RUNS), first = blockIdx.x % blocks * RUNS, count = min(RUNS, job.worked - first), places = count / job.abreast;
  const u32 token = threadIdx.x % 8, own = threadIdx.x / 8, pitch = RUNS / job.abreast * job.rows + 4;
  const u64 run = (blockIdx.x / blocks * 8ull + token) * job.width + first + min(own, count - 1);
  Planes<CODE_BITS> x;
  UNROLL for (int i = 0; i < CODE_BITS / 4; i++) {
    const uint4 four = __ldg(job.bits + 5 * run + i);
    x[4 * i] = four.x, x[4 * i + 1] = four.y, x[4 * i + 2] = four.z, x[4 * i + 3] = four.w;
  }
  Planes<16> look = x.part<8>(0).part<16>(0);
  UNROLL for (int i = 0; i < BITS; i++) look[8 + i] = x[11 + i] & x[19];
  const u32 tooLarge = look[12] & look[11] & look[10];  // in a refused row
  UNROLL for (int i = 0; i < BITS; i++) look[8 + i] &= ~tooLarge;
  const Planes<BITS> rank = look.part<BITS>(8);

  u32 *to = staged + token * pitch + own / job.abreast * job.rows + own % job.abreast * CODE_PLANES;
  UNROLL for (int i = 1; i < 16; i++) to[i - 1] = x.part<4>(4).is(i), to[i + 14] = x.part<4>(0).is(i);
  UNROLL for (int i = 0; i < 4; i++) to[30 + i] = x[i] & x[7];
  UNROLL for (int i = 1; i < 7; i++) to[33 + i] = x.part<3>(8).is(i);
  UNROLL for (int i = 1; i <= RANKS; i++) to[39 + i] = rank.is(i);
  UNROLL for (int i = 0; i < 8; i++) to[40 + RANKS + i] = x[11 + i] & ~x[19];
  for (u32 i = CODE_PLANES; own % job.abreast + 1 == job.abreast && to + i < staged + token * pitch + (own / job.abreast + 1) * job.rows; i++) to[i] = 0;
  __syncthreads();
  for (u32 i = threadIdx.x, quads = places * job.rows / 4; job.table && i < 8 * quads; i += blockDim.x)
    ((uint4 *)job.table)[((blockIdx.x / blocks * 8ull + i / quads) * job.width + first) / job.abreast * (job.rows / 4) + i % quads] = shared[i / quads * (pitch / 4) + i % quads];
  if (own >= count) return;

  if (job.looks) {
    const Lanes<u16> numbers(look);
    u32 *tile = job.looks + ((u64)blockIdx.x / blocks * (job.width / 4) + (first + own) / 4) * TILE + (first + own) % 4 * (TILE / 4) + token;
    UNROLL for (int i = 0; i < 16; i++) tile[8 * i] = numbers.words[i];
  }
  if (job.scale) {
    UNROLL for (int d = 0; d < 4; d++) {
      Planes<8> digit = Planes<8>::all(0);
      UNROLL for (int r = 0; r <= RANKS; r++) {
        UNROLL for (int keys = 0; keys < 2; keys++) {
          const int e = 2 * max(r - Side{bool(keys)}.floor(), 0);
          if (e / 8 == d && job.side.keys == keys) digit[e % 8] |= rank.is(r);
        }
      }
      Lanes<u8>().store(job.scale + d * job.n + 32 * run, digit);
    }
  }
  if (job.top) {
    UNROLL for (int d = 0; d < 2; d++) {
      Planes<8> digit = Planes<8>::all(0);
      UNROLL for (int i = 0; i < 64; i++) {
        const int top = (i / 8 + 9) * (i / 8 + 9);
        if ((d ? top + 128 >> 8 : top) >> i % 8 & 1) digit[i % 8] |= x.part<3>(4).is(i / 8);
      }
      Lanes<u8>().store(job.top + d * job.n + 32 * run, digit);
    }
  }
}

// ---- Values. A warp has a vector, and each lane a column of sums, one for each word of the result.

constexpr int KEY_ZERO = 400;

__global__ void __launch_bounds__(256) valuesKernel(const uint2 *v, const Fe *c, u32 vectors, u32 *out) {
  __shared__ i64 all[8][14][33];
  i64(&sums)[14][33] = all[threadIdx.x / 32];
  const u32 lane = threadIdx.x % 32;
  Fe own[4];
  UNROLL for (int i = 0; i < 4; i++) own[i] = c[4 * lane + i];
  for (u32 vector = blockIdx.x * 8 + threadIdx.x / 32; vector < vectors; vector += gridDim.x * 8) {
    const uint2 four = __ldg(v + 32ull * vector + lane);
    UNROLL for (int j = 0; j < 14; j++) sums[j][lane] = 0;
    UNROLL for (int i = 0; i < 4; i++) {
      const u32 x = (i < 2 ? four.x : four.y) >> i % 2 * 16, exponent = max(x >> 7 & 255, 1u) - 1, size = (x & 0x7fff) - 128 * exponent;
      const i64 sign = x & 0x8000 ? -1 : 1;
      u64 carry = 0;
      u32 below = 0;
      UNROLL for (int j = 0; j < 6; j++) {
        carry = (carry >> 32) + (j < 4 ? (u64)u32(wide(own[i]) >> 32 * j) * size : 0);
        sums[exponent / 32 + j][lane] += sign * __funnelshift_l(below, u32(carry), exponent), below = carry;
      }
    }
    __syncwarp();
    i64 total = lane == KEY_ZERO / 32 ? 1ll << KEY_ZERO % 32 : 0;
    for (int i = 0; i < 32 && lane < 14; i++) total += sums[lane][i];
    for (int j = 0; j < 15; j++) {
      const i64 carry = __shfl_sync(~0u, total >> 32, j);
      if (lane == j + 1) total += carry;
    }
    if (lane < 16) out[16ull * vector + lane] = total;
    __syncwarp();
  }
}

template <class T> T *atOrNull(Card &c, const Json &bufs, const char *role) { return bufs.has(role) ? c.at<T>(bufs[role]) : nullptr; }

// One past the last item of a row that is its own source.
u32 neededOf(const Sources &sources, u32 all) {
  u32 end = sources.empty() ? all : 0;
  for (u32 i = 0; i < sources.size(); i++) end = sources[i] == i ? i + 1 : end;
  return sources.size() == all ? end : all;
}

}  // namespace

CALL(far_reach) {
  if (isTotal(c)) return totalReach(c, j);
  const Json &b = j["bufs"], &config = c.config();
  auto number = [](const Json &x) { return u32(x.num()); };
  Reach job{number(config["slots"]), number(config["positions"]), number(config["heads"]), number(config["sources"])};
  job.reach = c.config()["reach"].num(REACH), job.allSlots = c.cards * job.slots, job.card = c.id, job.rowsAbreast = number(j["args"]["abreast"]["rows"]), job.keysAbreast = number(j["args"]["abreast"]["keys"]);
  job.q = c.at<uint2>(b["q"]), job.k = c.at<uint2>(b["k"]), job.tops = c.at<u32>(b["tops"]), job.hot = c.at<u16>(b["sources"]), job.far = c.at<u16>(b["far"]);
  job.rows = c.at<u32>(b["rows"]), job.keys = c.at<u32>(b["keys"]), job.copies = c.at<u32>(b["copies"]);
  job.qLifts = c.at<u32>(b["q_lifts"]), job.kLifts = c.at<u32>(b["k_lifts"]), job.layout = {c, b}, job.refuse = {c};
  const u32 spans = number(config["slots"]) * job.positions / 32, n = job.slots * job.sources;
  job.longest = c.scratch<unsigned long long>(2 * n), job.largest = (u32 *)(job.longest + n), job.squares = c.scratch<unsigned long long>(spans * 32 * job.sources);
  job.allLargest = c.peers(job.largest), job.allLongest = c.peers(job.longest);
  REQUIRE(job.positions % 32 == 0);
  return [=, &c, blocks = n * job.positions / 32, barrier = Chunks(c).barrier(c)] {
    CUDA(cudaMemsetAsync(job.longest, 0, 16 * n, c.stream));
    largestKernel<<<blocks, 256, 0, c.stream>>>(job), barrier();
    longestKernel<<<spans * job.sources, 256, 0, c.stream>>>(job), barrier();
    keyWordsKernel<<<spans * job.sources, 32, 0, c.stream>>>(job);
    rowWordsKernel<<<spans * job.heads, 256, 0, c.stream>>>(job), barrier();
  };
}

CALL(far_codes) {
  if (isTotal(c)) return totalCodes(c, j);
  const Json &b = j["bufs"];
  const Coding job{{j["args"]["side"].text == "k"}, u32(4 * c.buffer(b["lifts"]).n), c.at<u16>(b["in"]), c.at<u32>(b["carries"]), c.at<u32>(b["lifts"]),
                   c.at<uint4>(b["bits"]), atOrNull<u8>(c, b, "mantissa"), atOrNull<u8>(c, b, "power"), {c},
                   u32(4 * c.config()[j["args"]["side"].text == "k" ? "sources" : "heads"].num())};
  REQUIRE(c.buffer(b["bits"]).n == (i64)CODE_BITS * job.runs && job.runs % 128 == 0);
  return [=, &c] { codesKernel<<<job.runs / 128, 128, 0, c.stream>>>(job); };
}

CALL(far_values) {
  const Json &b = j["bufs"];
  const u32 vectors = c.buffer(b["v"]).n / 128;
  REQUIRE(c.buffer(b["table"]).n == 16ll * vectors && c.buffer(b["c"]).n == 128);
  return [=, &c, v = c.at<uint2>(b["v"]), by = c.at<Fe>(b["c"]), out = c.at<u32>(b["table"])] { valuesKernel<<<6 * c.sms, 256, 0, c.stream>>>(v, by, vectors, out); };
}

CALL(far_lay) {
  if (isTotal(c)) return totalLay(c, j);
  const Json &b = j["bufs"];
  const bool keys = j["args"]["side"].text == "k";
  const u32 abreast = j["args"]["abreast"].num(), width = 4 * c.config()[keys ? "sources" : "heads"].num();
  Laying job{{keys}, abreast, u32(roundUp(abreast * CODE_PLANES, 4)), width, 0, 32ull * c.buffer(b["bits"]).n / CODE_BITS, c.at<uint4>(b["bits"]),
             atOrNull<u32>(c, b, "table"), atOrNull<u32>(c, b, "looks"), atOrNull<u8>(c, b, "scale"), atOrNull<u8>(c, b, "top")};
  REQUIRE(RUNS % abreast == 0 && width % abreast == 0 && job.n % (8 * 32 * width) == 0);
  if (job.looks) job.worked = 4 * workedVectors(c, b["looks"], width / 4);
  if (job.table) job.worked = std::max(job.worked, abreast * neededOf(sourcesOf(c, job.n / 32 / abreast, named(c, b, {"table"})), width / abreast));
  for (const char *role : {"scale", "top"})
    if (b.has(role)) job.worked = std::max(job.worked, 4 * neededOf(sourcesOf(c, job.n / 128, named(c, b, {role})), width / 4));
  job.worked = std::min<u32>(roundUp(job.worked, abreast), width);
  const u32 bytes = 8 * 4 * (RUNS / abreast * job.rows + 4);
  CUDA(cudaFuncSetAttribute(layKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 72 << 10));
  return [=, &c] { layKernel<<<job.n / 32 / width / 8 * ceilDiv(job.worked, RUNS), 8 * RUNS, bytes, c.stream>>>(job); };
}

}  // namespace far
