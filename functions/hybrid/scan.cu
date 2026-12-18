// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The scan's exact sums, and the gate (CALLS.md).
//
// Under an odd modulus every power of two has a residue. So a window's weight parts into a power for the key's bucket and
// one for the query's, and a query sees one run of keys. The library multiplies C by B, and for each head what a query
// sees of that by x, for a band of 128 positions at a time. A query whose sums may pass BITS bits is *slow*, and done in
// long numbers. A *unit* is one group of one slot.
#include "../exact/linear.cuh"
#include "../tiles.h"
#include "scan.cuh"

namespace exact {
namespace {

constexpr int MODULI = 12, BITS = 93, PAIRS = (MODULI + 1) / 2, LIMBS = 8, BAND = 128, POWERS = 512, NO_GRID = 4096;
constexpr u128 ALL = bf16::moduliProduct(MODULI);
static_assert(ALL / 100 * 46 >> BITS && !(ALL >> 16 * (LIMBS - 1)));
constexpr int GATED_WORDS = 4;
constexpr int UNIT = 3 * GRID + LEAST;  // of all sizes and grids below

HD constexpr u32 orderOfTwo(int i) {
  u32 n = 1;
  for (u32 x = 2; x != 1; x = 2 * x % bf16::modulus(i)) n++;
  return n;
}

struct alignas(16) Range {
  double size;  // a bound
  int grid, more;
};

struct alignas(16) Reach {
  u32 power;  // of two that the key carries
  int first;  // key that the query sees
  int grid;   // of the query's sums, or NO_GRID if it is slow
  u32 buckets;
};

// A store whose keys begin further up.
struct Gated {
  Codes<GATED_WORDS> codes;
  u16 *out;

  template <int V> DEVICE void put(u32 i, const Code<GATED_WORDS> (&some)[V], bool held = true) const {
    if (held) codes.put(i, some);
    putRun<V>(out + i, [&](int v) { return gatedBf16(some[v].cell); });
  }
  DEVICE void put(u32 i, Long &S) const {
    if (S.length() > GATED_UNIT + 12) return put(i, {codes.encode<STORE>(i, S)});
    const Cell cell = {GATED_KEY, int(S.window(GATED_UNIT - 1))};
    Site site = codes.site;
    addBoundary(S, STORE, cell, -1), site.kind = SIGN;
    const auto code = encodeLong<GATED_WORDS>(site, codes.heap, i, S, false);
    put(i, {{code.x, code.level, cell}});
  }
};

struct Job {
  ScanShape s;
  int live;
  const u16 *x, *skips;
  Wholes bc;
  ScanLists lists;
  AnyCodes gates;
  Codes<3> sums;
  Gated gated;

  Range *keys, *queries;
  Reach *reaches;  // on (slot, head, position)
  u32 *slow;       // their count, and their places among the reaches
  const u32 *fractions, *orders;
  const uint4 *weights;

  int firstUnit, units, start, height, firstKey, width;
  u8 *b, *c, *values, *scores, *seen, *results;

  DEVICE int slot(int unit) const { return (firstUnit + unit) / live; }
  DEVICE int group(int unit) const { return (firstUnit + unit) % live; }
  DEVICE Reach *reachesOf(int unit, int head) const { return reaches + (slot(unit) * s.heads + group(unit) * s.own + head) * s.positions; }
  DEVICE u32 modOrder(u32 n, int i) const { return n % __ldg(orders + i); }

  DEVICE Number<1> factor(u32 token, u32 head) const { return numberOf<1>(lists.query[token * s.heads + head] % (1 << 24), UNIT + QUERY_GRID + (int)lists.floor[s.side(token, head / s.own, 1)]); }
  DEVICE Number<1> skip(u32 i) const { return Sums<PLAIN>::times(numberOf<1>(lists.down[i / CHANNELS], DOWN_GRID), skips[i / CHANNELS % s.heads]); }

  // From the sum without its skip.
  __device__ __noinline__ void put(u32 i, Long &y) const {
    y.add(Sums<PLAIN>::times(skip(i), x[i]));
    const Number<2> value = valueOf(GATE, gates.cell(i));
    Long g;
    g.add(y, (i64)value.m.w[1] << 32 | value.m.w[0], value.e), gated.put(i, g), sums.put(i, sums.encode<SIGN>(i, y));
  }
  __device__ __noinline__ void put(u32 i, Number<4> sum) const {
    Long y(sum);
    put(i, y);
  }
};

DEVICE u32 halfOf(const uint4 &v, int i) { return u16((&v.x)[i / 2] >> i % 2 * 16); }
DEVICE u32 residueOf(u32 fraction, u32 q) { return __dp2a_lo(fraction, q << 8, 0x8000u); }  // in byte 2
DEVICE u32 packed(const u32 (&r)[4]) { return __byte_perm(__byte_perm(r[0], r[1], 0x62), __byte_perm(r[2], r[3], 0x62), 0x5410); }
DEVICE double power(int e) { return __hiloint2double((1023 + e) << 20, 0); }

// A block takes a token.
__global__ void __launch_bounds__(256) measureRows(const Job job) {
  __shared__ Range ofB[32];
  const u32 token = blockIdx.x;
  for (int row = threadIdx.x / 32; row < 2 * job.live; row += 8) {
    int four[4];
    job.bc.load(job.s.side(token, row / 2, row % 2) * STATES + threadIdx.x % 32 * 4, four);
    u32 squares = 0, bits = 0;
    UNROLL for (int a : four) squares += a * a, bits |= a;
    squares = __reduce_add_sync(~0u, (squares + 15) / 16), bits = __reduce_or_sync(~0u, bits);
    const Range range = {__dsqrt_ru(16. * squares), bits ? __ffs(bits) - 1 : NO_GRID, int(job.lists.floor[job.s.side(token, row / 2, 0)])};
    (row % 2 ? job.queries[token * job.s.groups + row / 2] : ofB[row / 2]) = range;
  }
  __syncthreads();
  for (int first = threadIdx.x / 32 * 32, end = 8 * job.live * job.s.own; first < end; first += 256) {
    const int i = min(first + threadIdx.x % 32, end - 1), head = i / 8;
    const uint4 eight = __ldg((const uint4 *)job.x + (i64)token * 8 * job.s.heads + i);
    u32 most = __vmaxu2(__vmaxu2(eight.x & 0x7fff7fff, eight.y & 0x7fff7fff), __vmaxu2(eight.z & 0x7fff7fff, eight.w & 0x7fff7fff));
    most = max(most >> 16, most & 0xffff);
    int grid = NO_GRID;
    UNROLL for (int v = 0; v < 8; v++) {
      const Number<1> a = fromBf16(halfOf(eight, v));
      grid = min(grid, a.m.w[0] ? a.e - GRID + __ffs(a.m.w[0]) - 1 : NO_GRID);
    }
    UNROLL for (int d = 4; d; d /= 2) most = max(most, __shfl_xor_sync(~0u, most, d)), grid = min(grid, __shfl_xor_sync(~0u, grid, d));
    const Range b = ofB[head / job.s.own];
    const int own = token * job.s.heads + head, e = (job.lists.key[own] >> 16) + b.more;
    if (i == first + threadIdx.x % 32) job.keys[own] = {__dmul_ru(b.size, fromBf16(most).m.w[0]) * power(fromBf16(most).e - GRID + e), grid + b.grid + e, 4 * e + job.lists.jump(own)};
  }
}

// A thread goes through one head of a slot.
__global__ void __launch_bounds__(32) walk(const Job job) {
  const int head = 32 * blockIdx.x + threadIdx.x;
  if (head >= job.live * job.s.own) return;
  Range windows[WINDOWS];  // with their first keys
  UNROLL for (Range &w : windows) w = {0, NO_GRID, 0};
  u32 buckets = 0;
  const u32 place = (blockIdx.y * job.s.heads + head) * job.s.positions;
#pragma unroll 8
  for (int i = 0; i < job.s.positions; i++) {
    const u32 token = blockIdx.y * job.s.positions + i;
    const Range key = job.keys[token * job.s.heads + head], query = job.queries[token * job.s.groups + head / job.s.own];
    UNROLL for (int jump = 0; jump < WINDOWS; jump++) {
      UNROLL for (int w = WINDOWS - 1; w >= 0; w--) {
        const Range next = w ? Range{windows[w - !!w].size * power(-BUCKET), windows[w - !!w].grid - BUCKET, windows[w - !!w].more} : Range{0, NO_GRID, i};
        if (jump < key.more % 4) windows[w] = next;
      }
    }
    buckets += key.more % 4, windows->size = __dadd_ru(windows->size, key.size), windows->grid = min(windows->grid, key.grid);
    Range all = *windows;
    UNROLL for (int w = 1; w < WINDOWS; w++) all = {__dadd_ru(all.size, windows[w].size), min(all.grid, windows[w].grid), windows[w].more};
    const int grid = max((__double2hiint(__dmul_ru(all.size, query.size)) >> 20) - 1022, -BUCKET * WINDOWS) - BITS;
    const bool slow = grid > all.grid + query.grid;
    job.reaches[place + i] = {key.more / 4 + BUCKET * buckets, all.more, slow ? NO_GRID : grid, buckets};
    if (slow) job.slow[1 + atomicAdd(job.slow, 1)] = place + i;
  }
}

// A warp has a row of B or C.
__global__ void __launch_bounds__(256) stateResidues(const Job job) {
  const int position = 4 * blockIdx.x + threadIdx.x / 64, side = threadIdx.x / 32 % 2, unit = blockIdx.y;
  int four[4];
  job.bc.load(job.s.side(job.slot(unit) * job.s.positions + position, job.group(unit), side) * STATES + threadIdx.x % 32 * 4, four);
  u32 *out = (u32 *)(side ? job.c : job.b) + (unit * job.s.positions + position) * 32 + threadIdx.x % 32;
  floats::unrolled<MODULI>([&](auto i) {
    constexpr u32 q = bf16::modulus(decltype(i)::value);
    u32 r[4];
    UNROLL for (int v = 0; v < 4; v++) r[v] = residueOf(~0u / q * four[v], q);
    out[i * job.units * job.s.positions * 32] = packed(r);
  });
}

// A block has 128 keys of a unit, a warp four moduli and half of the channels, and a thread four keys.
__global__ void __launch_bounds__(256) valueResidues(const Job job) {
  __shared__ uint4 table[MODULI * POWERS / 4];
  for (int i = threadIdx.x; i < MODULI * POWERS / 4; i += 256) table[i] = __ldg((const uint4 *)job.fractions + i);
  __syncthreads();
  const int warp = threadIdx.x / 32, first = warp % 4 * 4, key = BAND * blockIdx.x + threadIdx.x % 32 * 4, unit = blockIdx.z;
  if (key >= job.s.positions) return;
  u32 q[4];
  UNROLL for (int p = 0; p < 4; p++) q[p] = bf16::modulus(min(first + p, MODULI - 1));
  for (int head = blockIdx.y; head < job.s.own; head += gridDim.y) {
    const u32 *from[4][4];
    UNROLL for (int i = 0; i < 16; i++) {
      const int p = min(first + i / 4, MODULI - 1);
      from[i / 4][i % 4] = (const u32 *)table + p * POWERS - GRID + job.modOrder(job.reachesOf(unit, head)[key + i % 4].power, p);
    }
    const uint4 *in = (const uint4 *)job.x + 8 * ((i64(job.slot(unit) * job.s.positions + key) * job.s.groups + job.group(unit)) * job.s.own + head) + warp / 4 * 4;
    u8 *out = job.values + (((i64)first * job.units + unit) * job.s.own * CHANNELS + head * CHANNELS + warp / 4 * 32) * job.s.positions + key;
#pragma unroll 1
    for (int part = 0; part < 4; part++) {
      uint4 eight[4];
      UNROLL for (int j = 0; j < 4; j++) eight[j] = __ldg(in + j * 8 * job.s.heads + part);
      UNROLL for (int v = 0; v < 8; v++, out += job.s.positions) {
        UNROLL for (int p = 0; p < 4; p++) {
          u32 r[4];
          if (first + p >= MODULI) break;
          UNROLL for (int j = 0; j < 4; j++) r[j] = residueOf(from[p][j][fromBf16(halfOf(eight[j], v)).e] * fromBf16(halfOf(eight[j], v)).m.w[0], q[p]);
          *(u32 *)(out + (i64)p * job.units * job.s.own * CHANNELS * job.s.positions) = packed(r);
        }
      }
    }
  }
}

// A thread has 16 keys of a query, under half of the moduli.
__global__ void __launch_bounds__(256) keepSeen(const Job job) {
  const u32 own = 256 * blockIdx.x + threadIdx.x, runs = job.width / 16, matrix = job.height * runs, unit = blockIdx.y, first = PAIRS * blockIdx.z;
  if (own >= matrix) return;
  const int position = job.start + own / runs, key = job.firstKey + own % runs * 16;
  auto from = [&](int edge, int word) { return __funnelshift_lc(0, ~0u, max(8 * (edge - key) - 32 * word, 0)); };
  uint4 scores[PAIRS];
  UNROLL for (int p = 0; p < PAIRS; p++) {
    scores[p] = __ldcs((const uint4 *)job.scores + (min(first + p, MODULI - 1) * job.units + unit) * matrix + own);
    UNROLL for (int w = 0; w < 4; w++) (&scores[p].x)[w] &= ~from(position + 1, w);
  }
  uint4 *out = (uint4 *)job.seen + (first * job.units + unit) * job.s.own * matrix + own;
  const Reach *reach = job.reachesOf(unit, 0) + position;
#pragma unroll 2
  for (int head = 0; head < job.s.own; head++, out += matrix, reach += job.s.positions) {
    const int edge = __ldg(&reach->first);
    const uint4 mask = {from(edge, 0), from(edge, 1), from(edge, 2), from(edge, 3)};
    UNROLL for (int p = 0; p < PAIRS; p++) {
      if (first + p < MODULI) out[p * job.units * job.s.own * matrix] = {scores[p].x & mask.x, scores[p].y & mask.y, scores[p].z & mask.z, scores[p].w & mask.w};
    }
  }
}

// Sixteen threads have a query. Its weights are the limbs of each modulus's cofactor, and a fraction that counts the multiples of ALL.
__global__ void __launch_bounds__(128, 5) joinAndGate(const Job job, const Job *copy) {
  __shared__ uint4 weights[8][LIMBS][2];
  const u32 unit = blockIdx.z, lane = threadIdx.x % 16, own = 2 * blockIdx.x + threadIdx.x / 16 % 2, position = 4 * blockIdx.y + threadIdx.x / 32;
  const u32 token = job.slot(unit) * job.s.positions + position, head = job.group(unit) * job.s.own + own, i = (token * job.s.heads + head) * CHANNELS + 4 * lane;
  const Reach reach = job.reachesOf(unit, own)[position];
  u32 r[2 * PAIRS] = {};
  UNROLL for (int p = 0; p < MODULI; p++) r[p] = __ldcs((const u32 *)job.results + (((p * job.units + unit) * job.s.own + own) * job.s.positions + position) * 16 + lane);
  const uint4 limbs = lane < MODULI ? __ldg(job.weights + 256 * lane + job.modOrder(BUCKET * reach.buckets + reach.grid + 256, lane)) : uint4{};
  UNROLL for (int l = 0; l < LIMBS; l++) ((u16 *)weights[threadIdx.x / 16][l])[lane] = halfOf(limbs, l);
  __syncwarp();
  if (reach.grid == NO_GRID) return;

  u32 pairs[2][PAIRS], words[4][LIMBS + 1];
  UNROLL for (int p = 0; p < 2 * PAIRS; p++) pairs[p % 2][p / 2] = __byte_perm(r[p & ~1], r[p | 1], p % 2 ? 0x7362 : 0x5140);
  UNROLL for (int l = 0; l < LIMBS; l++) {
    const uint4 w[2] = {weights[threadIdx.x / 16][l][0], weights[threadIdx.x / 16][l][1]};
    UNROLL for (int v = 0; v < 4; v++) {
      u32 &sum = words[v][l] = l > 1 ? words[v][l - !!l] >> 16 : l ? 0 : 0x8000;
      UNROLL for (int p = 0; p < PAIRS; p++) sum = v % 2 ? __dp2a_hi((&w[p / 4].x)[p % 4], pairs[v / 2][p], sum) : __dp2a_lo((&w[p / 4].x)[p % 4], pairs[v / 2][p], sum);
    }
  }

  const Number<1> u = job.factor(token, head), skip = job.skip(i);
  const int e = reach.grid + u.e;
  const u32 keys = *(const u32 *)(job.gates.keys + i);
  const u64 xs = __ldg((const u64 *)(job.x + i)), cells = *(const u64 *)(job.gates.cells + i);
  Words<4> scanned[4];
  Code<3> codes[4];
  u32 rare = 0;
  UNROLL for (int v = 0; v < 4; v++) {
    const u32 *w = words[v];
    const u128 sum = wide({(u64)__byte_perm(w[3], w[4], 0x5410) << 32 | __byte_perm(w[1], w[2], 0x5410), (u64)w[7] << 32 | __byte_perm(w[5], w[6], 0x5410)});
    scanned[v] = wordsOf<4>((sum - ALL * (w[0] >> 16)) * u.m.w[0]);
    const Number<1> more = Sums<PLAIN>::times(skip, xs >> 16 * v);
    const Code<5> y = usualCode<5>({SIGN, job.sums.site.first, job.sums.site.last, 5}, {scanned[v].resized<5>() + (more.m.resized<5>() << (more.e - e & 127)), e}, {});
    rare |= ((y.x.w[0] | y.x.w[1]) || (u32(more.e - e) > 123 && more.m.w[0])) << v;
    codes[v] = {{{y.x.w[2], y.x.w[3], y.x.w[4]}}, y.level};
  }
  job.sums.put(i, codes);
  Code<GATED_WORDS> gated[4];
  UNROLL for (int v = 0; v < 4; v++) {
    const Numbers x(GATE, Cell::of(GATE, u8(keys >> 8 * v), cells >> 16 * v));
    const int rate = x.rate * x.E().m.w[0], a = 29 - highestBit(x.size), b = 29 - highestBit(rate);
    Tight S(job.sums.distance(codes[v]) * numberOf<2>(i64(x.size << a) * (rate << b), x.E().e - a - b));
    S.bits = max(S.bits, GATED_UNIT + 9);
    const auto code = S.code<STORE>(job.gated.codes.site);
    rare |= S.rare << v, gated[v] = job.gated.codes.fitted(i + v, code, rare >> v & 1);
  }
  job.gated.put(i, gated);
  UNROLL for (int v = 0; v < 4; v++) {
    if (rare >> v & 1) copy->put(i + v, Number<4>{scanned[v], e});
  }
}

// A block takes a slow query with all keys of its band, and a thread a key's score and then a channel. Limb l counts 2^(32 l).
__global__ void __launch_bounds__(CHANNELS) scanSlowly(const Job *copy, const Tiles tiles) {
  constexpr int BELOW = BUCKET * WINDOWS, SPAN = (BELOW + 64 + 256 + 256) / 32 + 1;
  __shared__ i64 scores[CHANNELS];
  __shared__ int powers[CHANNELS], query[STATES];
  const Job &job = *copy;
  const ScanShape s = job.s;
  const int t = threadIdx.x;
  for (u32 k = blockIdx.x; k < *job.slow; k += gridDim.x) {
    const u32 place = job.slow[1 + k], position = place % s.positions, head = place / s.positions % s.heads, top = place / s.positions / s.heads * s.positions;
    const Reach reach = job.reaches[place];
    UNROLL for (int i = t; i < STATES; i += CHANNELS) query[i] = job.bc[s.side(top + position, head / s.own, 1) * STATES + i];
    i128 limbs[SPAN] = {};
    const int start = position / BAND * BAND, end = min(start + BAND, s.positions);
    for (int first = 32 * tiles.firstKey(start / 32); __syncthreads(), first < end; first += CHANNELS) {
      const int key = min(first + t, end - 1), count = min(end - first, CHANNELS);
      i64 score = 0;
      for (int i = 0, four[4]; i < STATES; i += 4) {
        job.bc.load(s.side(top + key, head / s.own, 0) * STATES + i, four);
        UNROLL for (int v = 0; v < 4; v++) score += four[v] * query[i + v];
      }
      const Reach own = job.reaches[place - position + key];
      scores[t] = score & -i64(u32(key - reach.first) <= position - reach.first);
      powers[t] = own.power + (BELOW - GRID) - BUCKET * min(reach.buckets, own.buckets + WINDOWS);
      __syncthreads();
#pragma unroll 4
      for (int j = 0; j < count; j++) {
        const Number<1> a = fromBf16(job.x[(i64(top + first + j) * s.heads + head) * CHANNELS + t]);
        const u32 at = min(a.e + powers[j], 32 * SPAN - 1);
        limbs[at / 32] += (i128)(scores[j] * (i32)a.m.w[0]) << at % 32;
      }
    }
    const Number<1> u = job.factor(top + position, head);
    Long y;
#pragma unroll 1
    for (int l = 0; l < SPAN; l++) y.add(numberOf<4>(limbs[l], 32 * l - BELOW + u.e), u.m.w[0]);
    job.put(((top + position) * s.heads + head) * CHANNELS + t, y);
  }
}

__global__ void __launch_bounds__(128) padScan(const Job job, bool all) {
  const u32 i = ((4 * blockIdx.y + threadIdx.x / 32) * job.s.heads + job.live * job.s.own) * CHANNELS + 128 * blockIdx.x + threadIdx.x % 32 * 4;
  const Code<3> zero = {wordsOf<3>(0), job.sums.site.last, {0, 0}};
  const Code<GATED_WORDS> least = {wordsOf<GATED_WORDS>(0), job.gated.codes.site.last, {GATED_KEY, 0}};
  job.gated.put(i, {least, least, least, least}, job.gated.codes.holds(i, all));
  if (job.sums.holds(i, all)) job.sums.put(i, {zero, zero, zero, zero});
}

}  // namespace

CALL(scan_scan) {
  const Json &b = j["bufs"];
  const ScanShape s(c);
  Job job{s, s.groups, c.at<u16>(b["x"]), c.at<u16>(b["skip"]), {c, b["bc"]}, {c, b},
          {c, b, "z_", "gate"}, {c, b, "y_", "scan_sums"}, {{c, b, "", "scan_gated"}, c.at<u16>(b["out"])}};
  const i64 row = s.heads * CHANNELS, words = (i64)s.tokens() * s.heads;
  REQUIRE(job.sums.n == words * CHANNELS && job.gated.codes.n == job.sums.n && job.gates.n == job.sums.n && s.groups <= 32);
  REQUIRE(c.config()["scan"]["gated_key"].num() == GATED_KEY);
  if (job.sums.row == row) job.live = ceilDiv(job.sums.live, s.own * CHANNELS);
  c.attached<IdleGroups>(b["bc"]).count = s.groups - job.live;
  if (job.gates.live % (s.own * CHANNELS)) job.gates.readsAllPadding(c);

  std::vector<u32> fractions, orders;
  std::vector<u128> weights;
  for (int i = 0; i < MODULI; i++) {
    const u64 q = bf16::modulus(i);
    u64 t = 1;
    while (ALL / q % q * t % q != bf16::doubled(1, 256, i)) t++;
    for (int k = 0; k < POWERS; k++) fractions.push_back((u64(bf16::doubled(1, k, i)) << 32) / q);
    for (int k = 0; k < 256; k++, t = bf16::doubled(t, -1, i)) weights.push_back(ALL / q * t << 16 | ((t << 16) + q / 2) / q);
    orders.push_back(orderOfTwo(i));
  }
  job.fractions = c.constant(fractions), job.orders = c.constant(orders), job.weights = (const uint4 *)c.constant(weights);
  job.keys = c.scratch<Range>(words), job.queries = c.scratch<Range>(s.tokens() * s.groups), job.reaches = c.scratch<Reach>(words), job.slow = c.scratch<u32>(words + 1);

  const Tiles tiles(c.config());
  const i64 longest = roundUp(32 * tiles.longest, BAND), all = s.slots * job.live, n = s.positions;
  const i64 most = std::clamp<i64>(1e9 / 16 * std::stod(c.option("round", "4.2")) / (MODULI * s.own * BAND * longest), 1, s.slots * s.groups);
  auto room = [&](i64 bytes) { return c.scratch<u8>(MODULI * most * bytes); };
  job.b = room(n * STATES), job.c = room(n * STATES), job.values = room(s.own * n * CHANNELS), job.results = room(s.own * n * CHANNELS);
  job.scores = room(BAND * longest), job.seen = room(s.own * BAND * longest);

  return [=, &c, copy = c.constant(&job, 1)]() mutable {
    job.sums.clear(c), job.gated.codes.clear(c);
    if (job.live < s.groups) padScan<<<dim3((s.groups - job.live) * s.own / 2, s.tokens() / 4), 128, 0, c.stream>>>(job, AnyCodes::padsAll(c));
    if (!all) return;
    CUDA(cudaMemsetAsync(job.slow, 0, 4, c.stream));
    measureRows<<<s.tokens(), 256, 0, c.stream>>>(job);
    walk<<<dim3(ceilDiv(job.live * s.own, 32), s.slots), 32, 0, c.stream>>>(job);
    for (job.firstUnit = 0; job.firstUnit < all; job.firstUnit += most) {
      job.units = std::min(most, all - job.firstUnit);
      stateResidues<<<dim3(n / 4, job.units), 256, 0, c.stream>>>(job);
      valueResidues<<<dim3(ceilDiv(n, BAND), ceilDiv(s.own, 2), job.units), 256, 0, c.stream>>>(job);
      for (job.start = 0; job.start < n; job.start += BAND) {
        job.height = std::min<int>(BAND, n - job.start), job.firstKey = 32 * tiles.firstKey(job.start / 32);
        const i64 width = job.width = job.start + job.height - job.firstKey, matrix = job.height * width;
        REQUIRE(width <= longest);
        bf16::ResidueProduct(c, MODULI, job.units).run(job.height, width, STATES, {job.c + job.start * STATES, STATES, n * STATES},
                                                       {job.b + job.firstKey * STATES, STATES, n * STATES}, {job.scores, width, matrix}, c.stream);
        keepSeen<<<dim3(ceilDiv(matrix, 16 * 256), job.units, 2), 256, 0, c.stream>>>(job);
        bf16::ResidueProduct(c, MODULI, job.units * s.own, true).run(job.height, CHANNELS, width, {job.seen, width, matrix}, {job.values + job.firstKey, n, n * CHANNELS},
                                                               {job.results + job.start * CHANNELS, CHANNELS, n * CHANNELS}, c.stream);
      }
      joinAndGate<<<dim3(s.own / 2, n / 4, job.units), 128, 0, c.stream>>>(job, copy);
    }
    scanSlowly<<<16 * c.sms, CHANNELS, 0, c.stream>>>(copy, tiles);
  };
}

}  // namespace exact
