// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The scan's exact sums.
// A unit is cut into chunks. A token meets the keys of its own chunk one by one. Earlier
// keys reach it through two states: the one that tokens read *now*, and the one that the next bucket reads *later*.
// A token's *level* counts its chunk's jumps so far, those past the next bucket twice.
// Finer weights would pass the states' digits, so x then goes through the states in two parts: its lowest digit, and the others.
#define CUTE_SM90_EXTENDED_MMA_SHAPES_ENABLED
#include "../ints/contract.cuh"
#include "scan.cuh"

namespace super {
namespace {

using cute::_1, cute::_2, cute::_4, cute::_8, cute::_64, cute::_128, cute::get, cute::tuple, floats::turnBytes;

constexpr int CHUNK = 128, QUADS = CHANNELS / 4, SQUARE = CHUNK * CHUNK;
constexpr int WEIGHED = 4, LATER = 6, NOW = 7, BOTH = LATER + NOW;  // digits of x times a far weight, and of the states
static_assert(CHUNK == STATES && WEIGHT.high - BUCKET <= 10);  // x is under 2^20.9, and a state under 2^52.

// Numbers in fours, each known roughly as a double and exactly modulo 2^32.
template <int N> struct Limbs {
  double2 rough[2][N];
  uint4 low[N];

  DEVICE void put(int at, const double *d, const u32 *w) { rough[0][at] = {d[0], d[1]}, rough[1][at] = {d[2], d[3]}, low[at] = {w[0], w[1], w[2], w[3]}; }
  DEVICE void get(int at, double *d, u32 *w) const {
    double2 a = rough[0][at], b = rough[1][at];
    uint4 l = low[at];
    d[0] = a.x, d[1] = a.y, d[2] = b.x, d[3] = b.y, w[0] = l.x, w[1] = l.y, w[2] = l.z, w[3] = l.w;
  }
};

// What a chunk's tokens read from one head's states, in fours. The lowest bytes lie apart.
struct Earlier {
  longlong2 high[2][CHUNK * QUADS];
  u32 low[CHUNK * QUADS];

  static DEVICE u32 at(u32 token, u32 quad) { return (quad / 4 * CHUNK + token) * 4 + quad % 4; }
};

// Some units' work. Plain kernels have a block for each head of the group, chunk and unit.
struct Scan {
  Shape s;
  const void *w;
  Digits<22> x;
  int heads, chunks, firstUnit;
  int first;         // A request on all cards goes in two parts. The second begins a chunk early, for its keys,
  longlong2 *kept;   // and with the states that the first has left.
  i32 *scores;  // by chunk: C . B, on (key, token)
  u32 *levels;
  // By *border* between two chunks: B and the weighed x before it, with key i in column 4 (i % 32) + i / 32; the states;
  // and C after it, and what that reads. The rows lie so that a thread of a product gets all digits of its numbers.
  u8 *b, *weighed, *states, *c;
  Earlier *earlier;

  template <int FINE> DEVICE auto weights() const { return (const Weighing<FINE> *)w; }
  DEVICE int start() const { return (first + blockIdx.y) * CHUNK; }
  DEVICE int group() const { return s.place(firstUnit + blockIdx.z, start()).y; }
  DEVICE int token(int i) const { return s.place(firstUnit + blockIdx.z, start()).x + ::min(i, s.length() - 1 - start()); }
  DEVICE i64 entry(int i, int quad) const { return ((i64)token(i) * s.heads + group() * heads + blockIdx.x) * CHANNELS + 4 * quad; }
  DEVICE i64 chunk() const { return blockIdx.z * chunks + blockIdx.y; }
  DEVICE i64 nextBorder() const { return chunk() - blockIdx.z; }
  DEVICE u32 &level(int chunk, int head, int i) const { return levels[(chunk * heads + head) * CHUNK + i]; }
};

// What a group's heads share, and their levels.
template <int FINE> __global__ void __launch_bounds__(CHUNK) prepareChunk(Scan p, Digits<15> bc) {
  __shared__ int4 b[CHUNK][2 * STATES / 16 + 1];
  const int i = threadIdx.x, lane = i % 32;
  int4 c[2 * STATES / 16];
  UNROLL for (int k = 0; k < 16; k++) {
    const int4 *from = (const int4 *)(bc.p + k / 8 * bc.n + p.s.state(p.token(i), p.group())) + k % 8;
    b[i][k] = __ldg(from), c[k] = __ldg(from + 8);
    if (blockIdx.y) ((int4 *)(p.c + (p.nextBorder() - 1) * 2 * SQUARE))[(i / 8 * 16 + k / 8 * 8 + i % 8) * 8 + k % 8] = c[k];
  }
  for (int head = i / 32; head < p.heads; head += CHUNK / 32) {
    UNROLL for (u32 first = 0, level = 0; first < CHUNK; first += 32) {
      const u32 jump = Weighing<FINE>{__ldg(&p.weights<FINE>()[p.s.word(p.token(first + lane), p.group() * p.heads + head)].note)}.jump();
      level = __shfl_sync(~0u, level, 31) + __popc(__ballot_sync(~0u, jump > 0) << (31 - lane)) + __popc(__ballot_sync(~0u, jump > 1) << (31 - lane));
      p.level(p.chunk(), head, first + lane) = level;
    }
  }
  __syncthreads();

  for (int word = i / 32; word < 64 && blockIdx.y + 1 < p.chunks; word += CHUNK / 32) {
    u32 four[4];
    UNROLL for (int k = 0; k < 4; k++) four[k] = ((const u32 *)b[32 * k + lane])[word];
    turnBytes(four);
    UNROLL for (int k = 0, n = word % 32 * 4; k < 4; k++, n++) {
      ((u32 *)(p.b + p.nextBorder() * 2 * SQUARE))[(n / 32 * 64 + n % 8 * 8 + n / 8 % 4 * 2 + word / 32) * 32 + lane] = four[k];
    }
  }
#pragma unroll 1
  for (int key = 0; key <= (i | 31); key++) {
    i32 part[3] = {};
    UNROLL for (int k = 0; k < 32; k++) {
      const int4 u = b[key][k / 2], v = c[k % 2 * 8 + k / 2 % 8];
      i32 &sum = part[k / 16 + k % 2];
      sum = __dp4a(u.x, v.x, __dp4a(u.y, v.y, __dp4a(u.z, v.z, __dp4a(u.w, v.w, sum))));
    }
    p.scores[p.chunk() * SQUARE + key * CHUNK + i] = key <= i ? part[0] + (part[1] << 8) + (part[2] << 16) : 0;
  }
}

// One head's keys in a chunk.
struct Keys {
  int4 x[CHUNK][QUADS + 1];
  i32 near[CHUNK], far[CHUNK], level[CHUNK];

  template <int FINE> DEVICE void load(const Scan &p) {
    const int i = threadIdx.x, at = p.s.word(p.token(i), p.group() * p.heads + blockIdx.x);
    i32 v[QUADS][4];
    UNROLL for (int k = 0; k < QUADS; k++) p.x.load(p.entry(8 * k + i / QUADS, i % QUADS), v[k]);
    near[i] = p.weights<FINE>()[at].near(), far[i] = p.weights<FINE>()[at].far(), level[i] = p.level(p.chunk(), blockIdx.x, i);
    UNROLL for (int k = 0; k < QUADS; k++) x[8 * k + i / QUADS][i % QUADS] = {v[k][0], v[k][1], v[k][2], v[k][3]};
    __syncthreads();
  }
  DEVICE i32 weight(int key, i32 reader) const {
    const i32 own = near[key], next = far[key];
    return reader == level[key] ? own : reader == level[key] + 1 ? next : 0;
  }
};

// The state "now" is 2^BUCKET times "later" plus a *rest*, whose weights are no larger than far ones.
template <int FINE, bool HIGH> __global__ void __launch_bounds__(CHUNK) weighKeys(Scan p) {
  __shared__ Keys keys;
  keys.load<FINE>(p);
  auto part = [](i32 x) { return !FINE ? x : HIGH ? (x + 128) >> 8 : (i8)x; };
  const int lane = threadIdx.x % 32, last = keys.level[CHUNK - 1];
  const Digits<8 * WEIGHED - 1> out(p.weighed + (p.nextBorder() * p.heads + blockIdx.x) * WEIGHED * SQUARE, SQUARE);
  i32 weights[2][4];
  UNROLL for (int k = 0; k < 4; k++) {
    weights[0][k] = keys.weight(32 * k + lane, last + 1), weights[1][k] = keys.weight(32 * k + lane, last) - (weights[0][k] << BUCKET);
  }
  for (int quad = threadIdx.x / 32; quad < QUADS; quad += CHUNK / 32) {
    int4 x[4];
    UNROLL for (int k = 0; k < 4; k++) x[k] = keys.x[32 * k + lane][quad];
    UNROLL for (int i = 0; i < 8; i++) {
      i32 products[4];
      UNROLL for (int k = 0; k < 4; k++) products[k] = weights[i / 4][k] * part(((i32 *)&x[k])[i % 4]);
      out.store((quad / 2 * 16 + i / 4 * 8 + quad % 2 * 4 + i % 4) * CHUNK + 4 * lane, products);
    }
  }
}

// sum(d, e) is the product of digit d < N of one operand and digit e of the other. This adds those from byte FROM up to byte TO.
template <int N, int FROM, int TO> DEVICE i64 joinDigits(auto sum) {
  auto column = [&](int d) -> i32 { return (d < N ? sum(d % N, 0) : 0) + (d && d <= N ? sum((d + N - 1) % N, 1) : 0); };
  i64 total = 0;
  UNROLL for (int d = FROM; d < TO; d += 2) total += (i64)(column(d) + (column(d + 1) << 8)) << 8 * (d - FROM);
  return total;
}

// A tile has a head's channels and 32 states, and goes through all of a unit's borders.
struct MakeStates {
  using Shape = tuple<tuple<int, int, int>, tuple<int, int, int>, int, tuple<int, int>>;
  using Tile = tuple<tuple<_64, _4, _2>, tuple<_8, _8, _1>, _128>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<tuple<i64, i64, i64>, _1, tuple<i64, i64>>;
  using StrideB = tuple<tuple<i64, i64, cute::_0>, _1, tuple<i64, i64>>;
  using SwizzleA = cute::GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = ints::ListedTiles;
  using Shared = int;  // unused
  struct Own {
    i64 later[8], rest[8];
  };
  Scan p;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread, Shared, Own &own) const {
    const int head = get<0, 2>(tile), unit = get<3, 1>(tile), chunk = unit * p.chunks + get<3, 0>(tile), channel = thread / 4;
    const u32 level = __ldg(&p.level(chunk, head, CHUNK - 1)) + 2 * !(get<3, 0>(tile) + p.first);
    longlong2 *kept = p.kept + (head * 4 + get<1, 1>(tile)) * 8 * 256 + thread;
    UNROLL for (int j = 0; j < 8 && p.first && !get<3, 0>(tile); j++) own.later[j] = kept[256 * j].x, own.rest[j] = kept[256 * j].y;
    u32 words[4][2][4];
    UNROLL for (int j = 0; j < 8; j++) {
      auto added = [&](int rest) { return joinDigits<WEIGHED, 0, WEIGHED + 1>([&](int d, int e) { return sums(32 * d + 4 * j + 2 * rest + e); }); };
      const i64 rest = own.rest[j] = (level == 0 ? own.rest[j] : level == 1 ? own.later[j] : 0) + added(1);
      const i64 later = own.later[j] = (level == 0 ? own.later[j] : 0) + added(0);
      const u128 both = later + (i128((later << BUCKET) + rest) << 8 * LATER) + ~(u128)0 / 255 * 128;
      UNROLL for (int k = 0; k < 4; k++) words[k][j / 4][j % 4] = u32(both >> 32 * k) ^ 0x80808080;
    }
    UNROLL for (int j = 0; j < 8 && p.kept && !p.first && chunk == p.chunks - 2; j++) kept[256 * j] = {own.later[j], own.rest[j]};
    const i64 row = (((i64)chunk - unit) * p.heads + head) * BOTH * CHANNELS + channel / 16 * 16 * BOTH + channel / 2 % 2 * 8 + channel / 4 % 4 * 2 + channel % 2;
    uint2 *out = (uint2 *)(p.states + row * STATES) + 4 * get<1, 1>(tile) + thread % 4;
    UNROLL for (int k = 0; k < 4; k++) {
      turnBytes(words[k][0]), turnBytes(words[k][1]);
      UNROLL for (int d = 0; d < 4 && 4 * k + d < BOTH; d++) out[(4 * k + d) * 2 * STATES] = {words[k][0][d], words[k][1][d]};
    }
  }
};

// A tile has 64 tokens and 16 channels.
struct ReadStates {
  using Shape = tuple<int, int, int, int>;
  using Tile = tuple<_128, cute::Int<16 * BOTH>, _128>;
  using Cluster = tuple<_2, _1, _1>;
  using StrideA = tuple<i64, _1, i64>;
  using StrideB = StrideA;
  using SwizzleA = MakeStates::SwizzleA;
  using Schedule = MakeStates::Schedule;
  using Order = void;
  Scan p;
  cutlass::FastDivmod borders;

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread) const {
    const u32 border = get<3>(tile), quad = 4 * get<1>(tile) + thread % 4, i = 64 * get<0>(tile) + thread / 4;
    const u32 level = __ldg(&p.level(border + borders.div(border) + 1, quad / QUADS, i));
    i64 high[4];
    u32 low = 0;
    UNROLL for (int k = 0; k < 4; k++) {
      auto digit = [&](int d, int e) { return sums(8 * d + k / 2 * 4 + 2 * e + k % 2); };
      auto read = [&](int d, int e) { return !level ? digit(LATER + d, e) : d < LATER ? digit(d, e) : 0; };
      const i64 lower = joinDigits<NOW, 0, 4>(read);
      high[k] = ((joinDigits<NOW, 4, NOW + 1>(read) << 24) + (lower >> 8)) & -i64(level < 2), low |= u32(u8(lower)) << 8 * k;
    }
    Earlier &out = p.earlier[border * p.heads + quad / QUADS];
    const u32 at = out.at(i, quad % QUADS);
    out.high[0][at] = {high[0], high[1]}, out.high[1][at] = {high[2], high[3]}, out.low[at] = low * (level < 2);
  }
};

template <int FINE> using Rest = std::conditional_t<FINE == 0, uint4 *, Digits<Y_CUT + FINE>>;

// What the higher digits of x have added waits in the places of the results.
__global__ void __launch_bounds__(CHUNK) keepEarlier(Scan p, Digits<39> y, Rest<FINER> rest) {
  if (!blockIdx.y) return;
  const Earlier &e = p.earlier[(p.nextBorder() - 1) * p.heads + blockIdx.x];
  const int quad = threadIdx.x % QUADS;
  for (int i = threadIdx.x / QUADS; i < CHUNK; i += CHUNK / QUADS) {
    const u32 at = e.at(i, quad), bytes = e.low[at];
    const longlong2 high[2] = {e.high[0][at], e.high[1][at]};
    i64 upper[4], lower[4];
    UNROLL for (int k = 0; k < 4; k++) upper[k] = ((i64 *)high)[k] >> 24, lower[k] = __byte_perm(bytes, ((i64 *)high)[k], 0x6540 + k);
    y.store(p.entry(i, quad), upper), rest.store(p.entry(i, quad), lower);
  }
}

// A warp takes an early and a late strip of 16 tokens, and 16 keys at a time. A thread has eight tokens and four channels.
template <int FINE> __global__ void __launch_bounds__(CHUNK, 3) addOwnKeys(Scan p, const i64 *skips, Digits<39> y, Rest<FINE> rest) {
  constexpr int CUT = Y_CUT + FINE;
  constexpr double ROUND = 0x1.8p52;  // added to a smaller number, it leaves the nearest integer in the low bits
  __shared__ Keys keys;
  __shared__ Limbs<64> staged[CHUNK / 32];
  if (p.first && !blockIdx.y) return;
  keys.load<FINE>(p);
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, quad = lane / 2;
#pragma unroll 1
  for (int late = 0; late < 2; late++) {
    const int strip = 16 * (late ? 7 - warp : warp), first = strip + lane % 2 * 8;
    const int4 *from = (const int4 *)(p.scores + p.chunk() * SQUARE + lane / 2 * CHUNK + first);
    int4 scores[2] = {from[0], from[1]};
    double rough[8][4] = {}, factor[8];
    u32 low[8][4] = {}, factorLow[8];
    UNROLL for (int i = 0; i < 8 && blockIdx.y; i++) {
      const Earlier &e = p.earlier[(p.nextBorder() - 1) * p.heads + blockIdx.x];
      const u32 at = e.at(first + i, quad), bytes = e.low[at];
      const longlong2 high[2] = {e.high[0][at], e.high[1][at]};
      UNROLL for (int k = 0; k < 4; k++) rough[i][k] = 256. * ((i64 *)high)[k], low[i][k] = __byte_perm(bytes, ((i64 *)high)[k], 0x6540 + k);
      if constexpr (FINE > 0) {
        i64 upper[4], lower[4];
        y.load(p.entry(first + i, quad), upper), rest.load(p.entry(first + i, quad), lower);
        UNROLL for (int k = 0; k < 4; k++) rough[i][k] += 0x1p40 * upper[k] + 256. * lower[k], low[i][k] += (u32)lower[k] << 8;
      }
    }
    UNROLL for (int i = 0; i < 8; i++) {
      const i64 skip = skips[p.s.word(p.token(first + 7), p.group() * p.heads + blockIdx.x) + i - 7];
      const int4 x = keys.x[first + i][quad];
      UNROLL for (int k = 0; k < 4; k++) rough[i][k] += (double)skip * ((i32 *)&x)[k], low[i][k] += (u32)skip * ((i32 *)&x)[k] + u32(1ull << (CUT - 1));
    }
#pragma unroll 1
    for (int key = 0; key <= strip; key += 16) {
      UNROLL for (int i = 0; i < 8; i++) {
        const i32 weight = keys.weight(key + lane / 2, keys.level[first + i]), score = ((i32 *)scores)[i];
        factor[i] = (double)weight * score, factorLow[i] = (u32)weight * score;
      }
      __syncwarp();
      UNROLL for (int i = 0; i < 8; i += 4) staged[warp].put(8 * i + lane, factor + i, factorLow + i);
      __syncwarp();
      if (from += 4 * CHUNK; key < strip) scores[0] = from[0], scores[1] = from[1];
#pragma unroll 2
      for (int k = 0; k < 16; k++) {
        const int4 four = keys.x[key + k][quad];
        const i32 x[4] = {four.x, four.y, four.z, four.w};
        UNROLL for (int i = 0; i < 8; i += 4) staged[warp].get(8 * i + 2 * k + lane % 2, factor + i, factorLow + i);
        UNROLL for (int i = 0; i < 32; i++) rough[i / 4][i % 4] += factor[i / 4] * x[i % 4];
        UNROLL for (int i = 0; i < 32; i++) low[i / 4][i % 4] += factorLow[i / 4] * x[i % 4];
      }
    }
    UNROLL for (int i = 0; i < 8 && p.start() + strip < p.s.length(); i++) {
      u64 cut[4], left[4];
      UNROLL for (int k = 0; k < 4; k++) {
        if constexpr (FINE > 0) {
          const u64 high = bits(fma(rough[i][k] - low[i][k], 0x1p-32, ROUND + (1 << (CUT - 33))));
          cut[k] = high >> (CUT - 32), left[k] = high % (1 << (CUT - 32)) << 32 | low[i][k];
        } else {
          cut[k] = bits(fma(rough[i][k] - low[i][k], 0x1p-32, ROUND)) << (32 - CUT) | low[i][k] >> CUT, low[i][k] %= 1 << CUT;
        }
      }
      const i64 at = p.entry(first, quad) + i * p.s.heads * CHANNELS;
      y.store(at, cut);
      if constexpr (FINE > 0) {
        rest.store(at, left);
      } else {
        rest[at / 4] = {low[i][0], low[i][1], low[i][2], low[i][3]};
      }
    }
  }
}

template <int FINE> Step scan(Card &c, const Json &j) {
  const Json &b = j["bufs"];
  const Shape s(c, j);
  REQUIRE(s.far.chunks ? s.positions % CHUNK == 0 : !FINE);
  const Digits<15> bc(c, b["bc"]);
  const Digits<39> y(c, b["y"]);
  const i64 *skips = c.at<i64>(b["skips"]);
  Rest<FINE> rest;
  if constexpr (FINE > 0) {
    rest = {c, b["rest"]};
  } else {
    rest = c.at<uint4>(b["rest"]);
  }
  Scan p{s, c.at<u32>(b["steps"]), {c, b["x"]}, s.heads / s.groups, (int)ceilDiv(s.length(), CHUNK)};
  const int all = s.units(), parts = s.far.chunks && all == 1 ? 2 : 1, half = p.chunks / 2;
  const int kept = p.heads * 4 * 8 * 256;
  if (parts > 1) p.chunks = half + 1, p.kept = c.scratch<longlong2>(kept * (FINE ? 2 : 1));
  const int most = ceilDiv(all, ceilDiv(all * p.chunks, 4 * c.sms)), stateRows = p.heads * CHANNELS * BOTH;
  const i64 room = most * (p.chunks - 1), weighed = p.heads * WEIGHED * SQUARE;
  p.scores = c.scratch<i32>(most * p.chunks * SQUARE), p.levels = c.scratch<u32>(most * p.chunks * p.heads * CHUNK);
  p.b = c.scratch<u8>(room * 2 * SQUARE), p.c = c.scratch<u8>(room * 2 * SQUARE), p.states = c.scratch<u8>(room * stateRows * STATES);
  p.earlier = c.scratch<Earlier>(room * p.heads), p.weighed = (u8 *)p.earlier;
  std::vector<int4> tiles;
  for (int i = 0; i < 4 * p.heads; i++) tiles.push_back({i / 4, i % 4});
  const int4 *list = c.constant(tiles);

  std::vector<Step> steps;
  for (int turn = 0; turn < all * parts; turn += most) {
    if (parts > 1) p.first = turn * (half - 1), p.chunks = half + turn;
    else p.firstUnit = turn;
    const int units = std::min(most, all - p.firstUnit), borders = p.chunks - 1;
    steps.push_back([=, &c] { prepareChunk<FINE><<<dim3(1, p.chunks, units), CHUNK, 0, c.stream>>>(p, bc); });
    const dim3 blocks(p.heads, p.chunks, units);
    auto throughStates = [&](Scan p, auto weigh) {
      steps.push_back([=, &c] { weigh<<<dim3(p.heads, borders, units), CHUNK, 0, c.stream>>>(p); });
      steps.push_back(ints::Contraction<MakeStates>::prepare(
          c, {p}, {{64, WEIGHED, 2 * p.heads}, {8, 2 * STATES / 8, 1}, CHUNK, {borders, units}},
          (i8 *)p.weighed, {{CHUNK, 64 * CHUNK, 64 * WEIGHED * CHUNK}, {}, {weighed, borders * weighed}},
          (i8 *)p.b, {{CHUNK, 8 * CHUNK, {}}, {}, {2 * SQUARE, borders * 2 * SQUARE}}, {{}, {list, (u32)tiles.size(), (u32)units, (u32)borders, 1}}));
      steps.push_back(ints::Contraction<ReadStates>::prepare(c, {p, borders}, {2 * CHUNK, stateRows, STATES, units * borders},
                                                             (i8 *)p.c, {STATES, {}, 2 * SQUARE}, (i8 *)p.states, {STATES, {}, stateRows * STATES}));
    };
    if constexpr (FINE > 0) {
      Scan high = p;
      if (p.kept) high.kept += kept;
      if (borders) throughStates(high, weighKeys<FINE, true>);
      steps.push_back([=, &c] { keepEarlier<<<blocks, CHUNK, 0, c.stream>>>(p, y, rest); });
    }
    if (borders) throughStates(p, weighKeys<FINE, false>);
    steps.push_back([=, &c] { addOwnKeys<FINE><<<blocks, CHUNK, 0, c.stream>>>(p, skips, y, rest); });
  }
  return [=] {
    for (const Step &step : steps) step();
  };
}

}  // namespace

CALL(super_scan) {
  return byScan(j, [&](auto fine) { return scan<fine>(c, j); });
}

}  // namespace super
