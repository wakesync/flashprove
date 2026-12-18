// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls far_u and far_e (CALLS.md): sums over the rows of a band, for each key. Keys are kept, and a band's rows pass.
//
#include "store.cuh"

#include <optional>

#include "layout.cuh"
#include "chain/units.h"

namespace far {
namespace {

constexpr int OCTAVES = 168, MOST_PIECES = 176, HALF = SIDE / 2, AT_ONCE = 512, FEW_ROWS = SIDE / 8;
constexpr int SHORT = 1024;  // So many rows' terms of u fit 64 bits.
constexpr u32 CURVE_DIFFERS = 0x24;

struct alignas(16) Tile {
  int number, band, block;  // its place in the lot; by position
  int laid;                 // its band's number among those of the lot
};

// For u, the bands of some units with the same keys stand in one line, unit after unit within a band. These are eight of
// them with one block: where their sums go, or -1, and which have that block for their band.
struct alignas(16) Eight {
  int places[8];
  u32 own;
};

// One lot, and some of its units.
struct Lot {
  Held held;
  const Tile *tiles;
  const Eight *eights;  // If g is HALF, a square has two blocks, and a strip two of these, or for e two tiles.
  const int *bands;  // by their number in the lot
  int tileCount, bandCount, room;
  const Unit *units;
  const int *rooms;  // by the units' numbers
  u16 *lines;        // [unit][band][line]
  const u16 *brought;  // [unit][band][row], if the queries lie on the host
  float *starts;     // for u: the gap of a score of 0 plus one octave, by line; a sum of 0 would come out as -0
  u8 *unsafe;        // [unit][band]
  i8 *out;
  i64 n;
  int digits;
  const Strip *strips;
  int stripCount;
  int by[2] = {FINE_BY, COARSE_BY};

  DEVICE i8 *outOf(int unit, int ks) const { return out + (i64)rooms[units[unit].number] * ks * room * held.g; }
  DEVICE void put(i8 *ofUnit, int k, int tile, int key, u128 x) const {
    constexpr u128 HALVES = ~u128(0) / 255 * 128;
    i8 *to = ofUnit + i64(k * room + tile) * held.g + key;
    x = (x + HALVES) ^ HALVES;
    UNROLL for (int d = 0; d < 15; d++) {
      if (d < digits) to[d * n] = x >> 8 * d;
    }
  }
};

// A float so small that its bits count x.
HD float tiny(int x) { return __builtin_bit_cast(float, x < 0 ? 0x80000000 | -x : x); }

// A warp lays a row's fine line, and with BOTH the coarse one after it. Else eight bands take turns, by FEW_ROWS.
template <bool BOTH> __global__ void __launch_bounds__(256) layRows(const Lot lot) {
  const int row = blockIdx.x * 8 + threadIdx.x / 32, lane = threadIdx.x % 32, g = lot.held.g, token = lot.bands[row / g] * g + row % g;
  const Unit u = lot.units[blockIdx.y];
  __shared__ uint2 staged[8][32];
  staged[threadIdx.x / 32][lane] = ((const uint2 *)(lot.brought ? lot.brought + (i64(blockIdx.y) * lot.bandCount * g + row) * HEAD : lot.held.query(u, token)))[lane], __syncwarp();
  const u16 *q = (const u16 *)staged[threadIdx.x / 32];
  const int place = row / g * gridDim.y + blockIdx.y;
  const i64 line = BOTH ? i64(blockIdx.y) * lot.bandCount * g + row : i64(place / 8) * 8 * g + row % g / FEW_ROWS * SIDE + place % 8 * FEW_ROWS + row % FEW_ROWS;
  u32 *out = (u32 *)lot.lines + line * (DEPTH / 2 << BOTH);
  if (!BOTH) lot.starts[line] = tiny(lot.held.top(u, token) * 8 + 1 << CELL);
  for (int w = lane; w < DEPTH / 2 << BOTH; w += 32) {
    const int by = w < DEPTH / 2 ? lot.by[0] : lot.by[1], slot = w % (DEPTH / 2) * 2;
    out[w] = slotOf(q, slot, false, by) | slotOf(q, slot + 1, false, by) << 16;
  }
  if (!lot.held.isSafe(u, token, staged[threadIdx.x / 32][lane])) lot.unsafe[blockIdx.y * lot.bandCount + row / g] = 1;
}

// Adds up number(e, k) over four threads, for thread 2 e + k.
template <class T> DEVICE T gather(auto number) {
  auto trade = [](T low, T high, int lanes) { return (threadIdx.x & lanes ? high : low) + __shfl_xor_sync(~0u, threadIdx.x & lanes ? low : high, lanes); };
  return trade(trade(number(0, 0), number(0, 1), 1), trade(number(1, 0), number(1, 1), 1), 2);
}

// A launch has one unit, and some of each band's rows. Their sums wait in "partial" for those of the next part.
struct ByTile {
  using Product = CutProduct;
  Lot lot;
  int unit, part, shift, count;  // g is SIDE times 2^shift; strips
  bool opens, closes;            // the unit's sums
  i8 *out;
  u64 *partial;
  const Strip *strips;

  DEVICE Strip strip(int number) const { return __builtin_bit_cast(Strip, __ldg((const int4 *)strips + number)); }
  DEVICE int key(int line) const { return keyAt(line) & lot.held.g - 1; }
  template <class T> DEVICE T &kept(int k, int ks, int tile, int key) const { return ((T *)partial)[(i64(tile) * lot.held.g + key) * ks + k]; }
  template <class T> DEVICE void put(int k, int ks, int tile, int key, T sum) const {
    if (!closes) kept<T>(k, ks, tile, key) = sum;
    else lot.put(out, k, tile, key, sum);
  }
};

// ---- u

// Three limbs: their low words, and their high bits side by side.
DEVICE uint4 packed(const Fe *limbs, int g, int m, int octave, int pieces) {
  u64 x[3];
  UNROLL for (int k = 0; k < 3; k++) x[k] = u32(octave) < pieces ? limbs[(k * g + m) * pieces + octave].lo : 0;
  return {u32(x[0]), u32(x[1]), u32(x[2]), u32(x[0] >> 32 | x[1] >> 32 << 11 | x[2] >> 32 << 22)};
}

// The limbs of some rows in all octaves, between zeros.
struct alignas(16) Octaves {
  uint4 at[FEW_ROWS / 2][MOST_PIECES + 2][2];
};

__global__ void layOctaves(const Fe *limbs, int g, int pieces, Octaves *out) {
  const int m = blockIdx.x;
  if (threadIdx.x < MOST_PIECES + 2) out[m / FEW_ROWS].at[m % 16][threadIdx.x][m / 16 % 2] = packed(limbs, g, m, threadIdx.x - 1, pieces);
}

#ifdef __CUDA_ARCH__
DEVICE u32 curveAt(u32 cells, u32 high = 0x47000000) {
  float power;
  asm("ex2.approx.ftz.f32 %0, %1;" : "=f"(power) : "f"((32768.f - 0x1p-9f) - __uint_as_float(__byte_perm(cells, high, 0x7650))));
  return __float_as_uint(power * 0x1p-137f);
}
DEVICE u32 gapOf(i32 sum, float start) { return __float_as_uint(__fmaf_rd(__int_as_float(sum), 0x1p-132f, start)); }
#else
inline u32 curveAt(u32 cells, u32 = 0) { return lround(4096 * exp2(-(cells % 256 + .5) / 256)); }
inline u32 gapOf(i32 sum, float start) {
  const double gap = __builtin_bit_cast(float, sum) * 0x1p17 + start * 0x1p149;
  return gap ? __builtin_bit_cast(u32, tiny(floor(gap))) : 0x80000000;
}
#endif

__global__ void checkCurve(const u32 *curve, volatile u32 *fault) {
  if (curveAt(threadIdx.x) != curve[threadIdx.x]) *fault = CURVE_DIFFERS;
}

// Every pair takes the same steps.
template <bool HALVES> struct SumsOfLimbs : ByTile {
  using Column = float;
  using Table = Octaves;
  using State = Nothing;
  const Octaves *table;
  i64 apart;  // the sums of SHORT rows from those of the next

  DEVICE float column(int line) const { return lot.starts[line + part * SIDE]; }

  struct Sums {
    u64 low[3] = {}, all = 0;
    u32 first = 0, last = 0;

    DEVICE void add(u32 m, uint4 w) { low[0] += (u64)m * w.x, low[1] += (u64)m * w.y, low[2] += (u64)m * w.z, all += (u64)m * w.w, first += m * (w.w & 1023), last += m * (w.w >> 22); }
    DEVICE u64 operator[](int k) const { return low[k] + ((k == 0 ? first : k == 2 ? last : (all - first - ((u64)last << 22)) >> 11) << 32); }
  };

  DEVICE void operator()(Square<SumsOfLimbs> &s, Nothing &) const {
    const Eight &x = lot.eights[HALVES ? 2 * s.strip + s.kept(0) / HALF % 2 : s.strip >> shift];
    const int t = threadIdx.x % 4, m = part * FEW_ROWS + t % 2 * 16, keys[2] = {key(s.kept(0)), key(s.kept(1))};
    const u32 own = x.own >> t / 2, high = 0x47000000 + (s.strip >> 30);  // The latter stays in a register.
    int places[4];
    UNROLL for (int a = 0; a < 4; a++) places[a] = x.places[2 * a + t / 2];
    UNROLL for (int a = 0; a < 4; a++) {
      Sums sums[2];
      UNROLL for (int e = 0; e < 2; e++) {
        u32 gaps[16];
        UNROLL for (int i = 0; i < 16; i++) gaps[i] = gapOf(s.sums[e][16 * a + i], s.columns[16 * a + i]);
        if (own >> 2 * a & 1) {
          UNROLL for (int i = 0; i < 16; i++) gaps[i] = m + i < keys[e] ? ~0u : gaps[i];
        }
        UNROLL for (int i = 0; i < 16; i++) sums[e].add(curveAt(gaps[i], high), *(const uint4 *)((const char *)s.table.at[i] + (min(gaps[i], MOST_PIECES + 1 << CELL) >> 3 & -32 | t % 2 * 16)));
      }
      UNROLL for (int k = 0; k < 3; k++) {
        const u64 sum = (t % 2 ? sums[1][k] : sums[0][k]) + __shfl_xor_sync(~0u, t % 2 ? sums[0][k] : sums[1][k], 1);
        if (places[a] >= 0) atomicAdd((unsigned long long *)&kept<u64>(k, 3, places[a], keys[t % 2]) + part * FEW_ROWS / SHORT * apart, sum);
      }
    }
  }
};

// A block has a tile of a unit.
__global__ void writeLimbs(const Lot lot, const u64 *sums, i64 apart) {
  const int number = lot.tiles[blockIdx.x].number, g = lot.held.g;
  for (int i = threadIdx.x; i < 3 * g; i += 256) {
    u128 sum = 0;
    for (int first = 0; first < g; first += SHORT) sum += sums[((i64(blockIdx.y) * lot.room + number) * g + i % g) * 3 + i / g + first / SHORT * apart];
    lot.put(lot.outOf(blockIdx.y, 3), i / g, number, i % g, sum);
  }
}

struct PlainU {
  const Fe *limbs;
  const u32 *curve;

  DEVICE void operator()(const Lot &lot, int unit, const Tile &x, int key) const {
    const Unit u = lot.units[unit];
    const int g = lot.held.g;
    const Key own(lot.held.key(u, x.block * g + key), true);
    u128 sums[3] = {};
    for (int m = x.band == x.block ? key : 0; m < g; m++) {
      int s[1];
      if (!own.sums<FINE - 3>(lot.held.query(u, x.band * g + m), s)) s[0] = lot.held.scores(u, x.band * g + m, x.block * g + key).x;
      const u32 gap = (lot.held.top(u, x.band * g + m) << CELL + 3) + (-s[0] >> FINE - CELL);
      UNROLL for (int k = 0; k < 3 && gap < OCTAVES << CELL; k++) sums[k] += limbs[(k * g + m) * OCTAVES + (gap >> CELL)].lo * curve[gap % (1 << CELL)];
    }
    UNROLL for (int k = 0; k < 3; k++) lot.put(lot.outOf(unit, 3), k, x.number, key, sums[k]);
  }
};

// ---- e

struct TotalU {
  const Fe *limbs;
  const u32 *curve;
  int pieces;

  DEVICE void operator()(const Lot &lot, int unit, const Tile &x, int key) const {
    const int g = lot.held.g;
    const Unit u = lot.units[unit];
    const Key own(lot.held.key(u, x.block * g + key), true);
    u128 sums[3] = {};
    for (int m = x.band == x.block ? key : 0; m < g; m++) {
      const u16 *q = lot.held.query(u, x.band * g + m);
      const u32 *top = lot.held.longTop(u, x.band * g + m);
      bool usual = top[8] == 2, below = top[8] == 1;
      UNROLL for (int i = 1; i < 8; i++) usual &= top[i] == 0, below &= top[i] == ~0u;
      u32 gap;
      if (i64 s; (usual || below) && own.score(q, s)) {
        gap = min(u64((top[0] - (i64(below) << 32) << CELL + 3) + (-s >> FINE - CELL)), u64(~0u));
      } else {
        const Total::Rests all(lot.held.key(u, x.block * g + key), q);
        gap = all.label(top, 0) - (all.rest + Total::MID + Total::WIDE - 1 >> FINE - CELL);
      }
      UNROLL for (int k = 0; k < 3 && gap < pieces << CELL; k++) sums[k] += limbs[(k * g + m) * pieces + (gap >> CELL)].lo * curve[gap % (1 << CELL)];
    }
    UNROLL for (int k = 0; k < 3; k++) lot.put(lot.outOf(unit, 3), k, x.number, key, sums[k]);
  }
};

// A product's numbers are raised by these, which makes them positive.
constexpr int RAISE_COARSE = 1 << 18, RAISE_REST = 1 << 14;

struct TotalE {
  static constexpr int PUSHES = Total::RUNGS + 2;
  const Fe *t;  // [m][push][t or t'][half]
  u128 *ofRows, *lowered;  // [unit][band of the lot][half]: what doesn't depend on the key; less the raises

  static DEVICE int pushOf(int rung) { return rung + !!rung; }
  DEVICE void operator()(const Lot &lot, int unit, const Tile &x, int key) const {
    const int g = lot.held.g;
    const Unit u = lot.units[unit];
    const Key own(lot.held.key(u, x.block * g + key), true);
    u128 sums[2];
    UNROLL for (int h = 0; h < 2; h++) sums[h] = ofRows[(unit * lot.bandCount + x.laid) * 2 + h];
    for (int m = 0; m < g; m++) {
      const u16 *q = lot.held.query(u, x.band * g + m);
      const Fe *by = t + 4 * PUSHES * m;
      int rest, steps[Total::SIX];
      if (Total::six(own, q, rest, steps)) {
        UNROLL for (int l = 0; l < Total::SIX; l++) sums[0] -= (i128)by[4 * pushOf(l)].lo * steps[l], sums[1] -= (i128)by[4 * pushOf(l) + 1].lo * steps[l];
      } else {
        const Total::Rests all(lot.held.key(u, x.block * g + key), q);
        rest = all.rest;
        for (int l = 0; l <= Total::RUNGS; l++) sums[0] -= (i128)by[4 * pushOf(l)].lo * all.steps[l], sums[1] -= (i128)by[4 * pushOf(l) + 1].lo * all.steps[l];
      }
      UNROLL for (int h = 0; h < 2; h++) sums[h] += (i128)by[4 + h].lo * rest + (x.band == x.block && key > m ? (u128)by[h].lo * Total::OFFSET + by[2 + h].lo : 0);
    }
    UNROLL for (int h = 0; h < 2; h++) lot.put(lot.outOf(unit, 2), h, x.number, key, sums[h]);
  }
};

// A warp has a band and a half.
__global__ void __launch_bounds__(64) addTotalRows(const Lot lot, const TotalE e) {
  const int g = lot.held.g, h = threadIdx.x / 32;
  u128 sum = 0, raises = 0;
  for (int m = threadIdx.x % 32; m < g; m += 32) {
    const Fe *by = e.t + 4 * e.PUSHES * m + h;
    raises += ((u128)by[0].lo + by[4].lo + by[8].lo + by[12].lo) * RAISE_REST + (u128)by[16].lo * RAISE_COARSE;
    const u32 *top = lot.held.longTop(lot.units[blockIdx.y], lot.bands[blockIdx.x] * g + m);
    sum += (u128)by[4].lo * (Total::MID + 1);
    for (int l = 0; l <= Total::RUNGS; l++) sum += (u128)by[4 * e.pushOf(l)].lo * (Total::base(top, l) + (l ? 1 : Total::OFFSET));
  }
  for (u128 *x : {&sum, &raises})
    for (int mask = 16; mask; mask /= 2) *x += (u128)__shfl_xor_sync(~0u, u64(*x >> 64), mask) << 64 | __shfl_xor_sync(~0u, u64(*x), mask);
  const int at = (blockIdx.y * lot.bandCount + blockIdx.x) * 2 + h;
  if (threadIdx.x % 32 == 0) e.ofRows[at] = sum, e.lowered[at] = sum - raises;
}

struct Coins {
  const Fe *t;         // [m][push][t or t'][half]
  int rises[2], offset;  // what d and the lift have besides the reference and the scores
  u128 *later;         // [half][key]: the sum over the rows for which the key is later
  int pushes = 2;

  DEVICE u64 at(int m, int push, int which, int half) const { return t[((m * pushes + push) * 2 + which) * 2 + half].lo; }
};

__global__ void addLater(const Coins coins, int g) {
  const int key = blockIdx.x * 32 + threadIdx.x;
  u128 sum = 0;
#pragma unroll 8
  for (int m = 0; m < min(key, g); m++) sum += (u128)coins.at(m, 0, 0, blockIdx.y) * coins.offset + coins.at(m, 0, 1, blockIdx.y);
  if (key < g) coins.later[blockIdx.y * g + key] = sum;
}

// A warp adds up what doesn't depend on the key, for a band and a half.
__global__ void __launch_bounds__(64) addRows(const Lot lot, const Coins coins, u128 *out) {
  const int g = lot.held.g, half = threadIdx.x / 32;
  u128 sum = 0;
  for (int m = threadIdx.x % 32; m < g; m += 32) {
    const int first = (lot.held.top(lot.units[blockIdx.y], lot.bands[blockIdx.x] * g + m) << CELL + 3) + coins.rises[0] - RAISE_COARSE;
    sum += (i128)coins.at(m, 0, 0, half) * first + (i128)coins.at(m, 1, 0, half) * (coins.rises[1] - RAISE_REST);
  }
  for (int mask = 16; mask; mask /= 2) sum += (u128)__shfl_xor_sync(~0u, u64(sum >> 64), mask) << 64 | __shfl_xor_sync(~0u, u64(sum), mask);
  out[(blockIdx.y * lot.bandCount + blockIdx.x) * 2 + half] = sum;
}

// The coins' words for some rows. Every eighth row is followed by a gap, so that a warp's four rows lie in different banks.
struct alignas(16) Words {
  struct Eight {
    struct {
      double2 ofRest[2];
      uint4 ofCoarse;
    } rows[8];
    uint4 gap;
  } at[AT_ONCE / 8];
};

// The coarse sums take the coins of one push, or none, and the rests those of another.
__global__ void layWords(const Fe *t, int pushes, int ofCoarse, int ofRest, Words *out) {
  const int m = blockIdx.x * 128 + threadIdx.x;
  const Fe *by = t + 4 * pushes * m;
  const u64 a = ofCoarse < 0 ? 0 : by[4 * ofCoarse].lo, b = ofCoarse < 0 ? 0 : by[4 * ofCoarse + 1].lo, c = by[4 * ofRest].lo, d = by[4 * ofRest + 1].lo;
  out[m / AT_ONCE].at[m % AT_ONCE / 8].rows[m % 8] = {{{double(u32(c)), double(c >> 32)}, {double(u32(d)), double(d >> 32)}}, {u32(a), u32(a >> 32), u32(b), u32(b >> 32)}};
}

// Passing lines are fine and coarse in turn. Half of the products are those of doubles so small that their bits count them.
template <bool TOTAL, bool HALVES = false> struct SumsOfLabels : ByTile {
  using Column = Nothing;
  using Table = Words;
  struct State {
    u64 sums[2][4];
    int row;
  };
  const Words *table;
  const u128 *later, *ofRows;
  float ratio, scale;  // in the total program; the latter has the rest's sign

  DEVICE Nothing column(int) const { return {}; }

  DEVICE void operator()(Square<SumsOfLabels> &s, State &state) const {
    if (s.opens) state = {};
    const int half = threadIdx.x % 2, own = key(s.kept(threadIdx.x / 2 % 2));
    const Tile x = HALVES ? ((const Tile *)lot.eights)[2 * s.strip + s.kept(0) / HALF % 2] : lot.tiles[s.strip >> shift];
    u128 more = 0;
    if (s.closes) more = !opens ? kept<u128>(half, 2, x.number, own) : ofRows[x.laid * 2 + half] + (x.band == x.block ? later[half * lot.held.g + own] : 0);
    const Words::Eight *words = s.table.at + state.row + threadIdx.x % 4;
    double rests[2][4] = {};
    UNROLL for (int i = 0; i < 32; i++) {
      const auto w = words[i / 8 * 4].rows[i % 8];
      UNROLL for (int e = 0; e < 2; e++) {
        const float fine = __int_as_float(s.sums[e][2 * i]), coarse = __int_as_float(s.sums[e][2 * i + 1]);
        const double rest = __hiloint2double(0, __float_as_int(fmaf(fmaf(coarse, TOTAL ? ratio : 1 << FINE - CELL, -fine), TOTAL ? scale : 0x1p-125f, tiny(RAISE_REST))));
        const u64 y = __float_as_uint(fmaf(coarse, 0x1p-125f, tiny(RAISE_COARSE)));
        rests[e][0] = fma(rest, w.ofRest[0].x, rests[e][0]), rests[e][1] = fma(rest, w.ofRest[0].y, rests[e][1]);
        rests[e][2] = fma(rest, w.ofRest[1].x, rests[e][2]), rests[e][3] = fma(rest, w.ofRest[1].y, rests[e][3]);
        state.sums[e][0] += y * w.ofCoarse.x, state.sums[e][1] += y * w.ofCoarse.y, state.sums[e][2] += y * w.ofCoarse.z, state.sums[e][3] += y * w.ofCoarse.w;
      }
    }
    UNROLL for (int i = 0; i < 8; i++) state.sums[i / 4][i % 4] += __double_as_longlong(rests[i / 4][i % 4]);
    state.row += HALF / 8;
    if (!s.closes) return;
    more += gather<u64>([&](int e, int h) { return state.sums[e][2 * h]; }) + ((u128)gather<u64>([&](int e, int h) { return state.sums[e][2 * h + 1]; }) << 32);
    if (!HALVES || x.number >= 0) put(half, 2, x.number, own, more);
  }
};

struct PlainE {
  Coins coins;

  DEVICE void operator()(const Lot &lot, int unit, const Tile &x, int key) const {
    const Unit u = lot.units[unit];
    const int g = lot.held.g;
    const Key own(lot.held.key(u, x.block * g + key), true);
    u128 sums[2] = {};
    for (int m = 0; m < g; m++) {
      int both[2];
      const int2 s = own.sums<FINE - 3, CELL - 3>(lot.held.query(u, x.band * g + m), both) ? int2{both[0], both[1]} : lot.held.scores(u, x.band * g + m, x.block * g + key);
      const int first = (lot.held.top(u, x.band * g + m) << CELL + 3) - s.y + coins.rises[0], second = s.x - (s.y << FINE - CELL) + coins.rises[1];
      UNROLL for (int h = 0; h < 2; h++) sums[h] += (i128)coins.at(m, 0, 0, h) * first + (i128)coins.at(m, 1, 0, h) * second;
    }
    UNROLL for (int h = 0; h < 2; h++) lot.put(lot.outOf(unit, 2), h, x.number, key, sums[h] + (x.band == x.block ? coins.later[h * g + key] : 0));
  }
};

// ---- Both

// Works the tiles that the product can't, or all.
template <class Plain> __global__ void __launch_bounds__(128) plainTiles(const Lot lot, const Plain plain, bool all, volatile u32 *fault) {
  for (int i = blockIdx.x; i < lot.tileCount; i += gridDim.x) {
    if (!all && !lot.unsafe[blockIdx.y * lot.bandCount + lot.tiles[i].laid]) continue;
    if (hasStopped(fault)) return;
    for (int key = threadIdx.x; key < lot.held.g; key += 128) plain(lot, blockIdx.y, lot.tiles[i], key);
  }
}

// Brings queries from the host while others are worked.
struct Bringer {
  cudaStream_t stream;
  cudaEvent_t arrived[2], laid[2];

  Bringer() {
    CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
    for (cudaEvent_t *event : {arrived, arrived + 1, laid, laid + 1}) CUDA(cudaEventCreateWithFlags(event, cudaEventDisableTiming));
  }
};

struct Work {
  Card &c;
  const Store &s;
  Lot lot{}, lots[2];  // the latter for units that are near only, or far
  int atOnce, parts;
  bool squares, halves;
  Unit *units;
  std::vector<int> rooms, bands;
  u16 *brought[2] = {};
  u64 *partial;
  int linesOfRow, squaresOfPart;
  Layout layout;
  std::vector<Tile> all;

  struct Lists {
    std::vector<u32> layout;
    std::vector<Tile> tiles[2];
    std::vector<Eight> eights[2][17];  // by the number of units at hand
    std::vector<Tile> twins[2];
    std::vector<Strip> strips[2][17];
  };
  std::shared_ptr<Lists> lists;

  Lists listsOf(const std::vector<u32> &layout) const {
    Lists out{layout};
    const int across = s.g / SIDE, step = s.chunk / s.g;
    for (int far : {0, 1}) {
      for (const Tile &x : all) {
        if (!far && x.band / step != x.block / step) continue;
        if (layout.size() && (layout[x.band] % step || layout[x.band] != layout[x.block / step * step] / step * step)) continue;
        out.tiles[far].push_back(x);
        for (int i = 0; i < across && linesOfRow == 2; i++) out.strips[far][0].push_back({x.block * across + i, x.laid * 2 * across, squaresOfPart, DEPTH});
        if (!halves || linesOfRow == 1) continue;
        std::vector<Tile> &two = out.twins[far];
        if (two.empty() || two.back().laid != x.laid || out.strips[far][0].back().kept != x.block / 2 || two.end()[x.block % 2 - 2].number >= 0)
          two.insert(two.end(), 2, {-1, -1, -2, x.laid}), out.strips[far][0].push_back({x.block / 2, x.laid, 1, DEPTH});
        two.end()[x.block % 2 - 2] = x;
      }
      for (int units = 1; units <= atOnce && linesOfRow == 1 && squares; units++) {
        const Eight none{{-1, -1, -1, -1, -1, -1, -1, -1}};
        std::map<std::pair<int, int>, Eight> found;
        for (const Tile &x : out.tiles[far]) {
          for (int place = x.laid * units; place < (x.laid + 1) * units; place++) {
            Eight &eight = found.try_emplace({place / 8, x.block}, none).first->second;
            if (halves) found.try_emplace({place / 8, x.block ^ 1}, none);
            eight.places[place % 8] = place % units * lot.room + x.number, eight.own |= (x.band == x.block) << place % 8;
          }
        }
        for (const auto &[where, x] : found) {
          out.eights[far][units].push_back(x);
          for (int i = 0; i < across; i++) out.strips[far][units].push_back({where.second * across + i, where.first * parts, 1, DEPTH});
          if (halves && where.second % 2) out.strips[far][units].push_back({where.second / 2, where.first * parts, 1, DEPTH});
        }
      }
    }
    return out;
  }

  Work(Card &c, const Json &j, int linesOfRow, int rowsAtOnce) : c(c), s(c.attached<Store>(j["bufs"]["store"])), linesOfRow(linesOfRow), layout(c, j["bufs"]) {
    const Json &args = j["args"];
    const Buffer &out = c.buffer(j["bufs"]["out"]);
    for (size_t i = 0; i < args["bands"].size(); i++) {
      const int band = s.placeOfBand(args["bands"][i].num()), block = s.placeOfBand(args["blocks"][i].num());
      if (band < 0) continue;
      if (bands.empty() || bands.back() != band) bands.push_back(band);
      all.push_back({int(i), band, block, int(bands.size()) - 1});
    }
    halves = s.g == HALF && s.chunk % SIDE == 0 && !c.config()["total"].flag();
    squares = (s.g % SIDE == 0 || halves) && std::has_single_bit(u32(s.g)) && c.option("pairs") != "plain";
    const i64 ofUnit = squares * bands.size() * s.g * linesOfRow * DEPTH;
    atOnce = std::clamp<i64>((128ll << 20) / (ofUnit + 1), 1, 16);
    if (linesOfRow == 1 && squares) atOnce = std::clamp<i64>((64ll << 20) / (24 * args["bands"].size() * s.g), 1, std::min(atOnce, s.seats));
    const i64 lines = squares * roundUp(atOnce * bands.size(), 8) * s.g * linesOfRow;
    parts = squares * ceilDiv(s.g, rowsAtOnce);
    for (int unit = 0; unit < s.layers * s.seats; unit++) rooms.push_back(out.units ? out.units->before.at(unit) : unit);
    lot = {s, nullptr, nullptr, c.constant(bands), 0, (int)bands.size(), (int)args["bands"].size(), nullptr, c.constant(rooms),
           c.scratch<u16>(lines * DEPTH), nullptr, c.scratch<float>(lines * (linesOfRow == 1)), c.scratch<u8>(atOnce * bands.size()), c.at<i8>(j["bufs"]["out"]), out.n, out.digits};
    squaresOfPart = linesOfRow == 1 || halves ? 1 : 2 * (s.g / SIDE) / std::max(parts, 1), lists = std::make_shared<Lists>(listsOf({}));
    const i64 most = all.size() * atOnce;
    for (int far : {0, 1}) lots[far] = lot, lots[far].tiles = c.scratch<Tile>(all.size()), lots[far].eights = c.scratch<Eight>(most * (halves ? 2 : linesOfRow == 1)), lots[far].strips = c.scratch<Strip>(most * ceilDiv(s.g, SIDE));
    units = c.scratch<Unit>(2 * s.layers * s.seats), partial = c.scratch<u64>(!!parts * (linesOfRow == 1 ? 3ll * atOnce * ceilDiv(s.g, SHORT) : 4) * lot.room * s.g);
    for (u16 *&room : brought) room = squares && s.onHost ? c.scratch<u16>(atOnce * bands.size() * s.g * HEAD) : nullptr;
    REQUIRE(out.digits <= 15);
  }

  // Calls fast(lot, units, count) for some units whose lines are laid.
  template <bool BOTH> void run(const auto &plain, auto fast, bool always = false) const {
    CUDA(cudaMemsetAsync(lot.out, 0, lot.n * lot.digits, c.stream));
    if (const auto now = layout.onHost(c); now != lists->layout) *lists = listsOf(now);
    for (int far : {0, 1}) {
      Lot x = lots[far];
      const std::vector<Unit> &live = s.live[far];
      x.tileCount = lists->tiles[far].size(), c.upload((Tile *)x.tiles, lists->tiles[far]), c.upload(units + far * s.layers * s.seats, live);
      auto countFrom = [&](int first) {
        int count = first < (int)live.size();
        while (count && count < atOnce && first + count < (int)live.size() && (BOTH || live[first + count].family == live[first].family)) count++;
        return count;
      };
      Bringer &b = c.state<Bringer>();
      auto bring = [&](int first, int side) {
        CUDA(cudaEventRecord(b.laid[side], c.stream)), CUDA(cudaStreamWaitEvent(b.stream, b.laid[side]));
        for (int unit = 0; unit < countFrom(first); unit++) {
          for (size_t band = 0, n; band < bands.size(); band += n) {
            for (n = 1; band + n < bands.size() && bands[band + n] == bands[band] + int(n);) n++;
            CUDA(cudaMemcpyAsync(brought[side] + (unit * bands.size() + band) * s.g * HEAD, s.query(live[first + unit], bands[band] * s.g), n * s.g * HEAD * 2, cudaMemcpyDefault, b.stream));
          }
        }
        CUDA(cudaEventRecord(b.arrived[side], b.stream));
      };
      if (brought[0] && x.tileCount) bring(0, 0);
      for (int first = 0, count, before = -1, side = 0; (count = countFrom(first)) && x.tileCount; first += count, side ^= 1) {
        if ((x.brought = brought[side])) bring(first + count, side ^ 1), CUDA(cudaStreamWaitEvent(c.stream, b.arrived[side]));
        if (const int kind = BOTH ? 0 : count; squares && kind != std::exchange(before, kind))
          c.upload((Eight *)x.eights, lists->eights[far][kind]), c.upload((Strip *)x.strips, lists->strips[far][kind]), x.stripCount = lists->strips[far][kind].size();
        if (BOTH && halves && !first) c.upload((Tile *)x.eights, lists->twins[far]);
        x.units = units + far * s.layers * s.seats + first;
        if (squares) {
          CUDA(cudaMemsetAsync(x.unsafe, 0, count * x.bandCount, c.stream));
          layRows<BOTH><<<dim3(x.bandCount * s.g / 8, count), 256, 0, c.stream>>>(x);
          fast(x, &s.live[far][first], count);
        }
        if (!squares && always) fast(x, &s.live[far][first], count);
        plainTiles<<<dim3(std::min(x.tileCount, squares ? 1024 : 4096), count), 128, 0, c.stream>>>(x, plain, !squares, c.fault);
      }
    }
  }

  ByTile share(const Lot &x, int unit, const Unit &u, int part, int ks, int pass = 0, int passes = 1) const {
    return {x, unit, part, ceilLog2(ceilDiv(s.g, SIDE)), x.stripCount, !part && !pass, part + 1 == parts && pass + 1 == passes, x.out + (i64)rooms[u.number] * ks * x.room * s.g, partial, x.strips};
  }
  template <class End> void multiply(const End &end, const Unit &u) const {
    const i64 lines = roundUp((i64)lot.bandCount * (linesOfRow == 1 ? atOnce : 1), linesOfRow == 1 ? 8 : 1) * s.g * linesOfRow, skipped = end.part * squaresOfPart * SIDE;
    Squares<End>::run(c, end, end.count, (Line)s.keys + i64(u.family) * s.pitch * DEPTH, s.pitch, (Line)end.lot.lines + (end.unit * lines + skipped) * DEPTH, lines - skipped, DEPTH);
  }
};

}  // namespace

CALL(far_u) {
  const Work w(c, j, 1, FEW_ROWS);
  const int g = w.s.g, parts = w.parts;
  std::vector<u32> curve;
  for (i64 x : c.config()["curve"].nums()) curve.push_back(x);
  const PlainU plain{c.at<Fe>(j["bufs"]["limbs"]), c.constant(curve)};
  const int pieces = c.buffer(j["bufs"]["limbs"]).n / 3 / g;
  const bool total = c.config()["total"].flag();
  REQUIRE(curve.size() == 1 << CELL && (total || pieces == OCTAVES) && pieces <= MOST_PIECES);
  return [=, &c, tables = c.scratch<Octaves>(parts)] {
    if (parts) checkCurve<<<1, 1 << CELL, 0, c.stream>>>(plain.curve, c.fault), layOctaves<<<g, 192, 0, c.stream>>>(plain.limbs, g, pieces, tables);
    auto fast = [&](const Lot &lot, const Unit *units, int count) {
      const i64 apart = 3ll * count * lot.room * g;
      CUDA(cudaMemsetAsync(w.partial, 0, 8 * apart * ceilDiv(g, SHORT), c.stream));
      for (int part = 0; part < parts; part++) {
        if (w.halves) w.multiply(SumsOfLimbs<true>{w.share(lot, 0, units[0], part, 3), tables + part, apart}, units[0]);
        else w.multiply(SumsOfLimbs<false>{w.share(lot, 0, units[0], part, 3), tables + part, apart}, units[0]);
      }
      writeLimbs<<<dim3(lot.tileCount, count), 256, 0, c.stream>>>(lot, w.partial, apart);
    };
    total ? w.run<false>(TotalU{plain.limbs, plain.curve, pieces}, fast) : w.run<false>(plain, fast);
  };
}

CALL(far_e) {
  const Work w(c, j, 2, AT_ONCE);
  if (c.config()["total"].flag()) {
    // A pass has two neighbours among s, c_0, ..., c_3.
    const int g = w.s.g, parts = w.parts;
    const i64 lines = !!parts * 2ll * w.atOnce * w.lot.bandCount * g * DEPTH;
    const TotalE e{c.at<Fe>(j["bufs"]["t"]), c.scratch<u128>(2 * w.atOnce * w.lot.bandCount), c.scratch<u128>(2 * w.atOnce * w.lot.bandCount)};
    const Coins coins{e.t, {}, Total::OFFSET, c.scratch<u128>(2 * g), e.PUSHES};
    return [=, &c, more = c.scratch<u16>(3 * lines), words = c.scratch<Words>(4 * parts)] {
      addLater<<<dim3(ceilDiv(g, 32), 2), 32, 0, c.stream>>>(coins, g);
      for (int pass = 0; pass < 4 && parts; pass++) layWords<<<g / 128, 128, 0, c.stream>>>(e.t, e.PUSHES, pass == 3 ? 4 : -1, pass < 2 ? 1 - pass : pass, words + pass * parts);
      w.run<true>(e, [&](const Lot &lot, const Unit *units, int count) {
        addTotalRows<<<dim3(lot.bandCount, count), 64, 0, c.stream>>>(lot, e);
        Lot lots[] = {lot, lot, lot, lot};
        for (int pass = 1; pass < 4 && parts; pass++) {
          lots[pass].lines = more + (pass - 1) * lines, lots[pass].by[0] = COARSE_BY + 4 - 4 * pass, lots[pass].by[1] = COARSE_BY - 4 * pass;
          layRows<true><<<dim3(lot.bandCount * g / 8, count), 256, 0, c.stream>>>(lots[pass]);
        }
        for (int i = 0; i < count * 4 * parts; i++) {
          const int unit = i / parts / 4, pass = i / parts % 4;
          w.multiply(SumsOfLabels<true>{w.share(lots[pass], unit, units[unit], i % parts, 2, pass, 4), words + i % (4 * parts), coins.later, e.lowered + 2 * unit * lot.bandCount,
                                  pass ? 16.f : Total::WIDE, pass ? -0x1p-125f : 0x1p-125f}, units[unit]);
        }
      }, true);
    };
  }
  const Json &pushes = c.config()["pushes"];
  const int g = w.s.g, parts = w.parts, mid = c.config()["mid"].num();
  const Coins coins{c.at<Fe>(j["bufs"]["t"]), {int(mid / (1 << FINE - CELL) + pushes[0]["lift"].num()), int(mid + pushes[1]["lift"].num())},
                    (int)c.config()["offset"].num(), c.scratch<u128>(2 * g)};
  return [=, &c, ofRows = c.scratch<u128>(2 * w.atOnce * w.lot.bandCount), words = c.scratch<Words>(parts)] {
    addLater<<<dim3(ceilDiv(g, 32), 2), 32, 0, c.stream>>>(coins, g);
    if (parts) layWords<<<g / 128, 128, 0, c.stream>>>(coins.t, 2, 0, 1, words);
    w.run<true>(PlainE{coins}, [&](const Lot &lot, const Unit *units, int count) {
      addRows<<<dim3(lot.bandCount, count), 64, 0, c.stream>>>(lot, coins, ofRows);
      for (int i = 0; i < count * parts; i++) {
        const int unit = i / parts;
        if (w.halves) w.multiply(SumsOfLabels<false, true>{w.share(lot, unit, units[unit], 0, 2), words, coins.later, ofRows + 2 * unit * lot.bandCount}, units[unit]);
        else w.multiply(SumsOfLabels<false>{w.share(lot, unit, units[unit], i % parts, 2), words + i % parts, coins.later, ofRows + 2 * unit * lot.bandCount}, units[unit]);
      }
    });
  };
}

}  // namespace far
