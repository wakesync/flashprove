// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls far_hold, far_take and far_push (CALLS.md). One product makes the labels of several rows, which lie in rings.
// THIRD_PARTY.md lists its byte selectors for MegEngine.
//
#include "store.cuh"
#include "chain/units.h"

namespace far {
namespace {

// The units that are near only, or far. A unit's own tiles come first, unit after unit, and then the others.
struct Group {
  bool far;
  int depth, units, room, pitch;  // rows whose labels are made together; live ones, and at most; cells in a tile
  Unit *list;
  int *alive, *numbers;  // the bands that have pairs, and each band's number among them or -1
  int *starts;           // by number, a band's first tile among a unit's others
  int others, bands, mostTiles;
  u32 *kept, *places;  // by tile: its lot and its number there; where its states lie
  u32 *numberOf;       // by tile, in the total program: its unit x bands + its band's number
  u16 *ring;  // slots of so many squares: first the gaps, then the rests
  u32 apart;
  bool early;  // The next labels are made after a row's first push, which takes two more slots.

  HD i64 cells() const { return i64(units) * tiles() * pitch; }
  HD int tiles() const { return bands + others; }
  HD i64 own(int unit, int band) const { return (i64(unit) * bands + band) * pitch; }
  HD i64 other(int unit, int tile) const { return (i64(units) * bands + i64(unit) * others + tile) * pitch; }
  // The unit of a tile, and its number there.
  DEVICE int2 split(i64 i) const {
    const i64 own = i64(units) * bands;
    return i < own ? int2{int(i / bands), int(i % bands)} : int2{int((i - own) / others), int(bands + (i - own) % others)};
  }
  // The band and block of a unit's tile, in the order own, others.
  DEVICE int2 find(const Held &held, int tile) const {
    if (tile < bands) return {alive[tile], alive[tile]};
    int number = 0;
    for (int step = 1 << 20; step; step /= 2) number += number + step < bands && starts[number + step] <= tile - bands ? step : 0;
    return {alive[number], held.firstBlock(alive[number], far) + tile - bands - starts[number]};
  }
  HD u32 gapsOf(int m) const { return m % (depth + early) * apart; }
  HD u32 restsOf(int m) const { return (depth + early + m % (depth + early + 1)) * apart; }
};

// The rows of a family fill whole squares, in the order band, unit, round.
struct Family {
  int firstRow, firstUnit, units;
};
constexpr int ROWS = SIDE / 2;

struct Cells {
  static constexpr int LOT = 22;  // bits of a tile's number in its lot
  Group groups[2];
  Bin *copies;  // unless the states stay in their lots
  int lots;
};

struct Exact {
  Held held;
  Cells cells;
  int rise;  // mid and the shift

  // Parts 0 and 1 are the groups' own tiles.
  DEVICE Labels operator()(int part, i64 cell, int m) const {
    const Group &x = cells.groups[part % 2];
    const int tile = cell / x.pitch, within = cell % x.pitch, unit = tile / (part < 2 ? x.bands : x.others);
    const auto [band, block] = x.find(held, part < 2 ? tile % x.bands : x.bands + tile % x.others);
    const int above = part < 2 && within > m ? MASKED : 0;
    if (within >= held.g) return {above, rise};
    const int row = band * held.g + m;
    const int2 s = held.scores(x.list[unit], row, block * held.g + within);
    return {above + (held.top(x.list[unit], row) << 3 + CELL) + (-s.x >> FINE - CELL), s.x - (s.y << FINE - CELL) + rise};
  }
};

constexpr int WINDOW = 12288;  // labels that add up in shared memory

// ---- The total program. A tile is *odd* in a round if a product in it is large. In the others, all cells of a band have
// the same labels from push 5 on, so these pushes take only the sum of their states.
struct Climb {
  static constexpr int FIRST = Total::QUICK + 1, COUNT = Total::RUNGS + 2 - FIRST, JOIN = Total::SIX + 1;
  static constexpr int TOGETHER = 6;  // units of a family that are scored with one key
  i64 room;  // of the pool
  u64 *labels;       // by place: those of pushes 0 to 3, or an odd tile's latest
  u16 *fifth, *pool;  // of push 4
  u8 *odd, *wasOdd;  // by tile, in this row and the one before: 1 if it reaches rung 5 at most, else 2
  u32 *low, *list, *wasList;  // a count, and then the tiles of kind 1; of kind 2
  u32 *early;                 // by place in the first list, as far as there is room: the labels of pushes 5 and 6
  u32 *unsafe, *seats;        // a count, and then unit x bands + the band's number; by that number, the unsafe ones from this unit on
  u16 *ofBands;      // [unit][band][COUNT]
  Bin *sums[2], *owed[2];  // by that kind, unit and band: the states' sum, and the factors that they still lack
  volatile u32 *fault;

  DEVICE bool isEarly(u32 number, int pitch) const { return pitch <= 1024 && (number + 1ll) * pitch <= room / 2; }
  DEVICE void put(i64 place, const int (&bases)[Total::QUICK], int above, int rest, const int (&steps)[Total::QUICK], bool later) const {
    int x[Total::QUICK + 1];
    x[Total::QUICK] = above;
    UNROLL for (int k = 1; k <= Total::QUICK; k++) x[Total::QUICK - k] = Total::below(bases[Total::QUICK - k] - steps[Total::QUICK - k], Total::QUICK - k, x[Total::QUICK - k + 1]);
    u32 gap = x[0] + later * Total::OFFSET - (rest + Total::MID + Total::WIDE - 1 >> FINE - CELL);
    if (gap >= (later ? 49664 : Total::FIRST_CLASS)) *fault = ROW_REFUSED, gap = 0;
    labels[place] = gap + later * Total::FIRST_CLASS | u64(rest + Total::MID) << 17 | u64(x[1]) << 32 | u64(x[2]) << 48, fifth[place] = x[3];
  }
};
HD i64 placeOfCell(i64 cell) { return cell / BUNDLE * BUNDLE + cell % 32 * 4 + cell % BUNDLE / 32; }

__global__ void __launch_bounds__(128) climbBands(const Held held, const Group x, const Climb climb, int m, const Bin *factor) {
  const int i = blockIdx.x * 128 + threadIdx.x;
  if (i >= x.units * x.bands) return;
  u16 *labels = climb.ofBands + i64(i) * climb.COUNT;
  for (int k : {0, 1}) climb.owed[k][i] = factor ? climb.owed[k][i] * factor[labels[climb.COUNT - 1]] : Bin{1}, climb.sums[k][i] = Bin{0};
  const u32 *top = held.longTop(x.list[i / x.bands], x.alive[i % x.bands] * held.g + m);
  for (int l = Total::RUNGS, label = 0; l >= Total::QUICK; l--) labels[l - Total::QUICK] = label = l == Total::RUNGS ? Total::base(top, l) : Total::below(Total::base(top, l), l, label);
}

// The tiles of unsafe rows, or all. Units of one family share a key. Odd tiles of the row before have taken their last factors by then.
__global__ void __launch_bounds__(128) climbLabels(const Held held, const Group x, const Climb climb, int m, bool all) {
  __shared__ u32 next[Climb::TOGETHER][1024], kept;
  const int most = held.length / held.g;
  for (i64 k = blockIdx.x; k < (all ? i64(x.units) * x.tiles() : i64(*climb.unsafe) * most); k += gridDim.x) {
    int first, tile;
    u32 units = 1, kinds = 0;
    if (all) {
      first = x.split(k).x, tile = x.split(k).y;
    } else {
      const int number = climb.unsafe[1 + k / most], place = number % x.bands, count = x.alive[place] - held.firstBlock(x.alive[place], x.far);
      if (k % most > count) continue;
      first = number / x.bands, units = climb.seats[number], tile = k % most == count ? place : x.bands + x.starts[place] + k % most;
    }
    if (k / gridDim.x % 64 == 63 && hasStopped(climb.fault)) return;
    const auto [band, block] = x.find(held, tile);
    auto cellOf = [&](int unit) { return tile < x.bands ? x.own(unit, tile) : x.other(unit, tile - x.bands); };
    for (int key = threadIdx.x; key < x.pitch; key += 128) {
      const u16 *line = held.key(x.list[first], block * held.g + min(key, held.g - 1));
      const Key own(line, true);
      for (u32 left = units, turn = 0; left; left &= left - 1, turn++) {
        const int unit = first + __ffs(left) - 1;
        const u16 *q = held.query(x.list[unit], band * held.g + m), *ofBand = climb.ofBands + (unit * x.bands + x.numbers[band]) * climb.COUNT;
        const u32 *top = held.longTop(x.list[unit], band * held.g + m);
        int rest, six[Total::SIX], steps[Total::QUICK], bases[Total::QUICK], above;
        if (!Total::six(own, q, rest, six)) {
          const Total::Rests every(line, q);
          rest = every.rest, above = every.label(top, Total::QUICK), kinds |= 2 << 2 * turn;
          UNROLL for (int l = 0; l < Total::QUICK; l++) six[l] = every.steps[l];
        } else {
          const int sixth = Total::below(Total::base(top, 5) - six[5], 5, ofBand[2]);
          above = Total::below(Total::base(top, 4) - six[4], 4, sixth), kinds |= (six[4] || six[5]) << 2 * turn, next[turn][key % 1024] = above | sixth << 16;
        }
        UNROLL for (int l = 0; l < Total::QUICK; l++) steps[l] = six[l], bases[l] = Total::base(top, l);
        climb.put(placeOfCell(cellOf(unit) + key), bases, above, rest, steps, tile < x.bands && key > m);
      }
    }
    for (u32 left = units, turn = 0; left; left &= left - 1, turn++) {
      const int kind = __syncthreads_or(kinds >> 2 * turn & 2) ? 2 : !!__syncthreads_or(kinds >> 2 * turn & 1), i = cellOf(first + __ffs(left) - 1) / x.pitch;
      if (u32 *list = kind == 2 ? climb.list : climb.low; kind && !threadIdx.x) climb.odd[i] = kind, list[1 + (kept = atomicAdd(list, 1))] = i;
      __syncthreads();
      for (int key = threadIdx.x; kind == 1 && climb.isEarly(kept, x.pitch) && key < x.pitch; key += 128) climb.early[i64(kept) * x.pitch + key] = next[turn][key];
      __syncthreads();
    }
  }
}

// The same by a product. Keys are kept, and sixteen passing lines hold three rows with five lines each.
struct ClimbRow {
  uint2 parts[5];  // first and own square of keys; where the labels lie; the bases; the label above, and whether it is safe
};
constexpr int CLIMB_ROWS = SIDE / 16 * 3;

struct WriteClimb {
  using Product = CutProduct;
  using Column = uint2;
  using Table = Nothing;
  using State = Nothing;

  const Strip *strips;
  const ClimbRow *rows;
  Climb climb;
  int m, across;

  DEVICE Strip strip(int number) const { return strips[number]; }
  DEVICE uint2 column(int line) const { return rows[line / 16 * 3 + min(line % 16 / 5, 2)].parts[line % 16 % 5]; }

  DEVICE void operator()(Square<WriteClimb> &s, Nothing &) const {
    const u32 square = s.kept(0) / SIDE;
    UNROLL for (int row = 0; row < 12; row++) {
      const int i = row / 3 * 16 + row % 3 * 5;
      const uint2 keys = s.columns[i], places = s.columns[i + 1], low = s.columns[i + 2], above = s.columns[i + 3];
      if (!above.y || square < keys.x || square >= keys.y + across) continue;
      const bool own = square >= keys.y;
      const int bases[] = {int(low.x % 65536), int(low.x / 65536), int(low.y % 65536), int(low.y / 65536)};
      UNROLL for (int e = 0; e < 2; e++) {
        auto at = [&](int line) { return __int_as_float(s.sums[e][i + line]); };
        auto whole = [](float x) { return int(__float_as_uint(x + .75f) - 0x3f400000); };
        const int steps[] = {whole(fmaf(at(2), 16, -at(1))), whole(fmaf(at(3), 16, -at(2))), whole(fmaf(at(4), 16, -at(3))), whole(-at(4))};
        const int key = keyAt(s.kept(e) % SIDE);
        climb.put(i64(own ? places.y + square - keys.y : places.x + square - keys.x) * SIDE + placeOfCell(key), bases, above.x, whole(fmaf(at(1), Total::WIDE, -at(0))), steps,
                  own && (square - keys.y) * SIDE + key > m);
      }
    }
  }
};

// A warp takes a row.
__global__ void __launch_bounds__(96) layClimb(const Held held, const Group x, const Climb climb, const Family *families, int m, ClimbRow *rows, u32 *lines) {
  __shared__ uint2 staged[3][32];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, number = blockIdx.x * 3 + warp;
  while (number >= families[1].firstRow) families++;
  const int i = number - families->firstRow, place = i / families->units, unit = families->firstUnit + i % families->units;
  staged[warp][lane] = {};
  if (place < x.bands) {
    const Unit u = x.list[unit];
    const int band = x.alive[place], token = band * held.g + m, across = held.g / SIDE, keys = u.family * (held.pitch / SIDE);
    const bool safe = held.isSafe(u, token, staged[warp][lane] = ((const uint2 *)held.query(u, token))[lane]);
    auto base = [&](int l) { return (u32)Total::base(held.longTop(u, token), l); };
    if (!lane) {
      const int first = unit - (unit - families->firstUnit) % climb.TOGETHER;
      if (!safe && !atomicOr(climb.seats + first * x.bands + place, 1 << unit - first)) climb.unsafe[1 + atomicAdd(climb.unsafe, 1)] = first * x.bands + place;
      rows[number] = {{{u32(keys + held.firstBlock(band, x.far) * across), u32(keys + band * across)}, {u32(x.other(unit, x.starts[place]) / SIDE), u32(x.own(unit, place) / SIDE)},
                       {base(0) | base(1) << 16, base(2) | base(3) << 16}, {climb.ofBands[(unit * x.bands + place) * climb.COUNT], safe}}};
    }
  } else if (!lane) {
    rows[number] = {};
  }
  __syncwarp();
  lines += i64(blockIdx.x * 16 + warp * 5) * (DEPTH / 2);
  for (int w = lane; w < (5 + (warp == 2)) * DEPTH / 2; w += 32) {
    const int line = w / (DEPTH / 2), by = line ? COARSE_BY + 4 - 4 * line : FINE_BY, slot = w % (DEPTH / 2) * 2;
    lines[w] = line < 5 ? slotOf((const u16 *)staged[warp], slot, false, by) | slotOf((const u16 *)staged[warp], slot + 1, false, by) << 16 : 0;
  }
}

DEVICE void add(Bin *to, Bin x) { atomicXor((unsigned long long *)to, x.lo), atomicXor((unsigned long long *)to + 1, x.hi); }

struct Near {
  Bin *sums;
  u32 first, size;
  Bin *out;
  u32 second = 0, more = 0;  // another run, among the last entries

  DEVICE void clear() const {
    for (int i = threadIdx.x; i < size; i += blockDim.x) sums[i] = Bin{0};
    __syncthreads();
  }
  DEVICE void add(u32 label, Bin x) const {
    const u32 place = label - second < more ? label - second + size - more : label - first < size - more ? label - first : size;
    place < size ? addShared(sums, place, x) : far::add(out + label, x);
  }
  DEVICE void flush() const {
    __syncthreads();
    for (int i = threadIdx.x; i < size; i += blockDim.x)
      if (sums[i] != Bin{0}) far::add(out + (i < size - more ? first + i : second + i - (size - more)), sums[i]);
  }
};

DEVICE u32 labelOf(u64 four, u32 fifth, int push) { return push == 4 ? fifth : four >> (push < 2 ? 17 * push : 16 * push) & (push == 0 ? 0x1ffff : push == 1 ? 0x7fff : 0xffff); }

// Pushes 0 to 5, where the last leaves odd tiles to climbTiles. States are stored in every second one.
template <int PUSH> __global__ void __launch_bounds__(1024) climbCells(const Held held, const Group x, const Climb climb, Near window, const Bin *factor, const Bin *earlier, Bin *states) {
  extern __shared__ __align__(16) u32 room[];
  if (PUSH == 0) {  // Each class's window lies round the mean of a sample.
    if (threadIdx.x < 4) room[threadIdx.x] = 0;
    const u32 label = labelOf(climb.labels[(blockIdx.x * 1024ll + threadIdx.x) * 7919 % (threadIdx.x % 2 ? x.cells() : x.other(0, 0))], 0, 0), later = label >= Total::FIRST_CLASS;
    __syncthreads(), atomicAdd(room + later, label), atomicAdd(room + 2 + later, 1), __syncthreads();
    window.more = 2048, window.second = max(room[1] / max(room[3], 1), Total::FIRST_CLASS + 1024) - 1024;
    window.first = min(max(room[0] / max(room[2], 1), 5120) - 5120, Total::FIRST_CLASS - 10240), __syncthreads();
  }
  window.sums = (Bin *)room, window.clear();
  const int lane = threadIdx.x % 32, perTile = x.pitch / BUNDLE;
  for (i64 bundle = blockIdx.x * 32 + threadIdx.x / 32; bundle < x.cells() / BUNDLE; bundle += gridDim.x * 32) {
    const i64 tile = bundle / perTile, at = bundle * 32 + lane;
    const ulonglong2 low = __ldcs((const ulonglong2 *)climb.labels + 2 * at), high = __ldcs((const ulonglong2 *)climb.labels + 2 * at + 1);
    const u64 fours[] = {low.x, low.y, high.x, high.y}, fifths = PUSH > 3 ? __ldcs((const u64 *)climb.fifth + at) : 0;
    Bin state[4], owed{1}, sum{0};
    UNROLL for (int i = 0; i < 4; i++) state[i] = states[bundle * BUNDLE + 32 * i + lane];
    if (PUSH < 2 && climb.wasOdd[tile] < 2) owed = climb.owed[climb.wasOdd[tile]][x.numberOf[tile]];
    UNROLL for (int i = 0; i < 4; i++) {
      if (PUSH % 2 || !PUSH) state[i] = mulLoose(state[i], PUSH < 2 ? owed : earlier[labelOf(fours[i], pick(fifths, i), PUSH - 2)]);
      if (PUSH) state[i] = mulLoose(state[i], factor[labelOf(fours[i], pick(fifths, i), PUSH - 1)]);
      state[i] = tighten(state[i]), sum += state[i];
      if (PUSH % 2) states[bundle * BUNDLE + 32 * i + lane] = state[i];
      if (PUSH < Climb::FIRST) window.add(labelOf(fours[i], pick(fifths, i), PUSH), state[i]);
    }
    if (PUSH < Climb::FIRST) continue;
    if (sum = warpSum(sum); !lane && !climb.odd[tile]) add(climb.sums[0] + x.numberOf[tile], sum);
  }
  window.flush();
}

// The odd tiles' later pushes. Their next labels wait in a pool, as far as it has room. Push 0 stands for the factors of the row's last.
__global__ void __launch_bounds__(256, 2) climbTiles(const Held held, const Group x, const Climb climb, int m, int push, Near window, const Bin *factor, Bin *states) {
  extern __shared__ __align__(16) u32 room[];
  const u32 *list = push ? climb.list : climb.wasList, lows = push && push <= climb.JOIN ? *climb.low : 0;
  if (blockIdx.x >= lows + *list) return;
  window.sums = (Bin *)room, window.clear();
  const i64 cells = i64(*list) * x.pitch;
  const int kept = min(climb.room / (cells + !cells), i64(climb.COUNT)), turn = push && kept ? (push - climb.FIRST) % kept : 0;
  for (u32 k = blockIdx.x; k < lows + *list; k += gridDim.x) {
    const bool low = k < lows;
    const i64 i = low ? climb.low[1 + k] : list[1 + k - lows];
    const bool scores = push && (low ? push < climb.JOIN && !climb.isEarly(k, x.pitch) : !turn);
    if (scores && k / gridDim.x % 64 == 63 && hasStopped(climb.fault)) return;
    const auto [unit, tile] = x.split(i);
    const auto [band, block] = scores ? x.find(held, tile) : int2{};
    const u16 *q = held.query(x.list[unit], band * held.g + m);
    const u32 *top = held.longTop(x.list[unit], band * held.g + m);
    Bin sum{0};
    for (int key = threadIdx.x; key < held.g; key += 256) {
      const i64 cell = i * x.pitch + key, place = placeOfCell(cell);
      const u16 *line = held.key(x.list[unit], block * held.g + key);
      if (push != climb.FIRST) states[cell] *= factor[climb.labels[place]];
      if (sum += states[cell]; !push || (low && push == climb.JOIN)) continue;
      int label;
      if (u16 *pool = climb.pool + i64(k - lows) * x.pitch + key; !low && turn) {
        label = pool[turn * cells];
      } else if (!low) {
        const Total::Rests all(line, q);
        for (int l = Total::RUNGS; l >= push - 1; l--) {
          label = l == Total::RUNGS ? Total::base(top, l) - all.steps[l] : Total::below(Total::base(top, l) - all.steps[l], l, label);
          if (l - push + 1 < kept) pool[(l - push + 1) * cells] = label;
        }
      } else if (int rest, six[Total::SIX]; climb.isEarly(k, x.pitch)) {
        label = climb.early[i64(k) * x.pitch + key] >> 16 * (push - climb.FIRST) & 0xffff;
      } else {
        Total::six(Key(line, true), q, rest, six);
        label = Total::below(Total::base(top, 5) - six[5], 5, climb.ofBands[x.numberOf[i] * climb.COUNT + 2]);
        if (push == climb.FIRST) label = Total::below(Total::base(top, 4) - six[4], 4, label);
      }
      window.add(climb.labels[place] = label, states[cell]);
    }
    if (sum = warpSum(sum); low && push == climb.JOIN && threadIdx.x % 32 == 0) add(climb.sums[1] + x.numberOf[i], sum);
  }
  window.flush();
}

__global__ void numberTiles(const Held held, const Group x) {
  if (const i64 i = blockIdx.x * 256ll + threadIdx.x; i < i64(x.units) * x.tiles()) x.numberOf[i] = x.split(i).x * x.bands + x.numbers[x.find(held, x.split(i).y).x];
}

__global__ void __launch_bounds__(1024) climbSums(int count, const Climb climb, int push, Near window, const Bin *factor) {
  extern __shared__ __align__(16) u32 room[];
  window.sums = (Bin *)room, window.clear();
  for (int i = blockIdx.x * 1024 + threadIdx.x; i < count; i += gridDim.x * 1024) {
    const u16 *label = climb.ofBands + i64(i) * climb.COUNT + push - climb.FIRST;
    Bin sum{0};
    for (int k : {0, 1}) sum += climb.sums[k][i] * (climb.owed[k][i] = push > (k ? climb.JOIN : climb.FIRST) ? climb.owed[k][i] * factor[label[-1]] : Bin{1});
    window.add(*label, sum);
  }
  window.flush();
}

__global__ void plainLabels(const Exact *exact, int group, int m) {
  const Group &x = exact->cells.groups[group];
  const i64 i = blockIdx.x * 256ll + threadIdx.x, edge = x.other(0, 0), cell = i / BUNDLE * BUNDLE + cellAt(i % BUNDLE);
  if (i >= x.cells()) return;
  const Labels labels = (*exact)(group + 2 * (i >= edge), cell - (i >= edge) * edge, m);
  auto at = [&](i64 slot) -> u16 & { return x.ring[slot * SIDE + i]; };
  at(x.gapsOf(m)) = min(u32(labels.gap), LONG), at(x.restsOf(m)) = min(u32(labels.rest), LONG);
}

// What the product's end needs of a row, in bundles of keys and of labels.
struct alignas(16) Row {
  int first, own, end;
  u32 others, owns, toRests;  // places in the ring
  u32 start;  // A gap is this plus the product's cells.
  int m;      // or -1 if the product can't be trusted
};

struct WriteLabels {
  using Product = CutProduct;
  using Column = Nothing;
  using Table = Nothing;
  using State = Row;

  const Strip *strips;
  const Row *rows;
  uint4 *ring;
  float rise;  // 3 / 4, whose last bit counts 2^-24, plus the rests' rise

  DEVICE Strip strip(int number) const { return strips[number]; }
  DEVICE Nothing column(int) const { return {}; }

  DEVICE void operator()(Square<WriteLabels> &s, Row &row) const {
    if (s.opens) row = rows[s.kept(0) / 16 * 8 + s.kept(0) % 8];
    UNROLL for (int eight = 0; eight < 8; eight++) {
      const int bundle = s.passing(0) / SIDE * 2 + eight / 4, p = threadIdx.x % 4;
      if (bundle < row.first || bundle >= row.end) continue;
      const bool own = bundle >= row.own;
      const u32 at = own ? row.owns + bundle - row.own : row.others + bundle - row.first;
      uint4 *toGaps = ring + i64(at) * (BUNDLE / 8) + p + eight % 4 * 4, *toRests = toGaps + i64(row.toRests) * (SIDE / 8);
      const int seen = row.m - (bundle - row.own) * BUNDLE - 2 * p;
      u32 gap[8], rest[8];
      UNROLL for (int j = 0; j < 8; j++) {
        const int i = 8 * eight + j;
        gap[j] = row.start + cellsOf(s.sums[0][i]);
        if (own) gap[j] += cellAt(eight % 4 * 32 + j) > seen ? MASKED : 0;
        gap[j] = min(gap[j], LONG);
        rest[j] = __float_as_uint(fmaf(__int_as_float(s.sums[1][i]), 1 << FINE - CELL, -__int_as_float(s.sums[0][i])) + rise);
      }
      auto four = [&](const u32(&x)[8]) {
        return row.m < 0 ? uint4{~0u, ~0u, ~0u, ~0u}
                         : uint4{__byte_perm(x[0], x[1], 0x5410), __byte_perm(x[2], x[3], 0x5410), __byte_perm(x[4], x[5], 0x5410), __byte_perm(x[6], x[7], 0x5410)};
      };
      __stcs(toGaps, four(gap)), __stcs(toRests, four(rest));
    }
  }
};

// Queries in host memory come ahead of their labels, eight rows of every band at a time.
struct Brought {
  u16 *rows;
  i64 bands;  // of all units

  HD u16 *at(i64 band, int m) const { return rows + ((m / 8 % 3 * bands + band) * 8 + m % 8) * HEAD; }
};

// A block lays the fine and the coarse lines of eight rows.
__global__ void __launch_bounds__(DEPTH) layRows(const Held held, const Group x, const Family *families, int m, const Brought brought, Row *rows, uint4 *lines) {
  __shared__ alignas(8) u16 staged[8][HEAD + 4];
  const int warp = threadIdx.x / 32, lane = threadIdx.x % 32, number = blockIdx.x * 8 + warp;
  while (blockIdx.x * 8 >= families[1].firstRow) families++;
  const int i = number - families->firstRow, place = i / x.depth / families->units, unit = families->firstUnit + i / x.depth % families->units;
  m += i % x.depth;
  if (warp < 8 && (place >= x.bands || m < 0 || m >= held.g)) {
    ((uint2 *)staged[warp])[lane] = {}, rows[number] = {};
  } else if (warp < 8) {
    const Unit u = x.list[unit];
    const int band = x.alive[place], token = band * held.g + m, across = held.g / BUNDLE, keys = u.family * (held.pitch / BUNDLE);
    const uint2 four = ((uint2 *)staged[warp])[lane] = ((const uint2 *)(brought.rows ? brought.at(u.room * held.bands() + band, m) : held.query(u, token)))[lane];
    const bool safe = held.isSafe(u, token, four);
    auto inRing = [&](i64 cell) { return u32(cell / BUNDLE + 2 * x.gapsOf(m)); };
    if (lane == 0)
      rows[number] = {keys + held.firstBlock(band, x.far) * across, keys + band * across, keys + (band + 1) * across,
                      inRing(x.other(unit, x.starts[place])), inRing(x.own(unit, place)), u32(x.restsOf(m) - x.gapsOf(m)),
                      (held.top(u, token) << 3 + CELL) - ZERO, safe ? m : -1};
  }
  __syncthreads();
  // Lifted numbers stay normal, so the coarse line is the fine one with smaller exponents.
  u32 fine[4], coarse[4];
  UNROLL for (int k = 0; k < 8; k++) {
    const u32 a = slotOf(staged[threadIdx.x / (DEPTH / 8)], threadIdx.x % (DEPTH / 8) * 8 + k, false, FINE_BY), b = a & 0x7f80 ? a + 128 * (COARSE_BY - FINE_BY) : a;
    fine[k / 2] = k % 2 ? fine[k / 2] | a << 16 : a, coarse[k / 2] = k % 2 ? coarse[k / 2] | b << 16 : b;
  }
  lines += i64(blockIdx.x) * 2 * DEPTH + threadIdx.x;
  lines[0] = {fine[0], fine[1], fine[2], fine[3]}, lines[DEPTH] = {coarse[0], coarse[1], coarse[2], coarse[3]};
}

// A warp takes a line.
__global__ void __launch_bounds__(256) layKeys(const Held held, int family, const u16 *k, const int *slots) {
  const int line = blockIdx.x * 8 + threadIdx.x / 32, lane = threadIdx.x % 32, token = min(keyAt(line), held.tokens - 1);
  u32 *out = (u32 *)(held.keys + (i64(family) * held.pitch + line) * DEPTH);
  if (slots[token / held.chunk] < 0) return;
  const u16 *x = k + i64(slots[token / held.chunk] * held.chunk + token % held.chunk) * HEAD;
  auto slot = [&](int i) { return slotOf(x, i, true, 0) | (i % 16 < 15 && i < 273 ? x[(i / 16 * 15 + i % 16) / 2] : 0); };  // with subnormal numbers
  for (int w = lane; w < DEPTH / 2; w += 32) out[w] = slot(2 * w) | slot(2 * w + 1) << 16;
  float square = 0;
  for (int d = lane; d < HEAD; d += 32) square += fromBits(x[d]) * fromBits(x[d]);
  for (int mask = 16; mask; mask /= 2) square += __shfl_xor_sync(~0u, square, mask);
  if (lane == 0) atomicMax((u32 *)&held.longestFor(family, token), __float_as_uint(square));
}

// A block takes 256 keys.
__global__ void __launch_bounds__(HEAD) findLargest(const Held held, int family, const u16 *k, const int *slots) {
  const int first = blockIdx.x * SIDE;
  for (int token = first, end; token < min(first + SIDE, held.tokens); token = end) {
    const int slot = slots[token / held.chunk];
    u32 most = 0;
    end = min(first + SIDE, (token / held.chunk + 1) * held.chunk);
    for (int i = token; i < end && slot >= 0; i++) most = max(most, k[i64(slot * held.chunk + i % held.chunk) * HEAD + threadIdx.x] & 0x7fff);
    atomicMax((u32 *)held.largest + (family * (held.tokens / held.chunk) + held.owners[token / held.chunk]) * HEAD + threadIdx.x, most << 16);
  }
}

// A warp takes a row.
__global__ void __launch_bounds__(256) keepRows(const Held held, int room, const uint2 *q, const u32 *tops, const int *slots) {
  const int token = blockIdx.x * 8 + threadIdx.x / 32, from = slots[token / held.chunk] * held.chunk + token % held.chunk;
  if (from < 0) return;
  ((uint2 *)held.q)[(i64(room) * held.tokens + token) * 32 + threadIdx.x % 32] = q[i64(from) * 32 + threadIdx.x % 32];
  if (const int n = held.topWords, i = threadIdx.x % 32; i < n) held.tops[(i64(room) * held.tokens + token) * n + i] = tops[from * n + i];
}

// A block takes a tile of a unit.
__global__ void takeStates(const Held held, const Group x, const Bin *states, const int *rooms, const int2 *tiles, u32 lot, Bin *copies, u32 before) {
  const auto [band, block] = tiles[blockIdx.x];
  if (band < 0 || x.numbers[band] < 0) return;
  const int first = held.firstBlock(band, x.far), place = x.numbers[band];
  if (block < first || block > band) return;
  const i64 cell = block == band ? x.own(blockIdx.y, place) : x.other(blockIdx.y, x.starts[place] + block - first);
  const u32 number = rooms[x.list[blockIdx.y].number] * gridDim.x + blockIdx.x;
  x.kept[cell / x.pitch] = lot << Cells::LOT | number, x.places[cell / x.pitch] = before + cell / 16;
  for (int i = threadIdx.x; copies && i < x.pitch; i += blockDim.x) copies[16ll * before + cell + i] = i < held.g ? states[i64(number) * held.g + i] : Bin{0};
}

__global__ void findStates(const Group x, const u32 *lots) {
  if (const i64 i = blockIdx.x * 256ll + threadIdx.x; i < i64(x.units) * x.tiles()) x.places[i] = lots[x.kept[i] >> Cells::LOT] + x.kept[i] % (1 << Cells::LOT) * (x.pitch / 16);
}

// A group's families take turns. In each row one *cohort* of them makes the labels of its next rows, beside the lines
// between two pushes. Its blocks are short, so that those lines needn't wait long for room.
struct Labeller {
  struct Cohort {
    int rows, strips, firstFamily, firstStrip;
  };
  struct Lane {
    int sms;
    cudaStream_t stream;
  };
  int mostRows, mostStrips;
  std::vector<Cohort> cohorts;
  Family *families;
  Strip *strips;
  Row *rows;
  uint4 *lines;

  void plan(Card &c, const Store &s, const Group &x) {
    const std::vector<Unit> &units = s.live[x.far];
    // Short strips, with those of the same keys next to each other, fetch a key from memory once.
    const int longest = x.far ? 2 : 8;
    std::vector<Family> all;
    std::vector<Strip> list;
    cohorts.clear();
    for (int turn = 0, unit = 0; turn < x.depth; turn++) {
      Cohort own{0, 0, (int)all.size(), (int)list.size()};
      for (int n; unit < x.units && 2 * unit * x.depth < (2 * turn + 1) * x.units + (turn + 1 == x.depth) * x.units; unit += n) {
        const int family = units[unit].family;
        n = std::ranges::count(units, family, &Unit::family);
        all.push_back({own.rows, unit, n});
        for (int row = 0, rows = x.bands * n * x.depth; row < rows; row += ROWS, own.rows += ROWS) {
          const int end = ceilDiv((s.alive[(std::min(row + ROWS, rows) - 1) / x.depth / n] + 1) * s.g, SIDE);
          for (int first = s.firstBlock(s.alive[row / x.depth / n], x.far) * s.g / SIDE; first < end; first += longest)
            list.push_back({own.rows / ROWS, family * s.pitch / SIDE + first, std::min(longest, end - first), DEPTH});
        }
      }
      std::stable_sort(list.begin() + own.firstStrip, list.end(), [&](const Strip &a, const Strip &b) { return a.first / longest < b.first / longest; });
      all.push_back({own.rows}), own.strips = list.size() - own.firstStrip, cohorts.push_back(own);
      REQUIRE(own.rows <= mostRows);
    }
    REQUIRE(list.size() <= mostStrips);
    c.upload(families, all), c.upload(strips, list);
  }

  // The rows from m on.
  void run(cudaStream_t stream, const Store &s, const Group &x, int m, const Brought &brought, int rise, int squares) const {
    const Cohort &own = cohorts[(m + x.depth) % x.depth];
    if (!own.rows) return;
    layRows<<<own.rows / 8, DEPTH, 0, stream>>>(s, x, families + own.firstFamily, m, brought, rows, lines);
    const WriteLabels end{strips + own.firstStrip, rows, (uint4 *)x.ring, .75f + rise * 0x1p-24f};
    const Lane lane{2 * (int)ceilDiv(own.strips, std::max(squares / (x.far ? 2 : 6), 1)), stream};
    Squares<WriteLabels>::run(lane, end, own.strips, (Line)lines, 2 * own.rows, (Line)s.keys, s.families.back() * s.pitch, DEPTH);
  }
};

struct Aside {
  cudaStream_t stream, fetching;
  cudaEvent_t pushed, made, marks[2], fetched[3];
  mutable float spent[2];  // ms in both pushes, for --say

  Aside() {
    for (cudaEvent_t &mark : marks) CUDA(cudaEventCreate(&mark));
    CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking)), CUDA(cudaStreamCreateWithFlags(&fetching, cudaStreamNonBlocking));
    for (cudaEvent_t &mark : fetched) CUDA(cudaEventCreateWithFlags(&mark, cudaEventDisableTiming));
    CUDA(cudaEventCreateWithFlags(&pushed, cudaEventDisableTiming)), CUDA(cudaEventCreateWithFlags(&made, cudaEventDisableTiming));
  }
};

struct Rings {
  Labeller labellers[2];
  Brought brought;
  Factors *ofRests;
  Bin *ofGaps;
  Exact *exact;
  Round *round;
  u32 *tasksTaken, *lots;
  std::vector<u32> found;  // where the lots lay when the states were last looked up
  Copies *copies;
};

// The total program's pushes.
struct Ladder {
  Climb climbs[2];
  u8 *odd[2][2];  // by group, for even and odd rows
  u32 *lists[2][2];
  Bin *earlier;  // the factors of the push before the last
  Family *families[2];
  Strip *strips[2];
  ClimbRow *rows;
  u32 *lines;
  int rowCount[2], stripCount[2], mostStrips;

  void plan(Card &c, const Store &s, const Group &x) {
    std::vector<Family> all;
    std::vector<Strip> list;
    int rows = 0;
    for (int unit = 0, n, across = s.g / SIDE; unit < x.units; unit += n) {
      const int family = s.live[x.far][unit].family;
      n = std::ranges::count(s.live[x.far], family, &Unit::family), all.push_back({rows, unit, n});
      for (int block = 0, from = 0, to = 0; block < s.bands(); block++) {
        while (from < x.bands && s.alive[from] < block) from++;
        for (to = std::max(to, from); to < x.bands && s.firstBlock(s.alive[to], x.far) <= block;) to++;
        for (int i = 0; i < across && from < to; i++)
          list.push_back({family * s.pitch / SIDE + block * across + i, (rows + from * n) / CLIMB_ROWS, (rows + to * n - 1) / CLIMB_ROWS - (rows + from * n) / CLIMB_ROWS + 1, DEPTH});
      }
      rows += roundUp(x.bands * n, CLIMB_ROWS);
    }
    all.push_back({rowCount[x.far] = rows}), stripCount[x.far] = list.size();
    c.upload(families[x.far], all), c.upload(strips[x.far], list);
  }
};

Step climbing(Card &c, const Json &j) {
  const Json &bufs = j["bufs"];
  const Store &s = c.attached<Store>(bufs["store"]);
  Cells &cells = c.attached<Cells>(bufs["cells"]);
  Ladder &l = c.attached<Ladder>(bufs["rings"]);
  const int m = j["args"]["m"].num(), push = j["args"]["i"].num();
  const bool plain = s.g % SIDE || c.option("pairs") == "plain";
  REQUIRE(c.sizing || cells.copies);
  if (!l.rows) {
    Keeper k{c, bufs["rings"]};
    const i64 rows = i64(std::max(cells.groups[0].room, cells.groups[1].room)) * s.bands() + (s.families.back() + 1) * CLIMB_ROWS;
    k.place(l.earlier, 1 << 17), k.place(l.rows, rows + CLIMB_ROWS), k.place(l.lines, !plain * rows / 3 * 16 * DEPTH / 2);
    for (Group &x : cells.groups) {
      Climb &climb = l.climbs[x.far];
      const i64 tiles = i64(x.room) * x.mostTiles, n = i64(x.room) * s.bands();
      k.place(climb.labels, tiles * x.pitch), k.place(climb.fifth, tiles * x.pitch), k.place(l.odd[x.far][0], tiles), k.place(l.odd[x.far][1], tiles), k.place(x.numberOf, tiles);
      k.place(l.lists[x.far][0], tiles + 1), k.place(l.lists[x.far][1], tiles + 1);
      k.place(climb.ofBands, n * Climb::COUNT), k.place(climb.sums[0], n), k.place(climb.sums[1], n), k.place(climb.owed[0], n), k.place(climb.owed[1], n), k.place(climb.unsafe, n + 1), k.place(climb.seats, n), climb.fault = c.fault;
      climb.room = std::min<i64>(tiles * x.pitch * Climb::COUNT, std::stod(c.option("pool", "0.5")) * 1.25e8), k.place(climb.pool, climb.room);
      k.place(climb.early, climb.room / 2), k.place(climb.low, tiles + 1);
      k.place(l.families[x.far], s.families.back() + 1), k.place(l.strips[x.far], s.families.back() * s.pitch / SIDE);
    }
  }
  // Where factors are read at random, the card's cache needs room.
  const u32 size = push == 0 ? WINDOW : push == Climb::FIRST ? 0 : 7168, isWide = push == 1 || push == Total::RUNGS + 1;
  const Near window{nullptr, isWide * (Total::MID - size / 2), size, c.at<Bin>(bufs["out"])}, wide{nullptr, isWide * (Total::MID - 2304u), 4608, window.out};
  const auto kernel = std::array{climbCells<0>, climbCells<1>, climbCells<2>, climbCells<3>, climbCells<4>, climbCells<5>}[std::min(push, Climb::FIRST)];
  for (const void *one : {(const void *)kernel, (const void *)climbSums, (const void *)climbTiles}) CUDA(cudaFuncSetAttribute(one, cudaFuncAttributeMaxDynamicSharedMemorySize, 16 * WINDOW));
  const i64 factorBytes = push == 2 || push == 4 ? c.buffer(bufs["factor"]).bytes : 0;
  REQUIRE(factorBytes <= sizeof(Bin) << 17);

  return [=, &c, &s, &cells, &l, bytes = c.buffer(bufs["out"]).bytes, factor = bufs.has("factor") ? c.at<Bin>(bufs["factor"]) : nullptr] {
    CUDA(cudaMemsetAsync(window.out, 0, bytes, c.stream));
    for (const Group &x : cells.groups) {
      if (!x.units) continue;
      Bin *states = cells.copies + x.far * cells.groups[0].cells();
      const i64 tiles = i64(x.units) * x.tiles();
      Climb climb = l.climbs[x.far];
      climb.odd = l.odd[x.far][m % 2], climb.wasOdd = l.odd[x.far][1 - m % 2], climb.list = l.lists[x.far][m % 2], climb.wasList = l.lists[x.far][1 - m % 2];
      if (!push && !m) {
        numberTiles<<<ceilDiv(tiles, 256), 256, 0, c.stream>>>(s, x), CUDA(cudaMemsetAsync(climb.wasOdd, 0, tiles, c.stream)), CUDA(cudaMemsetAsync(climb.wasList, 0, 4, c.stream));
        if (!plain) l.plan(c, s, x);
      }
      if (!push) {
        climbTiles<<<3 * c.sms, 256, 16 * wide.size, c.stream>>>(s, x, climb, m, 0, wide, factor, states), CUDA(cudaMemsetAsync(climb.odd, 0, tiles, c.stream));
        CUDA(cudaMemsetAsync(climb.list, 0, 4, c.stream)), CUDA(cudaMemsetAsync(climb.low, 0, 4, c.stream)), CUDA(cudaMemsetAsync(climb.unsafe, 0, 4, c.stream));
        CUDA(cudaMemsetAsync(climb.seats, 0, 4 * x.units * x.bands, c.stream));
        climbBands<<<ceilDiv(x.units * x.bands, 128), 128, 0, c.stream>>>(s, x, climb, m, factor);
        if (!plain) {
          layClimb<<<l.rowCount[x.far] / 3, 96, 0, c.stream>>>(s, x, climb, l.families[x.far], m, l.rows, l.lines);
          Squares<WriteClimb>::run(c, {l.strips[x.far], l.rows, climb, m, s.g / SIDE}, l.stripCount[x.far], (Line)s.keys, s.families.back() * s.pitch, (Line)l.lines, l.rowCount[x.far] / 3 * 16, DEPTH);
        }
        climbLabels<<<16 * c.sms, 128, 0, c.stream>>>(s, x, climb, m, plain);
      }
      if (push <= Climb::FIRST) kernel<<<c.sms, 1024, 16 * size, c.stream>>>(s, x, climb, window, factor, l.earlier, states);
      if (push < Climb::FIRST) continue;
      climbTiles<<<3 * c.sms, 256, 16 * wide.size, c.stream>>>(s, x, climb, m, push, wide, factor, states);
      climbSums<<<ceilDiv(x.units * x.bands, 4096), 1024, 16 * wide.size, c.stream>>>(x.units * x.bands, climb, push, wide, factor);
    }
    if (factorBytes) CUDA(cudaMemcpyAsync(l.earlier, factor, factorBytes, cudaMemcpyDeviceToDevice, c.stream));
  };
}

}  // namespace

CALL(far_hold) {
  const Json &bufs = j["bufs"];
  auto number = [&](const char *name) -> int { return c.config()[name].num(); };
  Store &s = c.attached<Store>(bufs["store"]);
  const bool opens = !s.tokens;
  if (opens) {
    s.layers = j["args"]["layers"].num(number("layers")), s.seats = number("heads") / c.cards, s.sources = c.config()["own_sources"].num(s.seats);
    s.chunk = number("positions"), s.length = number("length"), s.tokens = c.cards * number("slots") * s.chunk;
    s.g = j["args"]["g"].num(), s.pitch = roundUp(s.tokens, SIDE);
    REQUIRE(s.g > 0 && s.chunk % s.g == 0 && s.length % s.chunk == 0 && s.tokens % s.length == 0 && !(s.g & s.g - 1));
    s.rooms = roomsOf(c, "near", s.seats, j["args"]["first"].num(), s.layers), s.mayBeFar = roomsOf(c, "far", s.seats, j["args"]["first"].num(), s.layers);
    for (i64 chunk : c.config()["chunks"].nums()) s.chunks.push_back(chunk);
    REQUIRE(s.chunks.size() * s.chunk == s.tokens && s.chunk % 8 == 0);
    int families = 0;
    for (int layer = 0; layer < s.layers; layer++) {
      bool any = false;
      for (int unit = layer; unit < s.layers * s.seats; unit += s.layers)
        if (s.rooms[unit] >= 0) any = true, s.counts[s.mayBeFar[unit] >= 0]++;
      s.families.push_back(families), families += any * s.sources;
    }
    const bool onHost = s.onHost = c.option("queries", s.tokens > 1 << 17 || (s.length >= 1 << 16 && c.config()["total"].flag()) ? "host" : "card") == "host";
    Keeper k{c, bufs["store"]};
    const i64 rows = i64(s.counts[0] + s.counts[1]) * s.tokens;
    if (onHost) {
      struct Room {  // Runs take turns in it.
        i64 most = 0;
        u16 *p = nullptr;
      } &room = c.state<Room>();
      room.most = std::max(room.most, rows * HEAD * 2), s.q = room.p = room.p ? room.p : (u16 *)c.hostRoom(room.most);
    } else k.place(s.q, rows * HEAD);
    s.topWords = c.config()["total"].flag() ? Total::WORDS : 1, k.place(s.tops, rows * s.topWords), k.place(s.keys, i64(families) * s.pitch * DEPTH), k.place(s.longest, families * s.chunks.size());
    k.place(s.owners, s.chunks.size());
    if (s.topWords > 1) k.place(s.largest, families * s.chunks.size() * HEAD), s.largest += !s.largest;
    s.families.push_back(families);
  }
  const int layer = j["args"]["layer"].num();
  const std::vector<i64> own = c.config()["chunks"].nums();
  const i64 tokens = own.size() * s.chunk;
  std::vector<int> slotOf(s.chunks.size(), -1);
  for (size_t i = 0; i < own.size(); i++) slotOf.at(own[i]) = i;
  const int *slots = c.constant(slotOf);
  u32 *words = c.scratch<u32>(roundUp(s.seats + 1, 4));

  const u32 *layout = bufs.has("layout") ? c.at<u32>(bufs["layout"]) : nullptr;
  return [=, &c, &s, q = c.at<u16>(bufs["q"]), k = c.at<u16>(bufs["k"]), tops = c.at<u32>(bufs["tops"]), picks = c.at<u32>(bufs["picks"]), far = c.at<u32>(bufs["far"])] {
    auto copy = [&](auto *to, const auto *from, i64 n) { CUDA(cudaMemcpyAsync(to, from, n * sizeof *to, cudaMemcpyDeviceToDevice, c.stream)); };
    if (opens) {
      const int step = s.chunk / s.g;
      const u32 *entries = layout ? (const u32 *)c.fetch(layout, roundUp(4 * s.bands(), 16), false) : nullptr;
      s.live[0].clear(), s.live[1].clear(), s.firstChunks.clear(), s.alive.clear();
      for (int band = 0; band < s.bands(); band++) {
        if (band % step == 0) s.firstChunks.push_back(layout ? entries[band] / step : band * s.g / s.length * (s.length / s.chunk));
        if (!layout || entries[band] % step == 0) s.alive.push_back(band);
      }
      c.upload(s.owners, s.firstChunks), CUDA(cudaMemsetAsync(s.longest, 0, s.families.back() * s.chunks.size() * sizeof(float), c.stream));
      if (s.largest) CUDA(cudaMemsetAsync(s.largest, 0, s.families.back() * s.chunks.size() * HEAD * sizeof(float), c.stream));
    }
    copy(words, picks, s.seats), copy(words + s.seats, far, 1);
    const u32 *pick = (const u32 *)c.fetch(words, roundUp(s.seats + 1, 4) * 4, true) + c.id * roundUp(s.seats + 1, 4);
    for (int source = 0; source < s.seats; source++) {
      if (std::count(pick, pick + s.seats, source)) {
        REQUIRE(s.families[layer] + source < s.families[layer + 1]);
        layKeys<<<s.pitch / 8, 256, 0, c.stream>>>(s, s.families[layer] + source, k + source * tokens * HEAD, slots);
        if (s.largest) findLargest<<<s.pitch / SIDE, HEAD, 0, c.stream>>>(s, s.families[layer] + source, k + source * tokens * HEAD, slots);
      }
      for (int seat = 0, unit = layer; seat < s.seats; seat++, unit += s.layers) {
        if (pick[seat] != source) continue;
        REQUIRE(s.rooms[unit] >= 0 && (!pick[s.seats] || s.mayBeFar[unit] >= 0));
        s.live[pick[s.seats] != 0].push_back({unit, s.rooms[unit], s.families[layer] + source});
        keepRows<<<s.tokens / 8, 256, 0, c.stream>>>(s, s.rooms[unit], (const uint2 *)(q + seat * tokens * HEAD), tops + seat * tokens * s.topWords, slots);
      }
    }
  };
}

CALL(far_take) {
  const Json &args = j["args"], &bufs = j["bufs"];
  const Store &s = c.attached<Store>(bufs["store"]);
  Cells &cells = c.attached<Cells>(bufs["cells"]);
  const bool opens = !cells.groups[0].pitch;
  if (opens) {
    Keeper k{c, bufs["cells"]};
    i64 room = 0;
    for (int far = 0; far < 2; far++) {
      Group &x = cells.groups[far];
      x = {.far = !!far, .room = s.counts[far], .pitch = (int)roundUp(s.g, BUNDLE)};
      for (int band = 0; band < s.bands(); band++) x.mostTiles += band % ((far ? s.length : s.chunk) / s.g) + 1;
      room += i64(x.room) * x.mostTiles * x.pitch, k.place(x.alive, s.bands()), k.place(x.numbers, s.bands()), k.place(x.starts, s.bands());
    }
    if (!c.config().has("live")) cells.groups[0].room = cells.groups[1].room;  // Any unit may be near only.
    for (Group &x : cells.groups) k.place(x.list, x.room), k.place(x.kept, i64(x.room) * x.mostTiles), k.place(x.places, i64(x.room) * x.mostTiles);
    if (!args["in_place"].flag()) k.place(cells.copies, room);
    REQUIRE(cells.copies || s.g % BUNDLE == 0);
  }
  std::vector<int2> tiles;
  for (size_t i = 0; i < args["bands"].size(); i++) tiles.push_back({s.placeOfBand(args["bands"][i].num()), s.placeOfBand(args["blocks"][i].num())});
  std::vector<int> runs(s.layers * s.seats);
  for (size_t i = 0; i < runs.size(); i++) runs[i] = c.buffer(bufs["states"]).units ? c.buffer(bufs["states"]).units->before[i] : i;
  const int *rooms = c.constant(runs);
  const bool farOnly = args["key"].str() == "far";

  REQUIRE(c.buffer(bufs["states"]).n / s.g < 1 << Cells::LOT && cells.lots < 1 << 32 - Cells::LOT);

  return [=, &c, &s, &cells, lot = cells.lots++, list = c.constant(tiles), count = tiles.size(), states = c.at<Bin>(bufs["states"])] {
    for (Group &x : cells.groups) {
      const std::vector<Unit> &units = s.live[x.far];
      REQUIRE(units.size() <= x.room);
      if (opens) {
        std::vector<int> numbers(s.bands(), -1), starts;
        x.others = 0, x.bands = s.alive.size(), x.units = x.bands ? units.size() : 0;
        for (int band : s.alive) numbers[band] = starts.size(), starts.push_back(x.others), x.others += band - s.firstBlock(band, x.far);
        REQUIRE(x.tiles() <= x.mostTiles);
        c.upload(x.list, units), c.upload(x.alive, s.alive), c.upload(x.numbers, numbers), c.upload(x.starts, starts);
      }
      if (x.units && (x.far || !farOnly))
        takeStates<<<dim3(count, x.units), cells.copies ? 256 : 32, 0, c.stream>>>(s, x, states, rooms, list, lot, cells.copies, x.far * cells.groups[0].cells() / 16);
    }
  };
}

CALL(far_push) {
  const Json &bufs = j["bufs"], &pushes = c.config()["pushes"];
  const Store &s = c.attached<Store>(bufs["store"]);
  Cells &cells = c.attached<Cells>(bufs["cells"]);
  Rings &rings = c.attached<Rings>(bufs["rings"]);
  const int m = j["args"]["m"].num(), second = j["args"]["i"].num(), run = 1 << FINE - CELL;
  if (c.config()["total"].flag()) return climbing(c, j);
  std::vector<u32> curve;
  for (i64 x : c.config()["curve"].nums()) curve.push_back(x);
  const i64 runs = c.buffer(bufs["undo"]).n / s.g;
  const Tables tables{(u32)pushes[0]["labels"].num(), u32(runs * Factors::WIDE), (u32)c.config()["offset"].num(), (u32)pushes[1]["labels"].num(), u32(run - 1),
                      {(u32)pushes[0]["lift"].num(), (u32)pushes[1]["lift"].num()}};
  const int rise = c.config()["mid"].num() + tables.shift;
  REQUIRE(pushes.size() == 2 && curve.size() == Factors::WIDE && tables.live <= tables.gaps);
  REQUIRE(tables.rests + tables.shift <= RESTS && run == Factors::RUN && tables.offset < tables.gaps);
  const bool plain = s.g % BUNDLE || c.option("pairs") == "plain";

  const bool blind = c.option("push") != "windows";

  if (!rings.ofGaps) {
    Keeper k{c, bufs["rings"]};
    double budget = std::stod(c.option("rings", "22")) * 1e9, all = 0;
    for (const Group &x : cells.groups) all += 1. * x.room * x.mostTiles * x.pitch;
    for (Group &x : cells.groups) {
      const i64 most = i64(x.room) * x.mostTiles * x.pitch;
      auto bytes = [&] { return 2 * most * (2 * (x.depth + x.early) + 1); };
      x.early = 14 * all < budget, all -= most;
      for (x.depth = plain ? 1 : x.far ? 4 : 8; x.depth > 1 && bytes() > std::min(budget - 6 * all, x.far ? budget : .75 * budget);) x.depth /= 2;
      budget -= bytes(), x.apart = ceilDiv(most, SIDE), k.place(x.ring, i64(x.apart) * SIDE * (2 * (x.depth + x.early) + 1));
      Labeller &l = rings.labellers[x.far];
      l.mostRows = plain ? 0 : std::min(x.room, 2 * x.room / x.depth + s.seats) * s.bands() * x.depth + ROWS * s.families.back();
      l.mostStrips = plain ? 0 : (x.room * s.bands() * x.depth / ROWS + s.families.back()) * (((x.far ? s.length : s.chunk) + (ROWS + 1) * s.g) / SIDE / 2 + 1);
      k.place(l.families, s.families.back() + x.depth), k.place(l.strips, l.mostStrips), k.place(l.rows, l.mostRows), k.place(l.lines, i64(l.mostRows) * DEPTH / 4);
    }
    if (s.onHost && !plain) k.place(rings.brought.rows, 3 * 8 * HEAD * (rings.brought.bands = i64(s.counts[0] + s.counts[1]) * s.bands()));
    k.place(rings.exact, 1), k.place(rings.round, 1), k.place(rings.tasksTaken, 1), k.place(rings.lots, cells.lots);
    k.place(rings.copies, 2), rings.copies = Copies::within(rings.copies);
    k.place(rings.ofGaps, ADDRESSES), k.place(rings.ofRests, 1);
  }

  Bin *states = cells.copies ? cells.copies : (Bin *)c.arenas[c.id];
  std::vector<u32> lots;
  for (int i = 0; i < cells.lots && !cells.copies; i++) {
    const u64 place = c.at<Bin>(bufs["states" + std::to_string(i)]) - states;
    REQUIRE(c.sizing || (place % 16 == 0 && place >> 35 == 0)), lots.push_back(place / 16);
  }
  const Bin *z = c.at<Bin>(bufs["z"]), *undo = c.at<Bin>(bufs["undo"]) + m * runs;
  const Aside &aside = c.state<Aside>();
  const cudaStream_t beside = c.option("labels") == "inline" ? c.stream : aside.stream;
  const int from = std::stoi(c.option("from", "0"));  // for timing: earlier batches are blind
  const bool say = c.option("say") == "1";
  const int squares = std::stoi(c.option("squares", "12"));
  return [=, &c, &s, &cells, &rings, &aside, &pusher = c.state<Pusher<Exact>>(), curve = c.constant(curve), out = c.at<Bin>(bufs["out"]), sink = c.scratch<u32>(1)] {
    if (m == 0 && !second) c.upload(rings.exact, std::vector{Exact{s, cells, rise}});
    if (!cells.copies && ((m == 0 && !second) || lots != rings.found)) {
      c.upload(rings.lots, rings.found = lots);
      for (const Group &x : cells.groups) findStates<<<ceilDiv(i64(x.units) * x.tiles(), 256) + 1, 256, 0, c.stream>>>(x, rings.lots);
    }
    Round r{.m = m, .tables = tables, .z = z + 4 * m, .undo = undo, .curve = curve, .ofRests = rings.ofRests, .states = states, .ofGaps = rings.ofGaps, .h = out, .copies = rings.copies, .tasksTaken = rings.tasksTaken, .salt = saltOf(c, 2 * m + second), .fault = marks->any ? sink : c.fault};
    for (int p = 0; p < Round::PARTS; p++) {
      const Group &x = cells.groups[p % 2];
      const i64 first = p < 2 ? 0 : x.other(0, 0), end = p < 2 ? x.other(0, 0) : x.cells();
      auto at = [&](i64 slot) { return (const u64 *)(x.ring + slot * SIDE + first); };
      r.parts[p] = {x.places + first / x.pitch, at(x.gapsOf(m)), at(x.restsOf(m)), at(x.restsOf(std::max(m - 1, 0))), r.bundles, r.bundles += (end - first) / BUNDLE, p < 2 ? x.pitch : 0, std::countr_zero(u32(x.pitch / BUNDLE))};
    }
    r.diagonal = r.parts[1].end;

    auto bring = [&](int m) {
      if (m >= s.g) return;
      CUDA(cudaMemcpy2DAsync(rings.brought.at(0, m), 16 * HEAD, s.q + m * HEAD, 2 * HEAD * s.g, 16 * HEAD, rings.brought.bands, cudaMemcpyDefault, aside.fetching));
      CUDA(cudaEventRecord(aside.fetched[m / 8 % 3], aside.fetching));
    };
    auto label = [&](cudaStream_t stream, int from) {
      if (rings.brought.rows && from % 8 == 0 && !second) {
        CUDA(cudaEventRecord(aside.pushed, c.stream)), CUDA(cudaStreamWaitEvent(aside.fetching, aside.pushed));
        for (int m = from ? from + 16 : 0; m <= from + 16; m += 8) bring(m);
      }
      if (rings.brought.rows) CUDA(cudaStreamWaitEvent(stream, aside.fetched[from / 8 % 3])), CUDA(cudaStreamWaitEvent(stream, aside.fetched[(from + 7) / 8 % 3]));
      for (const Group &x : cells.groups) {
        if (!x.units || (from && x.early == second)) continue;
        if (plain) plainLabels<<<ceilDiv(x.cells(), 256), 256, 0, stream>>>(rings.exact, x.far, from);
        if (!plain && !from) rings.labellers[x.far].plan(c, s, x);
        for (int first = from ? from : 1 - x.depth; !plain && first <= from; first++) rings.labellers[x.far].run(stream, s, x, first, rings.brought, rise, squares);
      }
    };
    if (!second && m == 0) label(c.stream, 0);
    // A second push waits for the product.
    if (second || m) CUDA(cudaStreamWaitEvent(c.stream, aside.made));
    if (float ms; say && (m || second)) {
      CUDA(cudaEventSynchronize(aside.marks[1])), CUDA(cudaEventElapsedTime(&ms, aside.marks[0], aside.marks[1]));
      aside.spent[!second] = (m + second > 1) * aside.spent[!second] + ms;
    }
    if (say && m + 1 == s.g && second) printf("card %d: %.0f ms in first pushes, %.0f ms in second ones\n", c.id, aside.spent[0], aside.spent[1]);
    if (say) CUDA(cudaEventRecord(aside.marks[0], c.stream));
    pusher.run(c, second, blind || c.batch < from, r, rings.round, rings.exact);
    if (say) CUDA(cudaEventRecord(aside.marks[1], c.stream));
    if (m + 1 == s.g) return;
    CUDA(cudaEventRecord(aside.pushed, c.stream)), CUDA(cudaStreamWaitEvent(beside, aside.pushed));
    label(beside, m + 1), CUDA(cudaEventRecord(aside.made, beside));
  };
}

}  // namespace far
