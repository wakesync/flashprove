// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
#include "product.cuh"

namespace exact {
namespace {

// A number's *depth* is how far its lowest set bit lies under its unit. A weight's unit is held with 134 added.
// The index has the weights from the depth "shallow" on (from 20, one in seventy), and lumps those past its DEPTHS together.
constexpr int DEPTHS = 16, SHIFTS = 544, CHUNK = 4096;
constexpr int CROWDED = 128;  // marks an input whose deep weights are too many for the index
HD constexpr int itemsFor(int n) { return n <= 6144 ? n / 2 + 32 : 3104; }

DEVICE u32 pairOf(const uint4 &v, int i) { return i & 2 ? (i & 1 ? v.w : v.z) : i & 1 ? v.y : v.x; }
DEVICE u32 halfOf(const uint4 &v, int i) { return __byte_perm(pairOf(v, i >> 1), 0, 0x4410 + (i & 1) * 0x22); }
DEVICE double sizeOf(u32 bits) { return __hiloint2double((bits & 0x7fff) << 13, 0) * 0x1p896; }
// A u with squares < 4^u, whatever their sum has lost by rounding.
DEVICE int unitFor(double squares) { return ((__double2hiint(squares * (1 + 0x1p-30)) >> 20) - 1021) >> 1; }

DEVICE double warpTotal(double x) {
  UNROLL for (int d = 16; d; d /= 2) x += __shfl_xor_sync(~0u, x, d);
  return x;
}

DEVICE int totalSoFar(int x) {
  UNROLL for (int d = 1; d < 32; d *= 2) {
    const int before = __shfl_up_sync(~0u, x, d);
    x += threadIdx.x % 32 >= d ? before : 0;
  }
  return x;
}

struct Odd {
  int m, depth;

  static DEVICE Odd of(Number<1> x, int unit) {
    const int m = x.m.w[0], zeros = __clz(__brev(m));
    return {m >> (zeros & 31), m ? unit - x.e - zeros : -256};
  }
};

// Calls f(weight, column) for those of eight weights whose exponents allow this depth.
DEVICE void forDeep(uint4 eight, const u16 *units, int column, int depth, auto f) {
  const uint4 unit = __ldg((const uint4 *)(units + column));
  u32 found = 0;
  UNROLL for (int i = 0; i < 4; i++) {
    const u32 sizes = pairOf(eight, i) & 0x7fff7fff, deep = pairOf(unit, i) + (0x8000u - depth) * 0x10001 - (sizes >> 7 & 0x00ff00ff);
    found |= (deep & (sizes + 0x7fff7fff) & 0x80008000) >> (15 - 2 * i);
  }
  for (found = (found | found >> 15) & 255; found; found &= found - 1) {
    const int i = __ffs(found) - 1;
    f(Odd::of(fromBf16(halfOf(eight, i)), halfOf(unit, i) - 134), column + i);
  }
}

// The table has the residues of each 2^-shift, as fractions of their moduli. A LONG mantissa isn't negative.
template <int MODULI, bool LONG = false> DEVICE void storeResidues(const uint4 *table, int unit, u8 *out, i64 stride, auto number) {
  u32 words[2][MODULI];
  UNROLL for (int v = 0; v < 8; v++) {
    const Number<1> x = number(v);
    const uint4 *entry = table + max(unit - x.e, 0);
    const uint4 fractions[2] = {__ldg(entry), __ldg(entry + SHIFTS)};
    floats::unrolled<MODULI>([&](auto i) {
      constexpr u32 I = decltype(i)::value, q = bf16::modulus(I);
      constexpr u32 PAIR = q * bf16::modulus(I ^ 1);
      const u32 m = x.m.w[0] - (LONG ? __umulhi(x.m.w[0], (1ull << 32) / PAIR) * PAIR : 0);
      const u32 residue = __dp2a_lo(pairOf(fractions[I / 4], I % 4) * m, q << 8, 0x8000u);
      words[v / 4][I] = v % 4 ? __byte_perm(words[v / 4][I], residue, v % 4 == 1 ? 0x62 : v % 4 == 2 ? 0x610 : 0x6210) : residue;
    });
  }
  UNROLL for (int i = 0; i < MODULI; i++) *(uint2 *)(out + i * stride) = {words[0][i], words[1][i]};
}

// A block takes 32 columns.
__global__ void __launch_bounds__(1024) findUnits(Weights w) {
  __shared__ double parts[32][33];
  const Matrix a = w.at(32 * blockIdx.x);
  const int lane = threadIdx.x % 32, warp = threadIdx.x / 32, own = a.experts ? lane : warp, first = lane + warp - own;
  double squares = 0;
  for (i64 k = first, j = 32 * blockIdx.x + own - a.first; k < a.k && j < a.n; k += 32) {
    const double size = sizeOf(a.p[a.experts ? (blockIdx.y * a.inputs + k) * a.outputs + j : j * a.inputs + k]);
    squares += size * size;
  }
  parts[own][first] = squares;
  __syncthreads();
  w.units[blockIdx.y * w.n + 32 * blockIdx.x + warp] = max(unitFor(warpTotal(parts[warp][lane])) + 134, 1);
}

// A block takes 256 inputs and 64 outputs. It may also write a copy as (input, output).
template <int MODULI, bool DENSE> DEVICE void makeResidues(const Weights &w, int top, int left, uint4 (&tile)[64][32], const uint4 *table, u8 *out, u16 *copy) {
  const Matrix a = w.at(left);
  const int lane = threadIdx.x % 32, warp = threadIdx.x / 32, r = threadIdx.x / 8, s = threadIdx.x % 8;
  auto load = [&](int k, int j) { return k < a.k && j < a.n ? __ldcs((const uint4 *)(a.p + (DENSE ? (i64)j * a.inputs + k : (i64)k * a.outputs + j))) : uint4{}; };
  uint4 in[8];
  auto turn = [&](int v) {
    auto two = [&](int i) { return __byte_perm(pairOf(in[i], v / 2), pairOf(in[i + 1], v / 2), v % 2 ? 0x7632 : 0x5410); };
    return uint4{two(0), two(2), two(4), two(6)};
  };
  UNROLL for (int i = 0; i < 8; i++) in[i] = DENSE ? load(top + 8 * lane, left - a.first + 8 * warp + i) : load(top + 8 * r + i, left - a.first + 8 * s);
  UNROLL for (int i = 0; i < 8; i++) (DENSE ? tile[8 * warp + i][lane ^ warp] : tile[8 * s + i][r ^ s]) = DENSE ? in[i] : turn(i);
  __syncthreads();
  if (copy && top + 8 * r < w.k) {
    UNROLL for (int i = 0; i < 8 * DENSE; i++) in[i] = tile[8 * s + i][r ^ s];
    UNROLL for (int i = 0; i < 8; i++) *(uint4 *)(copy + i64(top + 8 * r + i) * w.n + left + 8 * s) = DENSE ? turn(i) : in[i];
  }
#pragma unroll 1
  for (int j = warp; j < 64 && top + 8 * lane < w.k; j += 8) {
    const uint4 eight = tile[j][lane ^ j / 8];
    u8 *to = out + i64(left + j) * w.k + top + 8 * lane;
    storeResidues<MODULI>(table, __ldg(w.units + left + j) - 134, to, (i64)w.n * w.k, [&](int v) { return fromBf16(halfOf(eight, v)); });
  }
}

// A block takes an input. An item is a mantissa, a depth and a column, in 9, 7 and 16 bits.
template <int THREADS> DEVICE void indexInput(const Weights &w, const Index &index, int k, i32 *found) {
  __shared__ int total, deepest, ends[32];
  const int room = itemsFor(w.n), shallow = w.shallow;
  auto bucket = [&](int depth) { return ends + max(shallow + DEPTHS - 1 - depth, 0); };
  if (threadIdx.x < 32) ends[threadIdx.x] = total = deepest = 0;
  __syncthreads();
  int most = shallow - 1;
  for (int left = 0; left < w.n; left += roundUp(w.at(left).n, w.ALIGN)) {
    const Matrix a = w.at(left);
    for (int j = 8 * threadIdx.x; j < a.n && k < a.k; j += 32 * THREADS) {
      uint4 in[4];
      UNROLL for (int i = 0; i < 4; i++) in[i] = j + 8 * THREADS * i < a.n ? __ldg((const uint4 *)(a.p + (i64)k * a.outputs + j + 8 * THREADS * i)) : uint4{};
      UNROLL for (int i = 0; i < 4; i++) {
        if (j + 8 * THREADS * i >= a.n) break;
        forDeep(in[i], w.units, left + j + 8 * THREADS * i, shallow, [&](Odd weight, int column) {
          if (weight.depth < shallow) return;
          most = max(most, weight.depth);
          found[min(atomicAdd(&total, 1), room - 1)] = weight.m << 23 | min(weight.depth, 127) << 16 | column;
        });
      }
    }
  }
  most = __reduce_max_sync(~0u, most);
  if (threadIdx.x % 32 == 0) atomicMax(&deepest, most);
  __syncthreads();
  const int count = min(total, room - 4);
  for (int i = threadIdx.x; i < count; i += THREADS) atomicAdd(bucket(found[i] >> 16 & 127), 1);
  __syncthreads();
  const int end = totalSoFar(ends[threadIdx.x % 32]);
  __syncthreads();
  if (threadIdx.x < DEPTHS) index.counts[k * DEPTHS + DEPTHS - 1 - threadIdx.x] = ends[threadIdx.x] = end;
  if (threadIdx.x == 0) index.deepest[k] = min(deepest, 127) + (count < total ? CROWDED : 0);
  __syncthreads();
  i32 *items = index.items + (i64)k * room;
  for (int i = threadIdx.x; i < count; i += THREADS) items[atomicSub(bucket(found[i] >> 16 & 127), 1) - 1] = found[i];
  if (threadIdx.x < 4) items[count + threadIdx.x] = 0;
}

__global__ void __launch_bounds__(128) makeIndex(Weights w, Index index) {
  extern __shared__ i32 found[];
  indexInput<128>(w, index, blockIdx.x, found);
}

template <int MODULI, bool DENSE> __global__ void __launch_bounds__(256, 4) weightsResidues(Weights w, const uint4 *table, u8 *out, u16 *copy) {
  __shared__ uint4 tile[64][32];
  makeResidues<MODULI, DENSE>(w, 256 * blockIdx.x, 64 * blockIdx.y, tile, table, out, copy);
}

// Both for an expert at home, 256 inputs at a time, so that the second read comes from the cache.
template <int MODULI> __global__ void __launch_bounds__(256, 4) weightsResiduesAndIndex(Weights w, const uint4 *table, u8 *out, Index index) {
  __shared__ uint4 tile[64][32];
  const int top = 256 * blockIdx.y;
  if (blockIdx.x >= 256) makeResidues<MODULI, false>(w, top, 64 * (blockIdx.x - 256), tile, table, out, nullptr);
  else if (top + blockIdx.x < w.k) indexInput<256>(w, index, top + blockIdx.x, (i32 *)tile);
}

// Where a row has its inputs, its notes and its sums.
struct Here {
  const u16 *x;
  u16 *notes;
  u8 *sums;
  i64 inputs, bytes;
#ifdef HYBRID
  i64 noted;
  int picks;
  const u8 *keys;

  HD Here operator[](int row) const { return {x + row / picks * inputs, notes + row * noted, sums + row * bytes, inputs, bytes, noted, picks, keys + row / picks * inputs}; }
#else
  HD Here operator[](int row) const { return {x + row * inputs, notes + row * (NOTES + inputs), sums + row * bytes, inputs, bytes}; }
#endif
};

// All cards' memory is laid out alike.
struct Visitors {
  Here here;
  Visit visit;
  const u32 *order;
  Peers<u8> sums;

  DEVICE Here operator[](int row) const {
    i64 away = 0, place = 0;
    UNROLL for (int card = MAX_CARDS - 1; card >= 0; card--) {
      if (row < visit.end[card]) away = sums.p[card] - here.sums, place = visit.offset[card] + row;
    }
    const Here own = here[order[away / 4 + place]];
    return {own.x + away / 2, own.notes + away / 2, own.sums + away, IF_HYBRID(0, 0, 0, 1, own.keys + away)};
  }
};

// A block takes a row, and writes its notes, its residues and the low bits of its sums. An input that is too deep for the
// index goes through all its weights.
template <int MODULI, class Rows>
__global__ void __launch_bounds__(640, 2) takeRows(Rows rows, const u16 *__restrict__ gain, Weights w, Index index, const uint4 *table, u8 *left, u8 **places) {
  constexpr int REACH = POINT<MODULI> - LOW<MODULI> + 1, SCANS = MODULI == SQUARED ? 512 : 256, STEEP = MODULI == SQUARED ? 11 : 15, TOWER = STEEP - 3, LOWS = 128 / LOW<MODULI>;
  extern __shared__ uint4 memory[];
  __shared__ double parts[64];
  __shared__ int listed, scanned, towering;
  __shared__ int2 scans[SCANS];
  const Here row = rows[blockIdx.x];
  const int lane = threadIdx.x % 32, warp = threadIdx.x / 32;
  uint4 *x = memory + w.n / LOWS;
  u8 *queue = (u8 *)(x + w.k / 8) + 256 * warp;
  IF_HYBRID(uint2 *keys = (uint2 *)(x + w.k / 8) + blockDim.x;)
  auto gains = [&](int i) {
    IF_HYBRID(if (MODULI == SQUARED) return uint4{__byte_perm(keys[i].x, 0, 0x4140), __byte_perm(keys[i].x, 0, 0x4342), __byte_perm(keys[i].y, 0, 0x4140), __byte_perm(keys[i].y, 0, 0x4342)};)
    return MODULI == NORMED ? __ldg((const uint4 *)gain + i) : uint4{};
  };
  auto number = [&](u32 a, u32 g) { return IF_HYBRID(MODULI == SQUARED ? squareOf({int(g), int(a)}) :) MODULI == NORMED ? Sums<MODULI>::times(fromBf16(a), g) : fromBf16(a); };
  IF_HYBRID(auto square = [&](u32 a, u32 key) { return number(a, key).m.w[0] * __hiloint2double((number(a, key).e + 1023) << 20, 0); };)
  IF_HYBRID(auto squareAt = [&](int k) { return square(((u16 *)x)[k], ((u8 *)keys)[k]); };)

  double squares = 0;
#pragma unroll 2
  for (int i = threadIdx.x; i < w.k / 8; i += blockDim.x) {
    IF_HYBRID(if (MODULI == SQUARED) keys[i] = __ldcs((const uint2 *)row.keys + i);)
    const uint4 eight = x[i] = __ldcs((const uint4 *)row.x + i), g = gains(i);
    UNROLL for (int v = 0; v < 8; v++) {
      const double size = IF_HYBRID(MODULI == SQUARED ? square(halfOf(eight, v), halfOf(g, v)) :) sizeOf(halfOf(eight, v)) * (MODULI == NORMED ? sizeOf(halfOf(g, v)) : 1);
      squares += size * size;
    }
  }
  for (int i = threadIdx.x; i < w.n / LOWS; i += blockDim.x) memory[i] = {};
  parts[warp] = warpTotal(squares), listed = scanned = towering = 0;
  __syncthreads();
  // The join reaches this many units.
  constexpr double RANGE = u64(bf16::moduliProduct(MODULI)) * (32767. - MODULI) / 0x1p14 / (1ll << 4 * MODULI) / (1ll << 4 * MODULI);
  auto unitOf = [&](const double *parts) { return max(unitFor(warpTotal(32 * lane < blockDim.x ? parts[lane] : 0) * (1 / RANGE / RANGE)), -266); };
  int unit = unitOf(parts), towers = false;

  // The deep terms double with each binade between the unit and a typical input. They are listed if they are few enough.
  constexpr int BIAS = MODULI == SQUARED ? 1023 : 127;
  auto exponent = [&](int k) { return IF_HYBRID(MODULI == SQUARED ? __double2hiint(squareAt(k)) >> 20 :) ((u16 *)x)[k] >> 7 & 255; };
  const int sample = IF_HYBRID(MODULI == SQUARED ? BIAS :) exponent(lane * w.k / 32), samples = __popc(__ballot_sync(~0u, sample));
  const int typical = __reduce_add_sync(~0u, sample) / max(samples, 1), excess = unit + BIAS - typical - STEEP;
  if (MODULI != NORMED && samples && excess > 0) {
    squares = 0;
    for (int k = threadIdx.x; k < w.k; k += blockDim.x) {
      if (const double size = IF_HYBRID(MODULI == SQUARED ? squareAt(k) :) sizeOf(((u16 *)x)[k]); exponent(k) < typical + TOWER) squares += size * size;
      else atomicAdd(&towering, 1);
    }
    parts[32 + warp] = warpTotal(squares);
    __syncthreads();
    if ((towers = towering && towering <= 1 << min(excess, 11))) unit = unitOf(parts + 32);
    for (int k = threadIdx.x; k < w.k && towers; k += blockDim.x)
      if (exponent(k) >= typical + TOWER) row.notes[NOTES + atomicAdd(&listed, 1)] = k, ((u16 *)x)[k] = 0;
    __syncthreads();
  }

  auto input = [&](int k) { return Odd::of(number(((u16 *)x)[k], IF_HYBRID(MODULI == SQUARED ? ((u8 *)keys)[k] :) MODULI == NORMED ? gain[k] : 0), unit); };
  auto add = [&](Odd a, Odd b, int column) {
    if (a.depth + b.depth < REACH) return;
    IF_HYBRID(if (MODULI == SQUARED) return void(atomicAdd((u32 *)memory + column, (a.m & 0xffffff) * u32(b.m) << (POINT<MODULI> - a.depth - b.depth)));)
    u32 *pair = (u32 *)memory + (column >> 1), term = u32(u16(a.m * b.m << (POINT<MODULI> - a.depth - b.depth))) << 16 * (column & 1);
    if ((u16)atomicAdd(pair, term) + (u16)term > 0xffff) atomicSub(pair, 1 << 16);
  };
  for (int first = 256 * warp; first < w.k; first += 8 * blockDim.x) {
    u32 hits = 0;
    if (const int k = first + 8 * lane; k < w.k) {
      const uint4 eight = x[k / 8], g = gains(k / 8);
      const u64 deepest = __ldg((const u64 *)(index.deepest + k));
      storeResidues<MODULI, MODULI == SQUARED>(table, unit, left + (i64)blockIdx.x * w.k + k, (i64)gridDim.x * w.k, [&](int v) {
        Number<1> a = number(halfOf(eight, v), halfOf(g, v));
        const Odd odd = Odd::of(a, unit);
        const int own = odd.depth, other = u8(deepest >> 8 * v);
        if (own + other <= POINT<MODULI> && own + w.shallow <= REACH) {
          hits |= (own + other >= REACH) << v;
        } else if (const int depth = own + other % CROWDED; depth >= REACH) {
          const int place = depth <= POINT<MODULI> ? atomicAdd(&scanned, 1) : SCANS;
          if (place < SCANS) scans[place] = {k + v, odd.m << 8 | own};
          else row.notes[NOTES + atomicAdd(&listed, 1)] = k + v, a.m.w[0] = 0;
        }
        return a;
      });
    }
    int place = totalSoFar(__popc(hits));
    const int count = __shfl_sync(~0u, place, 31);
    for (; hits; hits &= hits - 1) queue[--place] = 8 * lane + __ffs(hits) - 1;
    __syncwarp();
    // Each lane finds one input's items, and then all lanes share these out by fours.
    for (int done = 0; done < count; done += 32) {
      const int k = first + queue[min(done + lane, count - 1)];
      const Odd own = input(k);
      const int items = __ldg(index.counts + k * DEPTHS + min(REACH - own.depth - w.shallow, DEPTHS - 1));
      const int end = totalSoFar(done + lane < count ? (items + 3) / 4 : 0), total = __shfl_sync(~0u, end, 31), last = k * (itemsFor(w.n) / 4) + end - 1;
      for (int at = lane; at - lane < total; at += 32) {
        int owner = 0;
        UNROLL for (int d = 16; d; d /= 2) owner += d * (__shfl_sync(~0u, end, owner + d - 1) <= at);
        const int a = __shfl_sync(~0u, own.m << 8 | own.depth, owner), from = __shfl_sync(~0u, last, owner) - at;
        const uint4 four = at < total ? __ldg((const uint4 *)index.items + from) : uint4{};
        UNROLL for (int i = 0; i < 4; i++) {
          const int item = pairOf(four, i);
          add({a >> 8, a & 255}, {item >> 23, item >> 16 & 127}, (u16)item);
        }
      }
    }
    __syncwarp();
  }
  __syncthreads();
#ifdef HYBRID
  for (int j = 4 * threadIdx.x, count = min(scanned, SCANS); MODULI == SQUARED && j < w.n && count; j += 4 * blockDim.x) {
    const Matrix b = w.at(j);
    const u64 units = __ldg((const u64 *)(w.units + j));
    u32 sums[4] = {};
#pragma unroll 4
    for (int i = 0; i < count; i++) {
      const u64 four = scans[i].x < b.k && j - b.first < b.n ? __ldg((const u64 *)(b.p + (i64)scans[i].x * b.outputs + j - b.first)) : 0;
      UNROLL for (int v = 0; v < 4; v++) {
        const Number<1> weight = fromBf16(four >> 16 * v);
        const int up = POINT<MODULI> + 134 - (scans[i].y & 255) - u16(units >> 16 * v) + weight.e;
        sums[v] += __funnelshift_lc(0, (u32(scans[i].y) >> 8) * (i32(weight.m.w[0]) >> min(max(-up, 0), 31)), max(up, 0));
      }
    }
    UNROLL for (int v = 0; v < 4; v++) ((u32 *)memory)[j + v] += sums[v];
  }
#endif
  for (int j = 8 * threadIdx.x, count = min(scanned, SCANS); IF_HYBRID(MODULI != SQUARED &&) j < w.n && count; j += 8 * blockDim.x) {
    const Matrix b = w.at(j);
    auto load = [&](int i) { return i < count && scans[i].x < b.k && j - b.first < b.n ? __ldg((const uint4 *)(b.p + (i64)scans[i].x * b.outputs + j - b.first)) : uint4{}; };
    uint4 eight = load(0), next = load(1);
    for (int i = 0; i < count; i++) {
      const uint4 later = load(i + 2);
      const Odd a = {scans[i].y >> 8, scans[i].y & 255};
      forDeep(eight, w.units, j, REACH - a.depth, [&](Odd weight, int column) { add(a, weight, column); });
      eight = next, next = later;
    }
  }
  __syncthreads();
  for (int i = threadIdx.x; i < w.n / LOWS; i += blockDim.x) __stcs((uint4 *)(row.sums + MODULI * w.n) + i, memory[i]);
  if (threadIdx.x == 0) *(u32 *)row.notes = listed | (2 * unit + towers) << 16, places[blockIdx.x] = row.sums;
}

__global__ void shareUnits(const uint4 *units, int n, Peers<uint4> to) {
  const int i = blockIdx.x * blockDim.x + threadIdx.x;
  UNROLL for (int card = 0; card < MAX_CARDS; card++) {
    if (i < n && to.p[card]) to.p[card][i] = units[i];
  }
}

const u16 *expertAt(const Card &c, const Matrix &a, i64 e) { return c.peer(a.p, e / a.experts) + e % a.experts * a.inputs * a.outputs; }

// The same weights in a copy as (input, output).
Weights copyAt(Weights w, const u16 *copy) {
  for (Matrix &a : w.parts) a.p = copy + a.first, a.outputs = w.n;
  return w;
}

}  // namespace

Matrix::Matrix(Card &c, const Json &name, int inputs, int outputs, bool routed)
    : Matrix(c.at<u16>(name), inputs, outputs, routed ? c.buffer(name).n / inputs / outputs : 0) {
  present = std::max(experts, 1);
  REQUIRE(c.buffer(name).n == (i64)present * inputs * outputs);
  if (const Live &live = c.attached<Live>(name); live.known) {
    int &rows = routed ? k : n, &columns = routed ? n : k;
    REQUIRE(live.columns.room == columns);
    rows = !live.rows.size() ? 0 : live.rows.room == rows ? live.rows.own : std::min<i64>(rows, live.end() / columns);
    columns = rows ? roundUp(live.columns.own, 8) : 0;
    if (!routed) return;
    const auto seats = skippedPadding(c, name)["blocks"].nums();
    present = ceilDiv(live.end(), (i64)inputs * outputs), lone = present == 1 && std::ranges::count(seats, 0) == c.cards;
  }
}

Matrix Matrix::lines(int from, int count) const {
  Matrix some(p + (i64)from * inputs, inputs, count);
  some.k = k, some.n = std::clamp(n - from, 0, count);
  return some;
}

Weights::Weights(Card &c, const std::vector<Matrix> &matrices) : count(matrices.size()), k(0), n(0), units(nullptr), measured(new bool()) {
  REQUIRE(count <= 3 && matrices[0].inputs % 16 == 0);
  for (int i = 0; i < 3; i++) {
    Matrix &a = parts[i] = matrices[std::min(i, count - 1)];
    if (i >= count || !a.k) a.n = 0;
    a.first = n, n += roundUp(a.n, ALIGN), k = std::max<int>(k, roundUp(a.k, 16));
  }
  shallow = k > n ? 18 : parts[0].experts ? 21 : 20;  // Neurons spread widest, and an expert's index serves few rows.
  if (!c.sizing && n) CUDA(cudaMalloc(&units, std::max(parts[0].experts, 1) * n * sizeof(u16)));
}

void Weights::measure(Card &c) const {
  if (!std::exchange(*measured, true)) findUnits<<<dim3(n / 32, parts[0].present), 1024, 0, c.stream>>>(*this);
}

template <int MODULI>
Product<MODULI>::Product(Card &c, int rows, int inputs, int columns, bool onlyRouted)
    : c(c), rows(rows), inputs(inputs), outputs(roundUp(columns, Weights::ALIGN)) {
  REQUIRE(inputs <= 32768 && outputs <= 49152);
  const i64 m = onlyRouted ? std::min(rows, 2 * Routing::LARGEST_VISIT) : rows, k = inputs, n = outputs;
  desk = {c.scratch<u8>(MODULI * m * k), (u8 *)c.scratchApart(MODULI * n * k), c.scratch<u8 *>(m), c.scratch<u16>(k * n),
          {c.scratch<u8>(k), c.scratch<u16>(k * DEPTHS), c.scratch<i32>(k * itemsFor(n))}};
  keepApart();
  // The inputs' table follows the weights', and carries 2^POINT and the inverses that the join would otherwise apply.
  std::vector<u32> fractions(16 * SHIFTS);
  for (int i = 0; i < 16; i++) {
    u64 q = bf16::modulus(i % 8), residue = i < 8 || i % 8 >= MODULI ? 1 : bf16::doubled(bf16::Residues<8 * MODULI - 3>::inverse(i % 8), POINT<MODULI>, i % 8);
    for (int shift = 0; shift < SHIFTS; shift++) fractions[(i / 4 * SHIFTS + shift) * 4 + i % 4] = (residue << 32) / q, residue = residue * (q / 2 + 1) % q;
  }
  table = (const uint4 *)c.constant(fractions);
  for (void *kernel : {(void *)takeRows<MODULI, Here>, (void *)takeRows<MODULI, Visitors>})
    CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 168 << 10));
}

template <int MODULI> void Product<MODULI>::prepare(const Desk &d, Weights w, bool copied) const {
  if (!copied) return weightsResiduesAndIndex<MODULI><<<dim3(256 + w.n / 64, ceilDiv(w.k, 256)), 256, 0, c.stream>>>(w, table, d.right, d.index);
  auto kernel = w.parts[0].experts ? weightsResidues<MODULI, false> : weightsResidues<MODULI, true>;
  kernel<<<dim3(ceilDiv(w.k, 256), w.n / 64), 256, 0, c.stream>>>(w, table, d.right, copied ? d.turned : nullptr);
  makeIndex<<<w.k, 128, 4 * itemsFor(w.n), c.stream>>>(copied ? copyAt(w, d.turned) : w, d.index);
}

template <int MODULI> template <class Rows> void Product<MODULI>::take(const Desk &d, const Weights &w, Rows rows, const u16 *gain, int m) const {
  const i64 k = w.k, n = w.n, threads = k + n > 24576 ? 640 : !MORE || k > 3072 || n > 3072 ? 320 : roundUp(std::max(k / 8, 128l), 32);
  takeRows<MODULI><<<m, threads, 2 * (k + n) + 8 * threads + (k + 2 * n) * (MODULI == SQUARED), c.stream>>>(rows, gain, w, d.index, table + 2 * SHIFTS, d.left, d.places);
  // A chunk's residues under one modulus stay in the cache.
  const int chunk = roundUp(ceilDiv(m, ceilDiv(m, k > 6144 ? CHUNK / 2 : CHUNK)), 512);
  for (int first = 0; first < m; first += chunk)
    bf16::ResidueProduct(c, MODULI).run(std::min(chunk, m - first), n, k, {d.left + first * k, k, m * k}, {d.right, k, n * k}, {nullptr, 0, n, d.places + first}, c.stream);
}

template <int MODULI> void Product<MODULI>::prepare(const Weights &w) const {
  if (w.n) w.measure(c), prepare(desk, w, !w.parts[0].lone);
}

template <int MODULI> void Product<MODULI>::multiply(const Weights &w, const u16 *x, const u16 *gain, int m) const {
  if (w.n) take(desk, w.parts[0].lone ? w : copyAt(w, desk.turned), Here{x, notes, residues, w.parts[0].inputs, BYTES<MODULI> * w.n, IF_HYBRID(NOTES + inputs, picks, (const u8 *)gain)}, gain, m);
}

template <int MODULI> Sums<MODULI> Product<MODULI>::sums(const Weights &w, int part, const u16 *x, const u16 *gain, i64 first) const {
  const Matrix &a = w.parts[part];
  REQUIRE((MORE ? w.k : a.inputs) <= inputs && w.n <= outputs);
  if (!a.experts || a.lone) return {residues, notes, w.units, x, gain, a.lone ? a.p : desk.turned + a.first, nullptr, nullptr, a, (u32)w.n, IF_HYBRID(u32(NOTES + inputs), (u32)picks)};
  std::vector<const u16 *> experts;
  for (int e = 0; e < routing->experts; e++) experts.push_back(expertAt(c, a, e));
  return {residues, notes, allUnits, x, gain, nullptr, choice + first, c.constant(experts), a, (u32)w.n, IF_HYBRID(u32(NOTES + inputs), (u32)picks)};
}

template <int MODULI> void Product<MODULI>::keepApart() {
  residues = (u8 *)c.scratchApart(BYTES<MODULI> * rows * outputs), notes = c.scratch<u16>(rows * (NOTES + inputs));
}

template <int MODULI> void Product<MODULI>::routeBy(const Json &list) {
  routing.emplace(c, list), choice = c.at<u32>(list);
  allUnits = c.scratch<u16>(routing->experts * outputs);
}

template <int MODULI> void Product<MODULI>::routeBy(const Json &list, int experts, int each, int live, bool shared) {
  routing.emplace(c, list, experts, rows, each, live), choice = c.at<u32>(list), picks = shared ? each : 1;
  allUnits = c.scratch<u16>(experts * outputs);
}

// Sums are written straight to their token's card.
template <int MODULI> void Product<MODULI>::route(const Weights &w, const u16 *x, const u16 *gain, i64 first) const {
  if (!w.n || w.parts[0].lone) return prepare(w), multiply(w, x, gain, rows);
  const int held = w.parts[0].experts, share = held * w.n / 8;
  const std::vector<Visit> visits = routing->visits(first);
  w.measure(c), c.barrier();
  if (!first) shareUnits<<<ceilDiv(share, 256), 256, 0, c.stream>>>((uint4 *)w.units, share, c.peers((uint4 *)allUnits + c.id * share)), c.barrier();
  for (int last = -1; const Visit &visit : visits) {
    const int e = visit.expert, abroad = e / held != c.id;
    REQUIRE(e % held < w.parts[0].present);
    Weights one = w;
    one.units = allUnits + e * w.n;
    for (Matrix &a : one.parts) a.p = expertAt(c, a, e);
    if (std::exchange(last, e) != e) prepare(desk, one, abroad);
    const Visitors rows{{x, notes, residues, w.parts[0].inputs, BYTES<MODULI> * w.n, IF_HYBRID(NOTES + inputs, picks, (const u8 *)gain)}, visit, routing->order, c.peers(residues)};
    take(desk, abroad ? copyAt(one, desk.turned) : one, rows, gain, visit.end[MAX_CARDS - 1]);
  }
  c.barrier();
}

template class Product<PLAIN>;
template class Product<NORMED>;
IF_HYBRID(template class Product<SQUARED>;)

}  // namespace exact
