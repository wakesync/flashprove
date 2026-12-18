// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Planes from codes (gadgets.py). A thread turns the codes of 32 entries into planes, and works out the others from these.
#include <cuda_pipeline.h>

#include "planes.cuh"
#include "padding.h"
#include "tasks.h"

namespace exact {
namespace {

// Returns the level, and 64 more for an outer cell.
DEVICE Planes<7> layStore(Rows &out, const Planes<8> &key, const Planes<16> &n) {
  const u32 sign = n[15], top = key.part<6>(0).is(63);
  Planes<12> size;
  UNROLL for (int i = 0; i < 12; i++) size[i] = n[i + 1] ^ sign;
  const u32 small = size.part<4>(8).is(0), huge = top & size.part<8>(2).is(LARGEST / 4), ends[] = {small, top & ~huge, huge};
  UNROLL for (int i = 2; i < 10; i++) size[i] &= ~huge;
  const u32 over[] = {~0u, size[9] | size[10] | size[11], size[10] | size[11], size[11], 0};
  auto kept = [&](int i) { return size[i] & ~over[min(i, 4)]; };
  auto zeros = Planes<3>::all(-1);
  UNROLL for (int i = 2; i < 9; i++) zeros.count(~kept(i));
  zeros.count(~over[1]), zeros.count(~(small | top));

  out.put(sign), out.put(n[0]);
  out.put<11>([&](int i) { return kept(i + 1) ^ sign; });
  out.put<4>([&](int i) { return (size[i] & over[i] & ~over[i + 1]) ^ sign; });
  out.put<3>([&](int i) { return (size[i] & over[i + 1]) ^ sign; });
  out.put<2>([&](int i) { return over[i + 1] ^ sign; });
  out.put<2>([&](int i) { return zeros[i + 1] ^ sign; });
  out.put<6>([&](int i) { return ends[i / 2] & (i % 2 ? sign : ~sign); });
  out.hot<7>(key.part<3>(3)), out.hot<7>(key.part<3>(0));
  return key.part<7>(0) + Planes<7>::all(64, huge);
}

#ifdef HYBRID
// Returns the same.
DEVICE Planes<7> laySquare(Rows &out, const Planes<8> &key, Planes<16> n) {
  const u32 dead = n[15], outer = n[12];
  auto tops = Planes<3>::all(1);
  UNROLL for (int i = 1; i < 12; i++) n[i] &= ~dead;
  UNROLL for (int i = 8; i < 12; i++) tops.count(n[i]);
  out.putAll(n.part<12>(0)), out.put(tops[2]);
  out.put(tops.is(1) & ~outer), out.put(dead), out.put(outer & ~dead);
  out.hot<SQUARE_KEYS - 1>(key.part<3>(0));
  return key.part<7>(0) + Planes<7>::all(64, outer);
}
#endif

DEVICE void layExp(Rows &out, const Planes<8> &key, const Planes<16> &n) {
  auto wires = n.part<9 + Curves::GATES>(0);
  wires[0] = ~0u;
  UNROLL for (int g = 0; g < Curves::GATES; g++) {
    auto total = Planes<2>::all(0);
    UNROLL for (int j = 0; j < 3; j++) {
      const int i = CURVES_ON_CARD.gates[g][j];
      total.count(i >= 0 ? wires[i] : ~wires[~i]);
    }
    wires[9 + g] = total[1];
  }
  out.put<9 + Curves::GATES>([&](int i) { return i ? wires[i] : n[0]; });
  out.hot<20>(key.part<5>(3)), out.hot<7>(key.part<3>(0));
}

// Returns the level, and 40 more for an outer cell.
DEVICE Planes<7> layGate(Rows &out, const Lanes<u8> &keys, const Planes<16> &n) {
  Lanes<u32> found;
  UNROLL for (int i = 0; i < 32; i++) found.run.at[i] = __ldg((const u32 *)&curves().gateKeys[keys.run.at[i / 4] >> 8 * (i % 4) & 255].slope);
  const Planes<32> about = found.planes();
  const Planes<7> level = about.part<7>(8);
  const Planes<6> e1 = about.part<6>(16);
  const u32 floats = e1.part<3>(3).is(0), huge = e1.is(8), centre = level.is(32), coarse = ~(floats | huge | centre), sign = n[15] & floats;
  const u32 small = level.is(0) & (n.part<5>(9).is(0) | n.part<5>(9).is(31));
  auto tops = Planes<3>::all(1);
  UNROLL for (int i = 9; i < 14; i++) tops.count(n[i]);

  out.put(n[0] & ~coarse), out.put(n[0] & coarse);
  out.put<12>([&](int i) { return n[i + 1] & (i < 8 ? ~coarse : floats); });
  out.put(sign), out.put(small), out.put(small & sign), out.put(floats & ~small & tops[2]);
  out.put<10>([&](int i) { return (n[i + 1] & coarse) | (n.part<1>(i + 9)[0] & centre); });
  out.hot<9 + Curves::PIECES>(e1), out.hot<7 + Curves::STEPS>(about.part<5>(24));
  return level + Planes<7>::all(40, huge | e1.is(9));
}

constexpr int MOST_LEVELS = 320, MOST_SITES = 6;

template <Kind KIND> DEVICE Rows layLevel(Rows out, const Site &site, Planes<10> level, Planes<7> room) {
  const Planes<3> k2 = level.part<3>(0);
  out.hot<7>(k2);
  const int high = (10 - site.first - unitOf(KIND)) / 4;
  IF_HYBRID(if (KIND == SQUARE) out.put(~((k2.part<4>(0) + room.part<4>(0))[3] | room[6]));)
  if (KIND == STORE) {
    out.put((level.part<6>(3) + room.part<3>(3).part<6>(0)).is(high / 8) & ~room[6]);
    out.put(~(k2.part<4>(0) + room.part<3>(0).part<4>(0) + Planes<4>::all(1))[3]);
  } else if (KIND == GATE) {
    level[0] = level[1] = level[2] = 0;
    const Planes<10> above = level + Planes<10>::all(-high);
    const u32 far = (above + Planes<10>::all(87))[9];
    Planes<7> clamped = Planes<7>::all(-87, far);
    UNROLL for (int i = 0; i < 7; i++) clamped[i] |= above[i] & above[9] & ~far;
    room = room + clamped + k2.part<7>(0);
    out.put<6>([&](int i) { return room[i + 1]; });
  }
  UNROLL for (int i = 0; i < MOST_LEVELS / 8; i++) {
    if (8 * i < site.last) out.next[i] = level.part<6>(3).is(i + 1);
  }
  return {out.next + site.last / 8};
}

// The *bits* that a binary root takes of a store are 14 of n, 6 of the key, d and the level. A huge size counts as 0 there.
constexpr int CELL_BITS = 20;

DEVICE Planes<16> withHuge(Planes<16> n, const Planes<8> &key, int size) {
  const u32 huge = key.is(63) & (n.part<11>(3).is(size / 4) | n.part<11>(3).is(~(size / 4)));
  UNROLL for (int i = 3; i < 11; i++) n[i] ^= huge;
  return n[15] = n[14] = n[13], n;
}

template <Kind KIND, bool BITS = false> DEVICE void layEntries(Rows out, const AnyCodes &codes, i64 at) {
  Lanes<u32> tops;
  Lanes<u16> cells;
  Lanes<u8> levels, highs, keys;
  tops.load(codes.words + (codes.site.words - 1) * codes.n + at), levels.load(codes.levels + at);
  if (codes.highs) highs.load(codes.highs + at);
  if (KIND != SIGN) keys.load(codes.keys + at);
  if (KIND >= STORE) cells.load(codes.cells + at);

  Planes<10> D = tops.planes().part<10>(22), level = levels.planes().part<10>(0);
  if (codes.highs) level[8] = highs.planes()[0];
  Planes<7> room = Planes<7>::all(0);
  if (BITS) out.putAll(withHuge(cells.planes(), keys.planes(), LARGEST).part<14>(0)), out.putAll(keys.planes().part<6>(0));
  else if (KIND == STORE) room = layStore(out, keys.planes(), cells.planes());
#ifdef HYBRID
  if (KIND == SQUARE) room = laySquare(out, keys.planes(), cells.planes());
  if (KIND == SIGMOID) out.putAll(cells.planes().part<15>(0)), out.hot<Sigmoid::KEYS - 1>(keys.planes());
  if (KIND == WHOLE) out.putAll(cells.planes().part<15>(0)), out.hot<3>(keys.planes().part<2>(0) + Planes<2>::all(2));
  if (KIND == EITHER) out.put(cells.planes()[0]);
#endif
  if (KIND == EXP) layExp(out, keys.planes(), cells.planes());
  if (KIND == GATE) room = layGate(out, keys, cells.planes());

  for (u32 boxed = D.part<5>(5).is(31); boxed; boxed &= boxed - 1) {
    const u32 lane = boxed & -boxed, top = codes.word(at + bitLength(lane) - 1, 0);
    UNROLL for (int i = 0; i < 10; i++) D[i] = top >> (22 + i) & 1 ? D[i] | lane : D[i] & ~lane;
  }
  const u32 side = D[9];
  if (KIND == FRACTION) out.put(keys.planes()[0]), out.put(keys.planes()[1]), out.put(side);
  u32 carry = ~D.part<5>(5).is(0);  // d is D, 32 nearer to 0
  out.put<9>([&](int i) {
    if (i >= 5) D[i] ^= carry, carry &= D[i] ^ side;
    return D[i];
  });
  if (!BITS) out = layLevel<KIND>(out, codes.site, level, room);
  UNROLL for (int i = 0; i < 9; i++) {
    if (BITS && codes.site.last >> i) out.put(level[i]);
  }
}

struct Laying {
  struct {
    AnyCodes codes;
    int row;
  } sites[MOST_SITES];
  int width, rows;
  i64 places;  // that are distinct
  Distinct distinct;
  uint4 *table;
  const uint4 *bits;
  int bitWidth, bitRows;
};

enum Way { CODES_TO_TABLE, CODES_TO_BITS, BITS_TO_TABLE, BITS_TO_CELLS };

// The threads are 32 places x slots x sites.
template <Way WAY> __global__ void __launch_bounds__(512) layCodesKernel(const Laying job) {
  extern __shared__ uint4 staged[];
  const int quads = job.rows / 4, stride = quads | 1, warp = threadIdx.z * blockDim.y + threadIdx.y;
  const auto &site = job.sites[threadIdx.z];
  const i64 rank = 32 * blockIdx.x + threadIdx.x, own = job.distinct[min(rank, job.places - 1)], at = site.codes.source((own * blockDim.y + threadIdx.y) * 32);
  u32 *place = (u32 *)(staged + threadIdx.x * stride);
  Rows out = {place + threadIdx.y * job.width + site.row};
  if (WAY == CODES_TO_TABLE) {
    switch (site.codes.site.kind) {
      case SIGN: layEntries<SIGN>(out, site.codes, at); break;
      case FRACTION: layEntries<FRACTION>(out, site.codes, at); break;
      case STORE: layEntries<STORE>(out, site.codes, at); break;
#ifdef HYBRID
      case SQUARE: layEntries<SQUARE>(out, site.codes, at); break;
      case SIGMOID: layEntries<SIGMOID>(out, site.codes, at); break;
      case WHOLE: layEntries<WHOLE>(out, site.codes, at); break;
      case EITHER: layEntries<EITHER>(out, site.codes, at); break;
#endif
      case EXP: layEntries<EXP>(out, site.codes, at); break;
      default: layEntries<GATE>(out, site.codes, at);
    }
  } else if (WAY == CODES_TO_BITS) {
    layEntries<STORE, true>(out, site.codes, at);
  } else {
    for (int p = warp; p < 32; p += blockDim.y) {
      const uint4 *from = job.bits + __shfl_sync(~0u, own, p) * (job.bitRows / 4);
      for (int i = threadIdx.x; 4 * i < job.bitRows; i += 32) __pipeline_memcpy_async(staged + p * stride + i, from + i, 16);
    }
    __pipeline_commit(), __pipeline_wait_prior(0), __syncthreads();
    Planes<CELL_BITS + 18> x;
    UNROLL for (int i = 0; i < CELL_BITS + 18; i++) x[i] = i < 32 || i < job.bitWidth ? place[threadIdx.y * job.bitWidth + i] : 0;
    const Planes<8> key = x.part<6>(14).part<8>(0);
    const Planes<16> n = withHuge(x.part<16>(0), key, 0);
    if (const i64 first = (own * blockDim.y + threadIdx.y) * 32; WAY == BITS_TO_CELLS)
      return Lanes<u8>().store(site.codes.keys + first, key), Lanes<u16>().store(site.codes.cells + first, n);
    __syncthreads();
    const Planes<7> room = layStore(out, key, n);
    out.putAll(x.part<9>(CELL_BITS)), out = layLevel<STORE>(out, site.codes.site, x.part<10>(CELL_BITS + 9), room);
  }
  for (int row = blockDim.y * job.width; !warp && row < job.rows; row++) place[row] = 0;
  __syncthreads();
  for (int p = warp; p < min(32l, job.places - 32 * blockIdx.x); p += blockDim.y * blockDim.z) {
    uint4 *to = job.table + __shfl_sync(~0u, own, p) * quads;
    for (int i = threadIdx.x; i < quads; i += 32) to[i] = staged[p * stride + i];
  }
}

template <Way WAY> Step prepareLaying(Card &c, const Json &j) {
  constexpr bool WHOLE = WAY == CODES_TO_TABLE || WAY == BITS_TO_TABLE;
  const Json &names = j["args"]["sites"], &bufs = j["bufs"], &table = bufs[WHOLE ? "table" : "bits"];
  const int slots = j["args"]["slots"].num();
  const int count = names.size();
  REQUIRE(count <= MOST_SITES && count * slots <= 16);
  Laying job{};
  for (int s = 0; s < count; s++) {
    AnyCodes &codes = job.sites[s].codes;
    if (WAY == BITS_TO_TABLE) codes = {Site::named(c, names[s].text), 0, nullptr, nullptr, {}};
    else codes = {c, bufs, std::to_string(s), names[s].text};
    REQUIRE(WAY >= BITS_TO_TABLE || (codes.words && (codes.keys || codes.site.kind == SIGN)));
    REQUIRE(codes.site.last <= MOST_LEVELS && codes.n == job.sites[0].codes.n);
    job.sites[s].row = job.width, job.bitWidth = CELL_BITS + 9 + bitLength(codes.site.last);
    job.width += WHOLE ? c.config()["sites"][names[s].text]["width"].num() : job.bitWidth;
  }
  const auto kernel = layCodesKernel<WAY>;
  job.rows = roundUp(slots * job.width, 4), job.places = c.buffer(table).n / job.rows, job.table = c.at<uint4>(table);
  REQUIRE(job.rows <= 512 && (WAY == BITS_TO_TABLE || job.sites[0].codes.n == 32 * slots * job.places));
  if (WAY > CODES_TO_TABLE) {
    job.bits = c.at<uint4>(bufs["bits"]), job.bitRows = roundUp(slots * job.bitWidth, 4);
    REQUIRE(count == 1 && job.sites[0].codes.site.kind == STORE && c.buffer(bufs["bits"]).n == job.places * job.bitRows);
  }
  if (WHOLE) job.distinct = {c, sourcesOf(c, job.places, {&c.buffer(table)})}, job.places = job.distinct.among(job.places);
  CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, 128 * 516));
  return [=, &c] { kernel<<<ceilDiv(job.places, 32), dim3(32, slots, count), 128 * (job.rows | 4), c.stream>>>(job); };
}

// A thread has 32 scores. Of a row's padded heads the table may hold only the first.
// A copy's codes lie slot by slot, where its table has so many slots in each place.
__global__ void __launch_bounds__(128) scoreCellsKernel(const AnyCodes codes, const u32 *table, i64 width, u32 slots) {
  constexpr int E1 = 8 + Curves::GATES, E2 = E1 + 20;
  const u32 first = 32 * (128 * blockIdx.x + threadIdx.x), source = first - max(int(first % codes.row - codes.live), 0);
  if (first >= codes.n) return;
  const u32 places = u32(codes.n) / 32 / slots, slot = source / 32 % places * slots + source / 32 / places;
  const auto x = *(const Run<u32, (E2 + 11) / 4 * 4> *)(table + slot * width);
  auto key = Planes<8>::all(0);
  auto n = Planes<16>::all(0);
  UNROLL for (int i = 0; i < 9; i++) n[i] = x.at[i];
  UNROLL for (int state = 1; state <= 20; state++) {
    UNROLL for (int i = 0; i < 5; i++) {
      if (state >> i & 1) key[3 + i] |= x.at[E1 + state], key[i] |= state < 8 ? x.at[E2 + state % 8] : 0;
    }
  }
  Lanes<u8>().store(codes.keys + first, key), Lanes<u16>().store(codes.cells + first, n);
}

Step prepareScoreCells(Card &c, const Json &bufs, u32 slots) {
  const AnyCodes codes(c, bufs, "0", "score");
  const i64 width = c.config()["sites"]["score"]["width"].num();
  REQUIRE(width % 4 == 0 && codes.n / 32 % slots == 0 && c.buffer(bufs["bits"]).n == codes.n / 32 * width);
  return [=, &c, table = c.at<u32>(bufs["bits"])] { scoreCellsKernel<<<ceilDiv(codes.n, 4096), 128, 0, c.stream>>>(codes, table, width, slots); };
}

}  // namespace

CALL(exact_lay) {
  std::vector<Step> steps;
  if (j["bufs"].has("table")) steps.push_back(prepareLaying<CODES_TO_TABLE>(c, j));
  if (j["bufs"].has("bits")) steps.push_back(prepareLaying<CODES_TO_BITS>(c, j));
  return sequence(steps);
}

CALL(exact_restore) {
  if (j["args"]["sites"][0].text == "score") return prepareScoreCells(c, j["bufs"], j["args"]["slots"].num(1));
  return j["bufs"].has("table") ? prepareLaying<BITS_TO_TABLE>(c, j) : prepareLaying<BITS_TO_CELLS>(c, j);
}

}  // namespace exact
