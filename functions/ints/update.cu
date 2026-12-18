// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
#include "contract.cuh"

#include "sixteen.cuh"
#include "update.cuh"

namespace ints {
namespace {

constexpr int CHANNELS = Chains::CHANNELS, CHAINS = CHANNELS / 3;

// Line t of a tile's chain k has place CHAINS t + k. In this order of the channels, the epilogue's threads read their
// eight from different banks.
DEVICE int channelAt(int place) { return place % 48 / 2 * 8 + place / 48 * 2 + place % 2; }

// A chain's bytes go to the four rows of a tile that one thread gets.
__global__ void __launch_bounds__(128) chainLines(Chains out, Digits w, int pitch) {
  int input = 16 * (blockIdx.x * 128 + threadIdx.x), chain = blockIdx.y, tile = blockIdx.z;
  if (input >= out.inputs) return;
  u32 x[3][16], z[4][16];
  UNROLL for (int t = 0; t < 3; t++) {
    int channel = CHANNELS * tile + channelAt(CHAINS * t + chain);
    loadBytes(w.p + (i64)channel * pitch + input, w.n, channel < out.channels ? min(w.count, 2) : 0, x[t]);
  }
  UNROLL for (int i = 0; i < 16; i++) {
    int link = (x[0][i] - 5 * x[1][i] + 25 * x[2][i] - 21 * BIAS + 125 * 128 + 62) % 125 - 62;  // so that all divisions are exact
    z[0][i] = link + 128;
    UNROLL for (int t = 0; t < 3; t++) link = (x[t][i] - BIAS - link) * 0xcccccccd, z[t + 1][i] = link + 128;  // a fifth
  }
  UNROLL for (int t = 0; t < 4; t++) {
    storeBytes(out.z + (i64)(Chains::LINES * tile + t / 2 * 128 + chain / 8 * 16 + t % 2 * 8 + chain % 8) * out.inputs + input, 0, 1, z[t]);
  }
}

// v + x factor, in two instructions.
DEVICE u64 addProduct(u64 v, uint2 x, u32 factor) {
  asm("{ .reg .b32 low, high; mad.wide.u32 %0, %1, %3, %0; mov.b64 {low, high}, %0; mad.lo.u32 high, %2, %3, high; mov.b64 %0, {low, high}; }"
      : "+l"(v) : "r"(x.x), "r"(x.y), "r"(factor));
  return v;
}

// The digits of up to three runs of eight entries, which lie 64 apart. With 128 added to each, they are the bytes of
// entry + WIDE_BIAS.
constexpr u64 WIDE_BIAS = (u64)BIAS << 32 | BIAS;
struct Runs {
  uint2 digits[3][8] = {};

  DEVICE void load(const Digits &x, i64 at, int count, int runs) {
    const i8 *p = x.p + at;
    UNROLL for (int d = 0; d < 7; d++, p += x.n) {
      UNROLL for (int k = 0; k < 3; k++) {
        if (d < count && k < runs) digits[k][d] = __ldcs((const uint2 *)(p + 64 * k));
      }
    }
  }
  DEVICE void store(const Digits &x, i64 at, int runs) const {
    i8 *p = x.p + at;
    UNROLL for (int d = 0; d < 7 && d < x.count; d++, p += x.n) {
      UNROLL for (int k = 0; k < 3; k++) {
        if (k < runs) __stcs((uint2 *)(p + 64 * k), digits[k][d]);
      }
    }
  }

  // These take the four entries from 4 q on.
  DEVICE void addTo(u64 (&v)[4], int q, u32 factor) const {
    u32 w[2][4];
    UNROLL for (int d = 0; d < 8; d++) w[d / 4][d % 4] = (&digits[q / 2][d].x)[q % 2] ^ BIAS;
    turnBytes(w[0]), turnBytes(w[1]);
    UNROLL for (int i = 0; i < 4; i++) v[i] = addProduct(v[i], {w[0][i], w[1][i]}, factor);
  }
  DEVICE void set(const u64 (&v)[4], int q) {
    u32 w[2][4];
    UNROLL for (int i = 0; i < 4; i++) w[0][i] = v[i], w[1][i] = v[i] >> 32;
    turnBytes(w[0]), turnBytes(w[1]);
    UNROLL for (int d = 0; d < 8; d++) (&digits[q / 2][d].x)[q % 2] = w[d / 4][d % 4] ^ BIAS;
  }
};

// A tile's rows are chains, and its columns all digits of some tokens. The loud group's sums come first, and wait.
template <int DIGITS> struct Product {
  static constexpr int TOKENS = 192 / DIGITS, VALUES = 3 * TOKENS / 4;  // of a thread
  using Shape = tuple<int, tuple<int, int>, int, int>;
  using Tile = tuple<Int<Chains::LINES>, tuple<Int<TOKENS>, Int<DIGITS>>, Int<GROUP>>;
  using Cluster = tuple<_1, _2, _1>;
  using StrideA = tuple<i64, _1, _0>;
  using StrideB = tuple<tuple<i64, i64>, _1, _0>;
  using SwizzleA = GMMA::Layout_K_SW128_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = Twice;

  // A group's sums have five bytes.
  union alignas(16) Shared {
    u32 loud[48][256];
    uint2 rows[32][CHANNELS + 2];
  };
  struct Own {
    u32 tops[12];
  };

  Update u;
  int tokens, channels;

  static void run(Card &c, const Update &u, const Digits &x, int tokens, i64 pitch, const Chains &w) {
    Contraction<Product>::prepare(c, {u, tokens, w.channels}, {w.lines(), {tokens, DIGITS}, w.inputs, 1}, w.z, {w.inputs, {}, {}}, x.p,
                                  {{pitch, x.n}, {}, {}}, {{1, Raster::AlongM}, (int)u.loudGroup})();
  }

  template <class S, class T> DEVICE void operator()(const S &sums, T tile, u32 thread, Shared &shared, Own &own) const {
    int first = CHANNELS * get<0>(tile), chain = thread / 4, offsets[3] = {};
    UNROLL for (int t = 0; DIGITS == 2 && t < 3; t++) offsets[t] = __ldg(u.offsets + min(first + channelAt(CHAINS * t + chain), channels - 1));
    uint2 v[VALUES];
    UNROLL for (int i = 0; i < VALUES; i++) {
      u32 low = offsets[i % 3], upper = 0;
      UNROLL for (int d = 0; d < DIGITS; d++) {
        auto z = [&](int t) { return (u32)sums(t / 2 * 96 + t % 2 * 2 + d * TOKENS / 2 + i / 6 * 4 + i / 3 % 2); };
        u32 sum = z(i % 3) + 5 * z(i % 3 + 1);
        low += sum << 8 * d, upper = ((i32)upper >> 8) + sum + (d ? offsets[i % 3] >> 8 : offsets[i % 3] & 255);
      }
      v[i] = {low, u32((i32)upper >> (40 - 8 * DIGITS))};
    }
    if constexpr (DIGITS == 3) {
      if (get<3>(tile) == Twice::EARLY) {
        meetInEpilogue();
        UNROLL for (int i = 0; i < VALUES; i++) shared.loud[i][thread] = v[i].x, own.tops[i / 4] = __byte_perm(i % 4 ? own.tops[i / 4] : 0, v[i].y, 0x4321);
        return;
      }
      UNROLL for (int i = 0; i < VALUES; i++) {
        u64 all = addProduct((u64)v[i].y << 32 | v[i].x, {shared.loud[i][thread], (u32)(i8)(own.tops[i / 4] >> i % 4 * 8)}, u.loud);
        v[i] = {(u32)all, u32(all >> 32)};
      }
    }

    // 32 tokens at a time pass through shared memory, after which eight threads have a token.
    int end = get<1, 1>(tile) ? 0 : tokens;  // A tile past the last tokens looks like one of further digits.
#pragma unroll 1
    for (int round = 0; round < TOKENS / 32; round++) {
      int token = TOKENS * get<1, 0>(tile) + 32 * round + thread / 8, row = min(token, tokens - 1), channel = first + thread % 8 * 8;
      int runs = token < end ? (channels - channel + 63) >> 6 : 0;
      i64 at = u.rows.offset(row, u.width) + channel;
      Runs before, earlier, out;
      before.load(u.before, at, DIGITS == 2 ? min(u.before.count, 2) : u.before.count, runs);
      earlier.load(u.earlier, at, DIGITS == 2 ? 0 : u.earlier.count, runs);
      u32 keep = DIGITS == 2 ? u.carries[row] : u.keep, factor = u.weight * u.factors[row];
      meetInEpilogue();
      UNROLL for (int i = 0; i < 24; i++) shared.rows[i / 6 * 8 + thread % 4 * 2 + i / 3 % 2][i % 3 * CHAINS + chain] = v[i];
      UNROLL for (int i = 24; i < VALUES; i++) v[i - 24] = v[i];
      meetInEpilogue();

      bool adding = DIGITS == 3 && u.earlier.count;
      u64 fours[6][4], bias = WIDE_BIAS * (1 - (u64)(u.before.count ? keep : 0) - adding);
      UNROLL for (int i = 0; i < 24; i += 2) {
        uint4 two = *(uint4 *)&shared.rows[thread / 8][i % 8 * 24 + i / 8 * 16 + thread % 8 * 2];
        fours[i / 4][i % 4] = addProduct(bias, {two.x, two.y}, factor), fours[i / 4][i % 4 + 1] = addProduct(bias, {two.z, two.w}, factor);
      }
      UNROLL for (int q = 0; q < 6 && u.before.count; q++) before.addTo(fours[q], q, keep);
      UNROLL for (int q = 0; q < 6 && adding; q++) earlier.addTo(fours[q], q, 1);
      UNROLL for (int q = 0; q < 6; q++) out.set(fours[q], q);
      out.store(u.out, at, runs);
    }
  }
};

}  // namespace

void Chains::fill(Card &c, const Digits &w, int pitch) const {
  REQUIRE(w.count <= 2 && inputs % GROUP == 0 && channels % 8 == 0);
  chainLines<<<dim3(ceilDiv(inputs, 2048), CHAINS, lines() / LINES), 128, 0, c.stream>>>(*this, w, pitch);
}

void Update::operator()(Card &c, const Digits &x, int tokens, int pitch, const Chains &w) const {
  REQUIRE((loudGroup ? GROUP * loudGroup : w.inputs) < 1 << 15);  // so that a digit's sums fit a word
  REQUIRE(out.count <= 7 && earlier.count <= 7 && before.count <= (x.count == 2 ? 2 : 7) && width % 8 == 0);
  (x.count == 2 ? Product<2>::run : Product<3>::run)(c, *this, x, tokens, pitch, w);
}

}  // namespace ints
