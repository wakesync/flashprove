// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The lines "planes", "forward" and "tapes", for check matrices and tapes that are committed (spec/MACHINE.md, section 13).
#include "matrix.h"
#include "runtime.h"

namespace {

#define UNROLL _Pragma("unroll")

constexpr int MOST_K = 11, PARTS = 4;

// A cell's digits, the lowest first. Its part's is last, and lowest in the number given.
struct Digits {
  int n = 0, bits[5], shift[5];

  Digits() = default;
  Digits(const Json &list, int cards) {
    REQUIRE(list.size() <= 5);
    for (int next = ceilLog2(cards); i64 b : list.nums()) bits[n] = b, shift[n++] = next, next += b;
    if (cards > 1) shift[n - 1] = 0;
  }
  int planes() const {
    int total = 0;
    for (int d = 0; d < n; d++) total += 1 << bits[d];
    return total;
  }
  // For four cells at once, of which the live ones have a byte of ones.
  __device__ u32 *spell(u32 *to, u32 pitch, const u32 (&cells)[4], u32 live) const {
    for (int d = 0; d < n; d++) {
      u32 digits = 0;
      UNROLL for (int i = 0; i < 4; i++) digits |= (cells[i] >> shift[d]) % (1 << bits[d]) << 8 * i;
      for (u32 v = 0; v < 1u << bits[d]; v++, to += pitch) *to = __vseteq4(digits, v * 0x01010101) & live;
    }
    return to;
  }
};

// A byte of -1 for each set bit, and of 1 for the others.
__device__ u32 signsOf(u32 bits) { return (bits * 0x204081 & 0x01010101) * 0xfe | 0x01010101; }

struct Spelling {
  Digits cubes[DEALINGS], blocks[DEALINGS];
  u32 *out[1 + DEALINGS];
  u32 card, cards, run;
};

__global__ void layPlaces(CheckMatrix K, Spelling s, Peers<uint2> shares) {
  const u32 pitch = K.slots / s.cards / 4, i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= pitch) return;
  const u32 x = (4 * i / s.run * s.cards + s.card) * s.run + 4 * i % s.run, secret = K.signs[x / 32] >> x % 32 & 15;
  u32 *to = s.out[0] + i;
  to[0] = signsOf(secret), to[pitch] = signsOf(secret) ^ *(const u32 *)(K.dealings[0].flips + x) * 0xfe;
  to += 2 * pitch;
  for (int d = 1; d < DEALINGS; d++) {
    const Dealing &D = K.dealings[d];
    u32 slots[4], flips = secret;
    UNROLL for (int e = 0; e < 4; e++) slots[e] = (&shares.p[x / K.share][x % K.share + e].x)[d - 1], flips ^= slots[e] / FLIP << e, slots[e] %= FLIP;
    for (int q = 0; q <= D.k; q++, to += pitch) {
      u32 held = 0;
      UNROLL for (int e = 0; e < 4; e++) held |= D.inHalf(slots[e], q) * 0xffu << 8 * e;
      *to = signsOf(flips) & held;
    }
    UNROLL for (int e = 0; e < 4; e++) slots[e] >>= D.k;
    to = s.cubes[d].spell(to, pitch, slots, ~0u);
  }
}

__global__ void laySums(CheckMatrix K, Spelling s) {
  const Dealing &D = K.dealings[blockIdx.y];
  const u32 pitch = (D.slots >> D.k) / s.cards * 4, i = blockIdx.x * blockDim.x + threadIdx.x;
  if (i >= pitch) return;
  u32 inputs[4] = {}, live = 0, *to = s.out[1 + blockIdx.y] + i;
  UNROLL for (int e = 0; e < 4; e++)
    if (u32 q = i % 4 * 4 + e; q <= D.k) inputs[e] = D.position[(i / 4 * s.cards + s.card) * (D.k + 1) + q], live |= 0xffu << 8 * e;
  for (int l = 0; l < BLOCK_SUMS; l++, to += pitch) {
    u32 four = 0;
    UNROLL for (int e = 0; e < 4; e++) four |= (u32)(u8)D.coefficientAt(inputs[e], l) << 8 * e;
    *to = four & live;
  }
  UNROLL for (int e = 0; e < 4; e++) inputs[e] /= D.block, inputs[e] = inputs[e] % (D.blocks / 2) * 2 + inputs[e] / (D.blocks / 2);
  s.blocks[blockIdx.y].spell(to, pitch, inputs, live);
}

struct Forward {
  const Fe *high, *low;
  Fe *out[DEALINGS + 1];
  u32 grainBits, count, card, cards, blocks;  // in a half
};

// A lane takes a cube for one of the vectors, and a warp one part of its slots.
__global__ void __launch_bounds__(32 * PARTS) addHalves(CheckMatrix K, Forward f) {
  __shared__ Fe parts[PARTS][MOST_K + 1][32];
  const Dealing &D = K.dealings[blockIdx.y];
  const u32 lane = threadIdx.x % 32, part = threadIdx.x / 32, tasks = (D.slots >> D.k) / f.cards * f.count;
  if (32 * blockIdx.x >= tasks) return;
  const u32 task = min(32 * blockIdx.x + lane, tasks - 1), t = task % f.count, first = (task / f.count * f.cards + f.card) << D.k, n = (1 << D.k) / PARTS;
  const bool near = !blockIdx.y && D.k <= f.grainBits;  // All places then share their high factor.
  Fe z[MOST_K + 1];  // The last is the total.
  UNROLL for (int q = 0; q <= MOST_K; q++) z[q] = Fe{};
  for (u32 a = part * n; a < (part + 1) * n; a += 8) {
    Fe p[8];
    UNROLL for (int i = 0; i < 8; i++) {
      const u32 dealt = D.place(first + a + i), x = dealt % FLIP;
      Fe v = f.low[x % (1 << f.grainBits) * f.count + t];
      if (!near) v *= f.high[(x >> f.grainBits) * f.count + t];
      p[i] = dealt & FLIP ? -v : v;
    }
    z[0] += (p[1] + p[3]) + (p[5] + p[7]);
    UNROLL for (int i = 0; i < 8; i += 2) p[i] += p[i + 1];
    z[1] += p[2] + p[6], p[4] += p[6], z[2] += p[4], p[0] += p[2] + p[4], z[MOST_K] += p[0];
    UNROLL for (int q = 3; q < MOST_K; q++)
      if (a >> q & 1) z[q] += p[0];
  }
  z[MOST_K] -= z[0];
  UNROLL for (int q = 0; q <= MOST_K; q++) parts[part][q][lane] = z[q];
  __syncthreads();
  for (u32 q = part; q < 16; q += PARTS) {
    Fe total{};
    for (int i = 0; i < PARTS && q <= D.k; i++) total += parts[i][q < D.k ? q : MOST_K][lane];
    f.out[blockIdx.y][((size_t)task / f.count * 16 + q) * f.count + t] = near ? total * f.high[(first >> f.grainBits) * f.count + t] : total;
  }
}

// A thread takes four check sums of a block, and mixes this card's first sums.
__global__ void __launch_bounds__(128) mixHalves(CheckMatrix K, Forward f) {
  const Dealing &D = K.dealings[blockIdx.y];
  const u32 i = blockIdx.x * blockDim.x + threadIdx.x, t = i % f.count, l = i / f.count % 4 * 4, half = blockIdx.z, own = i / f.count / 4;
  if (own >= f.blocks) return;
  const u32 first = (half * D.blocks / 2 + own) * D.block, end = own < D.blocks / 2 ? first + D.block : 0;
  WordAcc sums[4], less;
  for (u32 input = first; input < end; input++) {
    const u32 sum = D.order[input], cube = sum / (D.k + 1);
    if (cube % f.cards != f.card || sum >= D.firstSums()) continue;
    const Fe z = f.out[blockIdx.y][((size_t)cube / f.cards * 16 + sum % (D.k + 1)) * f.count + t];
    less.add(z, 128);
    UNROLL for (int e = 0; e < 4; e++) sums[e].add(z, D.coefficientAt(input, l + e) + 128);
  }
  UNROLL for (int e = 0; e < 4; e++) f.out[DEALINGS][(((2 * t + half) * DEALINGS + blockIdx.y) * f.blocks + own) * BLOCK_SUMS + l + e] = sums[e].value() - less.value();
}

}  // namespace

INSTRUCTION(planes) {
  const CheckMatrix K = c.attached<CheckMatrix>(j["matrix"]);
  Spelling s{.card = (u32)c.id, .cards = (u32)c.cards, .run = u32(j["block"].num() / c.cards)};
  i64 rows = 2, most = 0;
  std::array<i64, 1 + DEALINGS> used, rest;
  for (int d = 0; d < DEALINGS; d++) {
    const i64 cubes = (K.slots >> K.dealings[d].k) / c.cards;
    s.cubes[d] = {j["bits"][d][0], c.cards}, s.blocks[d] = {j["bits"][d][1], 2};
    rows += d ? K.dealings[d].k + 1 + s.cubes[d].planes() : 0, most = std::max(most, cubes);
    used[1 + d] = 16 * cubes * (BLOCK_SUMS + s.blocks[d].planes());
  }
  used[0] = rows * (K.slots / c.cards);
  for (int i = 0; i <= DEALINGS; i++) s.out[i] = c.at<u32>(j["out"][i]), REQUIRE((rest[i] = c.buffer(j["out"][i]).n - used[i]) >= 0);
  REQUIRE(s.run % 4 == 0 && K.slots % (s.run * c.cards) == 0);
  return [=, &c] {
    for (int i = 0; i <= DEALINGS; i++) CUDA(cudaMemsetAsync((u8 *)s.out[i] + used[i], 0, rest[i], c.stream));
    layPlaces<<<ceilDiv(K.slots / c.cards, 4 * 256), 256, 0, c.stream>>>(K, s, c.peers(K.slotsOf));
    laySums<<<dim3(ceilDiv(4 * most, 256), DEALINGS), 256, 0, c.stream>>>(K, s);
    c.barrier();  // The matrix may be freed next.
  };
}

INSTRUCTION(forward) {
  const CheckMatrix K = c.attached<CheckMatrix>(j["matrix"]);
  Forward f{c.at<Fe>(j["high"]), c.at<Fe>(j["low"]), {}, (u32)ceilLog2(j["grain"].num()), (u32)j["count"].num(), (u32)c.id, (u32)c.cards, 0};
  i64 most = 0;
  for (int d = 0; d < DEALINGS; d++) {
    const i64 cubes = (K.slots >> K.dealings[d].k) / c.cards;
    REQUIRE(K.dealings[d].k <= MOST_K && cubes * c.cards << K.dealings[d].k == K.slots && c.buffer(j["out"][d]).n == 16 * cubes * f.count);
    f.blocks = std::max(f.blocks, K.dealings[d].blocks / 2), most = std::max(most, cubes);
  }
  for (int i = 0; i <= DEALINGS; i++) f.out[i] = c.at<Fe>(j["out"][i]);
  REQUIRE(c.buffer(j["out"][DEALINGS])
              .n == 2 * DEALINGS * BLOCK_SUMS * f.blocks * f.count);
  REQUIRE(c.buffer(j["high"]).n == (K.slots >> f.grainBits) * f.count && c.buffer(j["low"]).n == j["grain"].num() * f.count);
  return [=, &c] {
    addHalves<<<dim3(ceilDiv(most * f.count, 32), DEALINGS), 32 * PARTS, 0, c.stream>>>(K, f);
    mixHalves<<<dim3(ceilDiv(4 * f.blocks * f.count, 128), DEALINGS, 2), 128, 0, c.stream>>>(K, f);
  };
}

INSTRUCTION(tapes) {
  return [&c, out = c.at<Fe>(j["out"]), in = c.at<Fe>(j["in"]), n = j["files"].size()] {
    CUDA(cudaMemcpyAsync(out, in, n * sizeof(Fe), cudaMemcpyDefault, c.stream));
  };
}
