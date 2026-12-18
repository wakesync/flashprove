// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// bfloat16 numbers as limbs (spec/MACHINE.md, section 14).
//
// Most numbers of a tensor lie in a *window* of exponents, where they are short integers of one unit; so does 0.
// Kernels take those together, and the *unusual* ones singly. The window changes no result.
#pragma once
#include <cuda_bf16.h>
#include <cuda_pipeline.h>

#include "halves.cuh"
#include "padding.h"

constexpr int LIMBS = 4, USUAL_LIMB = 1;  // which has the sizes from 2^-62 to 4

struct Limb {
  int number;
  i128 value;

  __device__ __forceinline__ explicit Limb(u32 word) {
    const int shift = Bf16::exponent(word) - 1;
    const i128 size = (u128)Bf16::mantissa(word) * (1ull << shift % 64);
    number = shift / 64, value = word & 0x8000 ? -size : size;
  }
};

// 16 signed digits of a number that is a mod p.
__device__ __forceinline__ u128 signedDigits(Fe a) {
  const Fe half{0x8080808080808080, 0x8080808080808080};
  return wide(a + half) ^ wide(half);
}

// The sum of 256^d s[d] over 16 numbers.
__device__ __forceinline__ Fe joinDigits(const int4 *s) {
  auto word = [&](int i) { return (i128)(s[i].x + s[i].y * 256ll + s[i].z * 65536ll + s[i].w * 16777216ll); };
  i128 low = word(0) + (word(1) << 32), high = word(2) + (word(3) << 32);
  low -= (i128)WRAP << 32, high += (i128)1 << 96;  // adding 2^32 p makes it positive
  high += low >> 64;
  return reduceShort((u128)high << 64 | (u64)low, high >> 64);
}

struct alignas(16) Window {
  u32 under, top, scale;  // each in both halves
  int shift;              // of its unit

  // Sets the unusual numbers to 0. Bit i + 16 k of the result says that half k of word i was one.
  template <int N> __device__ __forceinline__ u32 sift(u32 (&words)[N]) const {
    auto sizes = [&](int i) { return words[i] & ~0x80008000u; };
    u32 floor = under, ceiling = top, found = 0;
#pragma unroll
    for (int i = 0; i < N; i++) {
      floor = __viaddmin_u16x2(sizes(i ^ 1), 0xffffffff, floor);  // Less 1, a 0 is the largest.
      if (i % 2) ceiling = __vimax3_u16x2(sizes(i - 1), sizes(i), ceiling);
    }
    if (floor == under && ceiling == top) return 0;
#pragma unroll
    for (int i = 0; i < N; i++) {
      auto over = [&](u32 bound) { return sizes(i) + (0x7fff7fff - bound); };
      const u32 unusual = (over(0) & ~over(under) | over(top)) >> 15 & 0x10001;
      words[i] &= ~(unusual * 0xffff), found |= unusual << i;
    }
    return found;
  }
  static __device__ __forceinline__ u32 firstOf(u32 found) { return (__ffs(found) - 1) % 16 * 2 + !(found & 0xffff); }

  __device__ __forceinline__ __nv_bfloat16 inUnits(u32 two, int k) const {
    const __nv_bfloat162 scaled = __hmul2((const __nv_bfloat162 &)two, (const __nv_bfloat162 &)scale);
    return k % 2 ? scaled.y : scaled.x;
  }
  __device__ __forceinline__ i32 integer(u32 two, int k) const { return __bfloat162int_rz(inUnits(two, k)); }
  __device__ __forceinline__ Whole whole(u32 two, int k) const {
    double value;
    asm("cvt.f64.bf16 %0, %1;" : "=d"(value) : "h"(__bfloat16_as_ushort(inUnits(two, k))));
    return {value, (u32)__double2loint(value + WHOLE)};
  }

  __device__ Fe unit() const { return {1ull << shift % 64}; }

  // A block of 256 threads picks a window for so many signed bytes, from a sample. With "limb" it lies in the usual limb.
  static __device__ Window of(const u16 *x, u64 n, int bytes, bool limb) {
    return of([=](u64 random, int k) { return x[__umul64hi(random, n) ^ (n % 4 ? 0 : k)]; }, bytes, limb);
  }
  static __device__ Window of(auto oneOfFour, int bytes, bool limb) {
    __shared__ u32 counts[256], best;
    counts[threadIdx.x] = best = 0;
    u32 sample[16], inside = 0;
#pragma unroll
    for (int i = 0; i < 16; i++) sample[i] = oneOfFour((threadIdx.x * 4 + i / 4) * 0x9e3779b97f4a7c15, i % 4) >> 7 & 255;
    __syncthreads();
#pragma unroll
    for (u32 exponent : sample) atomicAdd(counts + exponent, 1);
    __syncthreads();
    for (int e = max((int)threadIdx.x - 15, 1); e <= threadIdx.x; e++) inside += counts[e];
    atomicMax(&best, inside ? inside << 8 | 255 - threadIdx.x : 128);
    __syncthreads();
    const int width = 8 * bytes - 8, highest = 255 - best % 256 + 3 * (bytes - 3);
    return upTo(highest, width, limb);
  }

  // A warp picks one for WordSums, around the mean exponent of some of these numbers.
  static __device__ __forceinline__ Window around(const u32 (&words)[16]) {
    u32 tally = 0;
#pragma unroll
    for (int i = 0; i < 4; i++)
      if (const u32 exponent = words[5 * i] >> (i < 2 ? 7 : 23) & 255) tally += exponent << 8 | 1;
    tally = __reduce_add_sync(~0u, tally) + (124 << 8 | 1);
    return upTo(__fdividef(tally >> 8, tally & 255) + 12, 30, false);
  }

  static __device__ __forceinline__ Window upTo(int exponent, int width, bool limb) {
    const int shift = max(min(exponent, limb ? 64 * USUAL_LIMB + 64 : 254) - width, limb ? 64 * USUAL_LIMB : 6);
    return {(128 * shift + 127) * 0x10001u, (128 * (shift + width) + 126) * 0x10001u, 128 * (260 - shift) * 0x10001u, shift};
  }
};

#ifdef MOD_Q
// A weight times any number, and times 2^134.
__device__ __forceinline__ Fe timesUnusual(const SignedWords &w, u32 word) {
  SteppedSums product;
  product.add(word & 0x8000 ? -Bf16::mantissa(word) : Bf16::mantissa(word), *(const int4 *)w.low);
  return product.value() * twoTo(Bf16::exponent(word));
}
#endif

__device__ __forceinline__ void addTo(i64 &total, i64 x) { atomicAdd((unsigned long long *)&total, x); }

// Of some equal pieces of a buffer, those that aren't all padding.
struct Alive {
  u32 size, own[3] = {1, 1, 1}, room[3] = {1, 1, 1};  // Each room counts the rooms before it.

  Alive(Card &c, const View &x, i64 n, i64 piece, Windows *read = nullptr) : size(ceilDiv(n, piece)) {
    const i64 entries = piece;
    for (int k = 0; auto [some, all] : nonzeroWindows(c, *x.b)) {
      if (k == 3 || all % piece || n % all || x.o % all || x.c % all || roundUp(some, piece) == all) continue;
      if (read) read->emplace_back(roundUp(some, piece), all);
      own[k] = ceilDiv(some, piece), room[k] = all / piece, size = size / room[k] * own[k], piece = all, k++;
    }
    REQUIRE(!size || 2 * (x.o + std::min(n, ((*this)[size - 1] + 1) * entries)) <= x.b->bytes);  // Absent experts may have no memory.
  }

  bool operator==(const Alive &) const = default;
  HD u32 operator[](u32 i) const {
    const u32 j = i / own[0], k = j / own[1];
    return i % own[0] + room[0] * (j % own[1] + room[1] * (k % own[2] + room[2] * (k / own[2])));
  }
  HD bool has(u32 i) const { return i % room[0] < own[0] && i / room[0] % room[1] < own[1] && i / room[0] / room[1] % room[2] < own[2]; }
};

__device__ __forceinline__ int4 signedWords(Fe a) {
  const SignedWords w = SignedWords::of(a);
  return make_int4(w.low[0], w.low[1], w.low[2], w.low[3]);
}

// A warp goes down 128 columns, and a thread takes four columns of eight rows at a time.
// place(row) points to the warp's column 8 (lane % 16), for up to 7 rows too many.
template <int WARPS> __device__ __forceinline__ void goDown(u32 rows, auto place, auto take) {
  __shared__ uint4 rings[WARPS][3][128];
  auto &ring = rings[threadIdx.x / 32];
  const u32 lane = threadIdx.x % 32;
  auto ask = [&](u32 row, u32 stage) {
#pragma unroll
    for (int r = 0; r < 4 && row < rows; r++) __pipeline_memcpy_async(ring[stage] + 32 * r + lane, place(row + 2 * r + lane / 16), 16);
    __pipeline_commit();
  };
  __builtin_assume(rows > 0);
  ask(0, 0), ask(8, 1);
#pragma unroll 1
  for (u32 row = 0, stage = 0; row < rows; row += 8, stage = stage < 2 ? stage + 1 : 0) {
    __pipeline_wait_prior(1), __syncwarp();
    alignas(8) u32 words[16];
#pragma unroll
    for (int r = 0; r < 8; r++) ((uint2 *)words)[r] = ((const uint2 *)ring[stage])[32 * r + lane];
    ask(row + 16, stage ? stage - 1 : 2);
    take(row, words);
  }
}

// Reads a line's parts once. It adds to the running fold if the line names one, and with t > 0 writes the values of this card's runs, on (row, point).
Step prepareLimbRows(Card &c, const Json &j, i64 t = 0, const Fe *points = nullptr, Fe *values = nullptr);
void dealLimbs(u16 *out, const u16 *in, i64 n, i64 quarter, cudaStream_t stream);
