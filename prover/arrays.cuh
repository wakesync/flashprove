// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The jobs of copy, index, eq, bitweights, spell, tobits, coins, coinbits and draw.
#pragma once
#include "padding.h"
#include "views.h"

namespace tasks {

__device__ __forceinline__ i64 threadNumber(u32 block) { return (i64)block * BLOCK + threadIdx.x; }

// Writes an output on some cards, with neighbouring blocks for the different cards.
struct Writer {
  i64 threads;
  u32 cards;
  Peers<void> out;
};

// A thread copies up to PIECES pieces, a gap apart in one dim.
struct CopyJob : Writer {
  static constexpr int PIECES = 8;
  const void *in;
  i64 size = 1, gap = 1, outStride, inStride;
  i64 end = INT64_MAX;  // The pieces of "in" from here on are 0.
  Distinct written;     // the pieces of "in"
  Path first, to, from;
  Paths paths;
};

template <class Piece> struct PER_FIELD Copy : CopyJob {
  static constexpr Kind KIND = sizeof(Piece) == 16 ? Kind::CopyElements : sizeof(Piece) == 4 ? Kind::CopyWords : Kind::Alone;
  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    i64 x = threadNumber(block / cards);
    if (x >= threads) return;
    i64 start = paths.follow(from, x), left = size - paths.follow(first, x);
    Piece pieces[PIECES] = {};
    for (int t = 0; t < PIECES; t++)
      if (t * gap < left && start + t * inStride < end) pieces[t] = ((const Piece *)in)[written.source(start + t * inStride)];
    Piece *target = (Piece *)out.p[block % cards] + paths.follow(to, x);
    for (int t = 0; t < PIECES; t++)
      if (t * gap < left) target[t * outStride] = pieces[t];
  }
};

struct PER_FIELD Index : Writer {
  static constexpr Kind KIND = Kind::Index;
  static constexpr int CAPACITY = 16;
  struct Term {
    const u32 *list;
    u32 div, mod, mul;
    Path path;
  };
  u32 offset;
  int count;
  Path to, linear;
  Term terms[CAPACITY];
  Paths paths;

  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    i64 x = threadNumber(block / cards);
    if (x >= threads) return;
    u32 total = offset + paths.follow(linear, x);
#pragma unroll 1
    for (int k = 0; k < count; k++) {
      const Term term = terms[k];
      u32 y = term.list[paths.follow(term.path, x)] / term.div;
      total += term.mul * (term.mod ? y % term.mod : y);
    }
    ((u32 *)out.p[block % cards])[paths.follow(to, x)] = total;
  }
};

// A block writes some rows of entries, each the product of a factor for its row and one for its column.
// Half of its threads find the first kind of factors, and half the second.
struct PER_FIELD Eq {
  static constexpr Kind KIND = Kind::Eq;
  static constexpr int SIDE = BLOCK / 2, SIDE_BITS = ceilLog2(SIDE);
  Fe *out;
  const Fe *point;
  i64 n;
  int bits, rows;

  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    __shared__ Fe r[64], factors[2][SIDE];
    if (threadIdx.x < bits) r[threadIdx.x] = point[threadIdx.x];
    __syncthreads();
    int half = threadIdx.x / SIDE, column = threadIdx.x % SIDE;
    i64 first = (i64)block * rows * SIDE, i = half ? first + column * SIDE : column;
    Fe product{1};
#pragma unroll 1
    for (int a = half * SIDE_BITS; a < bits && (half || a < SIDE_BITS); a++) product *= i >> a & 1 ? r[a] : Fe{1} - r[a];
    factors[half][column] = product;
    __syncthreads();
    i = first + threadIdx.x;
#pragma unroll 1
    for (int row = half; row < rows && i < n; row += 2, i += BLOCK) out[i] = factors[0][column] * factors[1][row];
  }
};

// Transposes the 32 x 32 matrix of bits whose rows are a warp's words.
__device__ __forceinline__ u32 transposeWarp(u32 word) {
  u32 mask = 0xffff;
  for (int d = 16; d; d /= 2, mask ^= mask << d) {
    u32 other = __shfl_xor_sync(~0u, word, d), keep = threadIdx.x & d ? ~mask : mask;
    word = (word & keep) | (__funnelshift_l(other, other, threadIdx.x & d ? 32 - d : d) & ~keep);
  }
  return word;
}

// A thread takes a column, and looks up the sum of the weights for four rows at a time.
struct PER_FIELD BitWeights {
  static constexpr Kind KIND = Kind::BitWeights;
  Fe *out;
  const u32 *bits;
  const Fe *w;
  i64 n, blocks, period;  // so many blocks share each period

  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    const i64 first = block / blocks * period, left = min(n - first, period);
    __shared__ u64 lo[32 * 16], hi[32 * 16];  // apart, so that look-ups don't collide in the banks
    for (int i = threadIdx.x; i < 32 * 16; i += BLOCK) {
      Fe sum{};
      for (int b = 0; b < 4; b++) {
        Fe weight = w[block / blocks * 128 + i / 16 * 4 + b];
        if (i >> b & 1) sum += weight;
      }
      lo[i] = sum.lo, hi[i] = sum.hi;
    }
    __syncthreads();
    for (i64 j = threadNumber(block % blocks); j < roundUp(left, 32); j += blocks * BLOCK) {
      u128 low = 0, high = 0;
#pragma unroll
      for (int q = 0; q < 4; q++) {
        u32 column = transposeWarp(bits[j / 32 * 128 + 32 * q + threadIdx.x % 32]);
        for (int k = 0; k < 8; k++) {
          int i = (8 * q + k) * 16 + (column >> 4 * k & 15);
          low += lo[i], high += hi[i];
        }
      }
      high += low >> 64;
      if (j < left) out[first + j] = reduceShort(high << 64 | (u64)low, high >> 64);
    }
  }
};

// Signed digits are those of the number plus a bias, less the bias's.
struct PER_FIELD Spell {
  static constexpr Kind KIND = Kind::Spell;
  Fe bias, *out;
  const Fe *in, *w;
  i64 n, width;

  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    const i64 i = threadNumber(block);
    if (i >= n) return;
    WordAcc low, high;
    auto add = [&](Fe weight, u64 digit) {
      low.add(weight, digit & ~0ull >> (64 - width));
      if (width == 64) high.add(weight, digit >> 32);
    };
    Fe x = narrow(wide(in[i]) + wide(bias)), back{};
#pragma unroll 1
    for (int j = 0, at = 0; at < 128; back -= w[j++], at += width) add(w[j], (at < 64 ? x.lo : x.hi) >> at % 64);
    add(back, bias.lo);
    out[i] = width == 64 ? mulAdd(high.value(), Fe{1ull << 32}, low.value()) : low.value();
  }
};

struct PER_FIELD ToBits {
  static constexpr Kind KIND = Kind::ToBits;
  u32 *out;
  const u32 *in;
  i64 n, columns;

  __device__ __forceinline__ void run(u32 block, const Digest &) const {
    const i64 j = threadNumber(block);
#pragma unroll
    for (int k = 0; k < 4; k++) {
      const u32 word = transposeWarp(j < n ? in[4 * j + k] : 0);
      if (j < columns) out[j / 32 * 128 + 32 * k + j % 32] = word;
    }
  }
};

// A thread takes one string, and fills some of the n outputs from it.
struct PER_FIELD Coins {
  static constexpr Kind KIND = Kind::Coins;
  enum Use : i64 { Elements, Columns, Flips, Draws, Bytes } use;
  void *out;
  i64 n;
  u64 first, places;

  HD i64 strings() const { return use == Columns ? n / 2 : use == Flips ? ceilDiv(n, 256) : use == Bytes ? ceilDiv(n, 32) : n; }

  __device__ __forceinline__ void run(u32 block, const Digest &seed) const {
    const i64 i = threadNumber(block);
    if (i >= strings()) return;
    const Digest x = Stream{seed, first}.string(i);
    if (use == Columns || use == Bytes) {  // A buffer's memory ends on a multiple of 32.
      ((Digest *)out)[i] = x;
#ifdef CHAIN
    } else if (use == Flips) {
#pragma unroll
      for (int k = 0; k < 4; k++) {
        u64 bits = x.w[k];
#pragma unroll 1
        for (i64 at = 256 * i + 64 * k, end = min(n, at + 64); at < end; at += 4, bits >>= 4)  // the buffer's memory ends on a multiple of four
          *(uint4 *)((u32 *)out + at) = {u32(bits) & 1, u32(bits) >> 1 & 1, u32(bits) >> 2 & 1, u32(bits) >> 3 & 1};
      }
    } else if (use == Draws) {
      const u64 lowest = i * places / n;
      ((u32 *)out)[i] = lowest + Stream::modulo(x, (i + 1) * places / n - lowest);
#endif
    } else {
      ((Fe *)out)[i] = Stream::coinOf(x);
    }
  }
};

}  // namespace tasks
