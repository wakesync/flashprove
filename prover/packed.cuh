// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Packed weights: a head, a book of 2^bits pairs of bytes, the low byte of each weight's number in the book, the
// numbers' other bits, and for each pair outside the book (its index << 16 | the pair).
#pragma once
#include "padding.h"

namespace {

struct Head {
  static constexpr size_t BYTES = 256;
  u64 n, apart, bits, others;  // A pair's two bytes lie so far apart.

  HD size_t lows() const { return BYTES + (2 << bits); }
  HD size_t list() const { return lows() + n * bits / 8; }
};

// Where only a part of a padded matrix is packed: these rows, and so many of a row's units of 16 pairs.
struct Part {
  u32 units, own = 1, room = 1;  // The first counts those of the whole matrix.
  Runs rows{1, ~0u, ~0u};

  HD i64 find(u32 unit) const {
    const int row = room == 1 ? unit : rows.find(unit / room);
    return row < 0 || unit % room >= own ? -1 : (i64)row * own + unit % room;
  }
};

// A thread takes 16 pairs at a time, whose upper bits fill one High.
template <class High> __global__ void __launch_bounds__(256) unpackPairs(uint4 *to, const u8 *from, Head head, Part part) {
  constexpr int BITS = sizeof(High) / 2;
  __shared__ u16 book[256 << BITS];
  for (int i = threadIdx.x; i < 256 << BITS; i += 256) book[i] = ((const u16 *)(from + Head::BYTES))[i];
  __syncthreads();
  const u32 apart = (head.apart + 15) / 16;
  for (u32 unit = blockIdx.x * 256 + threadIdx.x; unit < part.units; unit += gridDim.x * 256) {
    const i64 at = part.find(unit);
    uint4 *first = to + unit + unit / apart * apart;
    if (at < 0) {
      first[0] = first[apart] = {};
      continue;
    }
    const uint4 lows = ((const uint4 *)(from + head.lows()))[at];
    const High high = ((const High *)(from + head.lows() + head.n))[at];
    u32 low[4] = {lows.x, lows.y, lows.z, lows.w}, x[8] = {};
#pragma unroll
    for (int i = 0; i < 16; i++) x[i / 2] |= (u32)book[u8(low[i / 4] >> i % 4 * 8) | u32(high >> BITS * i) % (1 << BITS) << 8] << i % 2 * 16;
    auto bytes = [&](u32 s) { return uint4{__byte_perm(x[0], x[1], s), __byte_perm(x[2], x[3], s), __byte_perm(x[4], x[5], s), __byte_perm(x[6], x[7], s)}; };
    if (head.apart == 1) first[0] = {x[0], x[1], x[2], x[3]}, first[1] = {x[4], x[5], x[6], x[7]};
    else first[0] = bytes(0x6420), first[apart] = bytes(0x7531);
  }
}

__global__ void unpackOthers(u8 *to, const u8 *from, Head head, Part part) {
  const u32 k = blockIdx.x * blockDim.x + threadIdx.x;
  if (k >= head.others) return;
  const u64 entry = ((const u64 *)(from + head.list()))[k], i = entry >> 16, first = i + i / head.apart * head.apart;
  if (i < 16ull * part.units) to[first] = entry, to[first + head.apart] = entry >> 8;
}

void unpack(Card &c, u8 *to, const u8 *from, Head head, Part part) {
  (head.bits == 10 ? unpackPairs<u32> : unpackPairs<u64>)<<<8 * c.sms, 256, 0, c.stream>>>((uint4 *)to, from, head, part);
  unpackOthers<<<head.others / 256 + 1, 256, 0, c.stream>>>(to, from, head, part);
}

}  // namespace
