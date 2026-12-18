// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction lay, and what others need of parts with blocks.
#include "blocks.cuh"

#include <numeric>

namespace {

constexpr int WARPS = 8, WIDEST = 512;

__device__ __forceinline__ void copyLine(i8 *to, const i8 *from, u32 len, u32 width) {
  const u32 i = threadIdx.x % 32 * 16;
  if (i >= width) return;
  uint4 x{};
  if (i + 16 <= len && (size_t)from % 16 == 0) {
    x = __ldcs((const uint4 *)(from + i));
  } else {
    for (u32 k = 0; k < 16 && i + k < len; k++) (&x.x)[k / 4] |= u32(u8(from[i + k])) << k % 4 * 8;
  }
  *(uint4 *)(to + i) = x;
}

// Each lane finds one place, and the warp copies them all.
__global__ void __launch_bounds__(32 * WARPS) gatherKernel(i8 *to, int digits, i64 digitStride, u32 pitch, u32 take, Gathering from, u32 first, u32 len) {
  const u32 start = (blockIdx.x * WARPS + threadIdx.x / 32) * 32, mine = start + threadIdx.x % 32;
  const Gathered *block = nullptr;
  const i8 *line = mine < take ? from.find(first + blockIdx.y * len + mine, block) : nullptr;
  const u32 sizes = line ? block->len | block->digits << 16 : 0;
  const i64 stride = line ? block->digitStride : 0;
  to += ((i64)blockIdx.y * pitch + start) * from.width;
  for (int d = 0; d < digits; d++, to += digitStride, line += stride) {
#pragma unroll 8
    for (u32 k = 0; k < 32; k++) {
      const i8 *p = (const i8 *)__shfl_sync(~0u, (u64)line, k);
      const u32 its = __shfl_sync(~0u, sizes, k);
      if (start + k < pitch) copyLine(to + k * from.width, p, d < its >> 16 ? its & 0xffff : 0, from.width);
    }
  }
}

__global__ void __launch_bounds__(32 * WARPS) fillKernel(i8 *to, Gathered from, u32 lines, u32 width) {
  const u32 number = blockIdx.x * WARPS + threadIdx.x / 32;
  if (number >= lines) return;
  const i8 *line = from.p + blockIdx.y * from.digitStride;
  for (u32 d = from.dims, rest = number; d--; rest /= from.n[d]) line += rest % from.n[d] * from.s[d];
  copyLine(to + ((i64)blockIdx.y * lines + number) * width, line, from.len, width);
}

}  // namespace

Blocks::Blocks(Card &c, const Json &part) : rows(part["rows"].num()), len(part["len"].num()), width(std::gcd<i64>(len, WIDEST)) {
  for (const Json &j : part["blocks"]) {
    width = std::gcd(width, j["at"].num());
    for (size_t d = 0; d + 1 < j["to"].size(); d++) width = std::gcd(width, j["to"][d].num());
  }
  REQUIRE(width % 16 == 0 && std::ssize(rows) * (len / width) < 1l << 32);
  for (const Json &j : part["blocks"]) {
    const View v = c.view(j);
    const std::vector<i64> n = j["dims"].nums(), to = j["to"].nums();
    const i64 digit = j["digit"].num(), digits = j["digits"].num();
    REQUIRE(v.b->kind == Buffer::Int && !v.b->bf16 && digit + digits <= v.b->digits && n.back() <= width && v.s.back() == 1 && to.back() == 1);
    Gathered b{(const i8 *)v.p + digit * v.b->n, v.b->n};
    b.first = b.last = j["at"].num() / width, b.len = n.back(), b.digits = digits, b.odd = (v.o | v.c | v.b->n) % 16;
    i64 reach = v.o + v.c * c.id + n.back();
    for (size_t d = 0; d + 1 < n.size(); d++) {
      const bool follows = d && to[d - 1] == n[d] * to[d] && v.s[d - 1] == n[d] * v.s[d];
      REQUIRE(v.s[d] >= 0 && (!d || to[d - 1] >= n[d] * to[d]) && b.dims + !follows <= Gathered::DIMS);
      b.dims += !follows;
      b.n[b.dims - 1] = n[d] * (follows ? b.n[b.dims - 1] : 1), b.to[b.dims - 1] = to[d] / width, b.s[b.dims - 1] = v.s[d];
      b.last += (n[d] - 1) * to[d] / width, reach += (n[d] - 1) * v.s[d];
    }
    REQUIRE(reach <= v.b->n && b.last < rows.size() * (len / width));
    blocks.push_back(b);
  }
  std::ranges::sort(blocks, {}, &Gathered::first);
  for (size_t i = 2; i < blocks.size(); i++) REQUIRE(blocks[i - 2].last < blocks[i].first);
  measureRows();
}

void Blocks::measureRows() {
  std::ranges::fill(rows, Row());
  for (const Gathered &b : blocks)
    for (i64 r = b.first * width / len; r <= b.last * width / len; r++)
      rows[r] = {std::max(rows[r].len, std::min(len, (b.last + 1) * width - r * len)), std::max<int>(rows[r].digits, b.digits)};
}

Gathering Blocks::within(const Gathered *all, i64 first, i64 end) const {
  const i64 from = std::ranges::find_if(blocks, [&](auto &b) { return b.last >= first; }) - blocks.begin();
  const i64 to = std::ranges::lower_bound(blocks, end, {}, &Gathered::first) - blocks.begin();
  return {all + from, u32(std::max<i64>(to - from, 0)), u32(width)};
}

Step Blocks::gather(Card &c, i8 *to, int digits, i64 digitStride, i64 count, i64 pitch, i64 take, i64 from) const {
  REQUIRE((pitch | take | from) % width == 0 && digitStride % 16 == 0 && count < 1 << 16);
  const Gathering some = within(c.constant(blocks), from / width, (from + (count - 1) * len + take) / width);
  return [=, &c, pitch = pitch / width, take = take / width, from = from / width, len = len / width] {
    gatherKernel<<<dim3(ceilDiv(pitch, 32 * WARPS), count), 32 * WARPS, 0, c.stream>>>(to, digits, digitStride, pitch, take, some, from, len);
  };
}

Step Blocks::fillLines(Card &c) {
  std::vector<std::tuple<i8 *, Gathered, i64>> copies;
  for (Gathered &b : blocks) {
    if (b.len == width && std::accumulate(b.s, b.s + b.dims, (i64)b.odd, std::bit_or()) % 16 == 0) continue;
    const i64 lines = std::accumulate(b.n, b.n + b.dims, 1l, std::multiplies());
    b.p = std::get<0>(copies.emplace_back(c.scratch<i8>(b.digits * lines * width), b, lines));
    b.len = width, b.digitStride = lines * width;
    for (i64 d = b.dims, step = width; d--; step *= b.n[d]) b.s[d] = step;
  }
  return [=, &c, width = width] {
    for (auto &[to, from, lines] : copies) fillKernel<<<dim3(ceilDiv(lines, WARPS), from.digits), 32 * WARPS, 0, c.stream>>>(to, from, lines, width);
  };
}

INSTRUCTION(lay) {
  const Buffer &out = c.buffer(j["out"]);
  Blocks part(c, j["parts"][0]);
  if (const i64 width = std::gcd(part.width, std::gcd(out.n, j["from"].num())); width < part.width) {
    for (Gathered &b : part.blocks) {
      REQUIRE(b.len <= width && width % 16 == 0);
      b.first *= part.width / width, b.last *= part.width / width;
      for (u32 &to : b.to) to *= part.width / width;
    }
    part.width = width;
  }
  return part.gather(c, c.at<i8>(j["out"]), out.digits, out.n, 1, out.n, out.n, j["from"].num());
}
