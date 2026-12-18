// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The weights' code words are too large to keep, so an opening evaluates the rows again at its t points.
//
// A row is cut into lines of K entries. One product of byte matrices, the lines by the digits of x^0 .. x^(K-1),
// evaluates every line at every point x. A row's value is then the sum of its lines' values times x^0, x^K, x^2K, ...
#include <bit>
#include <numeric>
#include <optional>
#include <utility>

#include "blocks.cuh"
#include "commit.h"
#include "early.h"
#include "gemm.h"
#include "limbs.cuh"

namespace {

constexpr i64 SHORTEST = 1 << 10, LONGEST = 1 << 15;  // of lines
constexpr i64 MAX_LINES = 1 << 15, MAX_COPIED = 1 << 28;  // in one product

// The positions that these coins draw, and their points. The root has order 2^32.
__global__ void drawPoints(u32 *pos, Fe *x, int t, Stream coins, Fe root, u64 n, u64 cosetSize) {
  for (int q = threadIdx.x; q < t; q += blockDim.x) {
    const u64 position = drawPosition(coins, q, n);
    pos[q] = position, x[q] = pointAt(position, cosetSize, root);
  }
}

// Writes digit d of four numbers to to[d * stride].
__device__ void storeDigits(i8 *to, i64 stride, int digits, const u128 (&x)[4]) {
#pragma unroll
  for (int d = 0; d < 16; d++) {
    auto pair = [&](int i) { return __byte_perm(x[i] >> d / 4 * 32, x[i + 1] >> d / 4 * 32, 0x40 + d % 4 * 0x11); };
    if (d < digits) *(u32 *)(to + d * stride) = __byte_perm(pair(0), pair(2), 0x5410);
  }
}

// near[q][d][i] = digit d of x_q^i
__global__ void nearPowers(i8 *near, i64 len, const Fe *points) {
  int q = blockIdx.y, first = 4 * (blockIdx.x * blockDim.x + threadIdx.x), step = 4 * gridDim.x * blockDim.x;
  Fe x = points[q], jump = power(x, step - 3), y = power(x, first);
  for (i64 i = first; i < len; i += step) {
    u128 four[4];
#pragma unroll
    for (int k = 0; k < 4; k++) four[k] = signedDigits(y), y *= k < 3 ? x : jump;
    storeDigits(near + 16 * q * len + i, len, 16, four);
  }
}

// far[q][i] = x_q^(i SHORTEST)
__global__ void farPowers(Fe *far, i64 len, const Fe *points) {
  int q = blockIdx.x;
  Fe y = power(points[q], threadIdx.x * SHORTEST), jump = power(points[q], blockDim.x * SHORTEST);
  for (i64 i = threadIdx.x; i < len; i += blockDim.x, y *= jump) far[q * len + i] = y;
}

struct Rows {
  const i8 *p;
  bool field;
  int digits;
  i64 digitStride, rows, len, stride;
  bool aligned;  // on all cards
  Bf16 bf16;

  int entryBytes() const { return field ? sizeof(Fe) : bf16 ? 2 : 1; }
};

// to[digit][row][i], with zeros after the row's end up to padded.
__global__ void copyDigits(i8 *to, i64 padded, Rows from) {
  i64 row = blockIdx.y, i = 4 * (blockIdx.x * (i64)blockDim.x + threadIdx.x);
  u128 four[4] = {};
#pragma unroll
  for (int k = 0; k < 4; k++) {
    i64 entry = i + k, at = row * from.stride + entry;
    if (entry >= from.len) continue;
    if (from.field) {
      four[k] = signedDigits(((const Fe *)from.p)[at]);
    } else if (from.bf16) {
      four[k] = signedDigits(from.bf16.element(((const u16 *)from.p)[at]));
    } else {
      for (int d = from.digits; d--;) four[k] = four[k] << 8 | (u8)from.p[d * from.digitStride + at];
    }
  }
  storeDigits(to + blockIdx.y * padded + i, gridDim.y * padded, from.digits, four);
}

// One block adds to cols[row][q], from sums[digit][line][q][16]. The rows' lines follow one another.
__global__ void joinLines(Fe *cols, const int4 *sums, int digits, i64 all, const Fe *far, i64 farLen, int farStep) {
  i64 q = blockIdx.x, t = gridDim.x, row = blockIdx.y;
  int lines = all / gridDim.y, first = row * lines;
  Acc total;
  for (int i = threadIdx.x; i < digits * lines; i += blockDim.x) {
    int digit = i / lines, line = i % lines;
    Fe weight = far[q * farLen + line * farStep];
    if (digit) weight *= narrow((u128)1 << 8 * digit);
    total.add(weight, joinDigits(sums + 4 * ((digit * all + first + line) * t + q)));
  }
  Fe value = blockSum(total.value());
  if (threadIdx.x == 0) cols[row * t + q] += value;
}

// The values of a card's rows' entries and tails, on (row, q). A row's entries may come in one run from each card.
struct Strands {
  Peers<const Fe> runs;
  const Fe *tail;
  i64 count, across;
};

// A block takes a row.
__global__ void joinStrands(Strands strands, i64 tails, const Fe *points, int t, Fe *values) {
  for (int q = threadIdx.x; q < t; q += blockDim.x) {
    const i64 at = (i64)blockIdx.x * t + q;
    Fe jump = power(points[q], strands.across), entries{};
    for (i64 k = strands.count; k--;) entries = mulAdd(entries, jump, strands.runs.p[k][at]);
    values[at] = mulAdd(entries, power(points[q], tails), strands.tail[at]);
  }
}

// Some rows of one part, which go through one product.
struct Slab {
  Rows from;
  i64 firstRow, K, lines;  // of all rows
  bool inPlace;
  const Gemm *gemm;
  const EarlyPart *part = nullptr;
  Step gather;

  i64 allLines() const { return from.digits * lines; }
};

void cutIntoSlabs(std::vector<Slab> &slabs, const Rows &part, i64 firstRow) {
  if (!part.rows || !part.len) return;
  // Long lines make few sums, but a part should keep some 2,000 lines.
  u64 bytes = part.digits * part.rows * part.len;
  i64 K = std::clamp<i64>(std::min(std::bit_floor(bytes / 2048), std::bit_ceil<u64>(part.len)), SHORTEST, LONGEST);
  bool inPlace = part.entryBytes() == 1 && part.aligned && (part.rows == 1 || part.stride == part.len) && part.len % std::min<i64>(K, 4096) == 0;
  if (inPlace) K = std::gcd(K, part.len);
  i64 lines = ceilDiv(part.len, K), limit = inPlace ? MAX_LINES : std::min(MAX_LINES, MAX_COPIED / K);
  i64 rows = ceilDiv(part.rows, ceilDiv(part.rows, std::max<i64>(1, limit / (part.digits * lines))));
  for (i64 row = 0; row < part.rows; row += rows) {
    Rows some = part;
    some.p += row * part.stride * part.entryBytes();
    some.rows = std::min(rows, part.rows - row);
    slabs.push_back({some, firstRow + row, K, some.rows * lines, inPlace});
  }
}

// Drops the padding at the end of a part, and at the ends of its rows.
void trim(Rows &part, const View &v, const Live &live) {
  if (!live.known || v.c < 0 || part.stride <= 0) return;
  i64 width = live.columns.room, block = live.rows.room * width;
  part.rows = std::clamp<i64>(ceilDiv(live.end() - v.o, part.stride), 0, part.rows);
  if (part.len <= block && !(v.o % block || v.c % block || part.stride % block)) part.len = std::min(part.len, live.rows.own * width);
}

}  // namespace

std::function<void(Stream)> prepareColumns(Card &c, const Json &j, Fe *values) {
  i64 t = j["t"].num(), n = j["n"].num(), size = cosetSize(j), tails = j["tails"].num(), R = 0;
  u32 *pos = j.has("pos") && !j.has("cosets") ? c.at<u32>(j["pos"]) : c.scratch<u32>(t);
  std::vector<Slab> slabs;
  std::vector<std::pair<i64, EarlyPart *>> parts;  // with their first rows
  std::optional<Blocks> blocks;
  if (j["parts"].size() == 1 && j["parts"][0].has("blocks")) blocks.emplace(c, j["parts"][0]);
  const auto large = blocks ? blocks->takeLarge(c) : std::vector<Gathered>();
  for (i64 end; blocks && R < std::ssize(blocks->rows); R = end) {
    auto [len, digits] = blocks->rows[R];
    for (end = R; end < std::ssize(blocks->rows) && blocks->rows[end].len == len && blocks->rows[end].digits == digits;) end++;
    cutIntoSlabs(slabs, {nullptr, false, digits, 0, end - R, len, 0, false}, R);
  }
  const bool limbs = !blocks && j.has("across") && j["parts"].size() && c.buffer(j["parts"][0]).bf16.is;
  for (auto &part : j["parts"]) {
    if (limbs || blocks) break;
    parts.emplace_back(R, &c.attached<EarlyPart>(part));
    View v = c.view(part);
    bool field = v.b->kind == Buffer::Field, aligned = (v.o | v.c | v.b->n) % 16 == 0;
    Rows all{(i8 *)v.p, field, field ? 16 : v.b->digits, v.b->n, part["rows"].num(), part["len"].num(), part["stride"].num(), aligned};
    if ((all.bf16 = v.b->bf16)) all.digits = 16;
    REQUIRE(all.digits <= 16 && (!all.bf16 || (v.o | v.c | all.len | all.stride) % 2 == 0));
    trim(all, v, c.attached<Live>(part));
    cutIntoSlabs(slabs, all, R);
    for (Slab &s : slabs) s.part = s.part ? s.part : parts.back().second;
    R += part["rows"].num();
  }
  i64 across = j["across"].num(), runs = j["rows"].num() * (across ? c.cards : 1);
  REQUIRE(across ? R <= runs : R == runs);
  R = j["rows"].num();
  if (tails) cutIntoSlabs(slabs, {c.at<i8>(j["tail"]), true, 16, 0, R, tails, tails}, runs);

  i64 nearLen = SHORTEST, farLen = 0, mostLines = 0, mostCopied = 0;
  for (Slab &s : slabs) {
    nearLen = std::max(nearLen, s.K);
    farLen = std::max(farLen, ceilDiv(s.from.len, SHORTEST));
    mostLines = std::max(mostLines, s.allLines());
    if (!s.inPlace) mostCopied = std::max(mostCopied, s.allLines() * s.K);
  }
  i8 *near = c.scratch<i8>(16 * t * nearLen), *copied = c.scratch<i8>(mostCopied);
  Fe *points = j.has("pos") && j.has("cosets") ? c.at<Fe>(j["pos"]) : c.scratch<Fe>(t);
  Fe *strands = c.scratch<Fe>((runs + R) * t), *far = c.scratch<Fe>(t * farLen);
  i32 *sums = c.scratch<i32>(mostLines * 16 * t);
  for (Slab &s : slabs) {
    const i64 batch = s.inPlace ? s.from.digits : 1, m = s.allLines() / batch;
    s.gemm = Gemm::prepare(c, {m, 16 * t, s.K, s.K, nearLen, batch, batch > 1 ? s.from.digitStride : 0});
    if (blocks && !s.from.field) s.gather = blocks->gather(c, copied, s.from.digits, s.lines * s.K, s.from.rows, s.lines / s.from.rows * s.K, s.from.len, s.firstRow * blocks->len);
  }
  const Step evaluateRest = limbs ? prepareLimbRows(c, j, t, points, strands) : blocks ? blocks->evaluate(c, large, t, points, strands) : [] {};
  Fe root = rootOfUnity(1ul << 32);
  Strands own{{strands}, strands + runs * t, 1, across};
  if (across) own.runs = c.peers<const Fe>(strands + c.id * R * t), own.count = c.cards;

  const Step evaluate = [=, &c] {
    CUDA(cudaMemsetAsync(strands, 0, (runs + R) * t * sizeof(Fe), c.stream));
    farPowers<<<t, 256, 0, c.stream>>>(far, farLen, points);
    for (bool first = true; const Slab &s : slabs) {
      if (s.part && s.part->ready) continue;
      i64 count = s.from.rows, padded = s.lines / count * s.K;
      if (std::exchange(first, false)) nearPowers<<<dim3(4, t), 256, 0, c.stream>>>(near, nearLen, points);
      if (s.gather) s.gather();
      else if (!s.inPlace) copyDigits<<<dim3(padded / 1024, count), 256, 0, c.stream>>>(copied, padded, s.from);
      s.gemm->run(s.inPlace ? s.from.p : copied, near, sums, c.stream);
      joinLines<<<dim3(t, count), s.allLines() / count > 512 ? 256 : 32, 0, c.stream>>>(strands + s.firstRow * t, (int4 *)sums, s.from.digits, s.lines, far, farLen, s.K / SHORTEST);
    }
  };
  return [=, &c, evaluateAll = j["op"].text == "early" ? c.recorded(evaluate) : evaluate](Stream coins) {
    drawPoints<<<1, 128, 0, c.stream>>>(pos, points, t, coins, root, n, size);
    std::ranges::any_of(parts, [](auto &part) { return part.second->ready; }) ? evaluate() : evaluateAll();
    evaluateRest();
    for (auto [row, part] : parts)
      if (std::exchange(part->ready, false)) CUDA(cudaMemcpyAsync(strands + row * t, part->values, part->rows * t * sizeof(Fe), cudaMemcpyDefault, c.stream));
    if (across) c.barrier();
    if (R) joinStrands<<<R, 64, 0, c.stream>>>(own, tails, points, t, values);
    if (across) c.barrier();
  };
}
