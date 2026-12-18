// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions subsets, bitsum and ring (spec/MACHINE.md, sections 7 and 12): sums over random subsets, as products of bytes with 0/1 matrices.
#include "gemm.h"
#include "padding.h"
#include "sum.cuh"
#ifdef CHAIN
#include "chain/units.h"
#endif

namespace {

// Entries j to j + 7 of row k as bytes, with zeros from n on.
__device__ u64 eightBits(const u32 *bits, i64 n, i64 k, i64 j) {
  u32 some = j < n ? bits[j / 32 * 128 + k] >> j % 32 & ((1u << min(n - j, (i64)8)) - 1) : 0;
  auto four = [&](int at) { return (u64)((some >> at & 15) * 0x204081 & 0x1010101); };
  return four(0) | four(4) << 32;
}

__global__ void bitsToBytes(i8 *out, const u32 *bits, i64 n, i64 padded) {
  i64 j = (blockIdx.x * 256ll + threadIdx.x) * 8, k = blockIdx.y;
  if (j < padded) *(u64 *)(out + k * padded + j) = eightBits(bits, n, k, j);
}

// A matrix of integers in base 256, with digits of any size. Its width is a multiple of 16.
template <class T> struct Digits {
  const T *p;
  i64 n;
  int count;
  i64 rows;
  int width = 128;
  i64 run = 1ll << 40, piece = run, inner = 1;  // Each run of rows, which lie "inner" apart, is laid out as a piece.

  HD u32 strips() const { return width < 128 ? 2 : ceilDiv(width, 64); }
};
__device__ i128 integer(i32 x) { return x; }
__device__ i128 integer(Fe x) { return toSigned(x); }

// Lays out both factors as bytes: out[(d width + k) padded + i] is signed byte d of entry (i, k), and left has the
// bits. A thread takes eight rows, in numbers of type U.
template <class U, class T> __global__ void transposeDigits(i8 *left, const u32 *bits, i8 *out, Digits<T> in, i64 padded, int digits) {
  u32 strips = in.strips();
  i64 i = blockIdx.x / strips * 32ll + threadIdx.x % 4 * 8, k = blockIdx.x % strips * 64 + threadIdx.x / 4;
  if (k < 128 && left) *(u64 *)(left + k * padded + i) = eightBits(bits, in.rows, k, i);
  if (k >= in.width) return;
  const i64 row = i / in.piece * in.run + i % in.piece;
  const T *from = in.p + in.count * in.n + in.width * ((i / in.piece / in.inner * in.run + i % in.piece) * in.inner + i / in.piece % in.inner) + k;
  int some = min(min(in.rows - row, in.run - i % in.piece), (i64)8);
  U x[8] = {};
#pragma unroll 1
  for (int d = in.count; d--;) {
    T digit[8] = {};
    from -= in.n;
#pragma unroll
    for (int r = 0; r < 8; r++)
      if (r < some) digit[r] = from[r * in.width * in.inner];
#pragma unroll
    for (int r = 0; r < 8; r++) x[r] = x[r] * 256 + integer(digit[r]);
  }
#pragma unroll
  for (int r = 0; r < 8; r++) x[r] += ~(U)0 / 255 * 128;
#pragma unroll
  for (int d = 0; d < sizeof(U); d++) {
    if (d == digits) break;
    u64 word = 0;
#pragma unroll
    for (int r = 0; r < 8; r++) word |= (u64)(u8)(x[r] >> 8 * d) << 8 * r;
    *(u64 *)(out + (in.width * d + k) * padded + i) = word ^ 0x8080808080808080;
  }
}

// A block of 128 x 8 threads adds up one row of the product, and multiplies it by "right" if there is one.
__global__ void __launch_bounds__(1024) addPieces(Fe *out, const i32 *sums, int pieces, int digits, int width, const u32 *right) {
  __shared__ Fe parts[8][128], row[128];
  u32 k = threadIdx.x, part = threadIdx.y;
  Fe result{};
  for (int first = 0; first < width; first += 128) {
    Fe total{};
    for (int d = digits; first + k < width && d--;) {
      i64 sum = 0;
#pragma unroll 4
      for (int p = part; p < pieces; p += 8) sum += sums[((p * 128 + blockIdx.x) * digits + d) * width + first + k];
      total = mulAdd(total, Fe{256}, fromSigned(sum));
    }
    parts[part][k] = total;
    __syncthreads();
    for (int i = 1; i < 8 && !part; i++) row[k] = total += parts[i][k];
    __syncthreads();
    if (!right) result = total;
    for (int j = 0; j < min(128, width - first) && right && !part; j++)
      if (right[(first + j) / 32 * 128 + k] >> j % 32 & 1) result += row[j];
  }
  if (!part) tasks::scatter(out + 128 * blockIdx.x + k, result);  // Several lines may add at once (fuse.cu).
}

// out += bits x in (x right). The rows are cut into pieces so that every multiprocessor has one.
template <class T> Step addRows(Card &c, Fe *out, const u32 *bits, Digits<T> in, int digits, const u32 *right = nullptr) {
  i64 columns = in.width * digits, pieces = std::min(ceilDiv(in.rows, 1024), 128 * 128 / columns);
  i64 piece = roundUp(ceilDiv(in.rows, pieces), 128), padded = pieces * piece;
  REQUIRE(digits < 16 && piece <= 1 << 24);
  i8 *left = c.scratch<i8>(128 * padded), *bytes = c.scratch<i8>(columns * padded);
  i32 *sums = c.scratch<i32>(pieces * 128 * columns);
  const Gemm *product = Gemm::prepare(c, {128, columns, piece, padded, padded, pieces, piece, piece});
  auto transpose = digits <= 4 ? transposeDigits<u32, T> : digits <= 8 ? transposeDigits<u64, T> : transposeDigits<u128, T>;
  return [=, &c, workspace = product->ownWorkspace(c)] {
    transpose<<<padded / 32 * in.strips(), 256, 0, c.stream>>>(left, bits, bytes, in, padded, digits);
    product->run(left, bytes, sums, c.stream, workspace);
    addPieces<<<128, dim3(128, 8), 0, c.stream>>>(out, sums, pieces, digits, in.width, right);
  };
}

#ifdef CHAIN
// Takes the columns of some runs of so many.
__global__ void pickColumns(u32 *out, const u32 *bits, const u32 *runs, u32 size, u32 n) {
  u32 word = 0;
  for (u32 i = 32 * blockIdx.x; i < min(n, 32 * blockIdx.x + 32); i++) {
    const u32 j = runs[i / size] * size + i % size;
    word |= (bits[j / 32 * 128 + threadIdx.x] >> j % 32 & 1) << i % 32;
  }
  out[128 * blockIdx.x + threadIdx.x] = word;
}

#endif
// out[k padded + j] is coefficient k of polynomial j, which has so many bytes.
__global__ void layPolynomials(i8 *out, const u8 *in, int bytes, i64 n, i64 padded) {
  const i64 j = blockIdx.x * 256ll + threadIdx.x, k = blockIdx.y;
  if (j < padded) out[k * padded + j] = j < n && k < 8 * bytes ? in[j * bytes + k / 8] >> k % 8 & 1 : 0;
}

// A block takes two digits of one run. It adds up equal powers, and multiplies by the run's polynomial.
__global__ void __launch_bounds__(864) timesRuns(unsigned long long *totals, const i32 *sums, int digits, const u8 *b3) {
  constexpr int EDGE = 40;  // of zeros
  __shared__ unsigned long long second[376 + 2 * EDGE];
  const int m = threadIdx.x, k = m % 384, digit = 2 * blockIdx.y + m / 384, first = m / 32 * 32;
  if (m < 376 + 2 * EDGE) second[m] = 0;
  __syncthreads();
  i64 sum = 0;
  if (m < 768 && digit < digits) {
    sums += (256ll * blockIdx.x * digits + digit) * 128 + k;
#pragma unroll 16
    for (int i = max(0, k - 127); i <= min(k, 247); i++) sum += sums[i * (128 * digits - 1)];
    atomicAdd(second + EDGE + k, sum * (1 + m / 384 * 255));
  }
  __syncthreads();
  sum = 0;
  for (int byte = max(0, first - 375) / 8; byte <= min(first + 31, 487) / 8; byte++)
    for (u32 bits = b3[61 * blockIdx.x + byte]; bits; bits &= bits - 1) sum += second[EDGE + m - 8 * byte - __ffs(bits) + 1];
  atomicAdd(totals + 864 * blockIdx.y + m, sum);
}

__global__ void addDigits(Fe *out, const i64 *totals, int pairs) {
  Fe total{};
  while (pairs--) total = mulAdd(total, Fe{65536}, fromSigned(totals[864 * pairs + threadIdx.x]));
  tasks::scatter(out + threadIdx.x, total);
}

Step ringOfRows(Card &c, const Json &j, Digits<i32> in, int digits) {
  in.run = j["run"].num(), in.piece = roundUp(in.run, 32), in.inner = j["inner"].num(1);
  const i64 runs = ceilDiv(in.rows, in.run), lots = ceilDiv(runs, 64), lot = ceilDiv(runs, lots), padded = lots * lot * in.piece;
  REQUIRE(digits < 16 && in.run <= 1 << 16 && in.rows <= 1 << 30);
  i8 *left = c.scratch<i8>(256 * in.piece), *bytes = c.scratch<i8>(128 * digits * padded);
  i32 *sums = c.scratch<i32>(lot * 256 * 128 * digits);
  const int pairs = ceilDiv(digits, 2);
  i64 *totals = c.scratch<i64>(864 * pairs);
  const Gemm *product = Gemm::prepare(c, {256, 128 * digits, in.piece, in.piece, padded, lot, 0, in.piece});
  auto transpose = digits <= 4 ? transposeDigits<u32, i32> : digits <= 8 ? transposeDigits<u64, i32> : transposeDigits<u128, i32>;
  return [=, &c, workspace = product->ownWorkspace(c), out = c.at<Fe>(j["out"]), b2 = c.at<u8>(j["b2"]), b3 = c.at<u8>(j["b3"])] {
    CUDA(cudaMemsetAsync(totals, 0, 864 * pairs * sizeof(i64), c.stream));
    layPolynomials<<<dim3(ceilDiv(in.piece, 256), 256), 256, 0, c.stream>>>(left, b2, 31, in.run, in.piece);
    transpose<<<padded / 32 * in.strips(), 256, 0, c.stream>>>(nullptr, nullptr, bytes, in, padded, digits);
    for (i64 first = 0; first < runs; first += lot) {
      product->run(left, bytes + first * in.piece, sums, c.stream, workspace);
      timesRuns<<<dim3(std::min(lot, runs - first), pairs), 864, 0, c.stream>>>((unsigned long long *)totals, sums, digits, b3 + 61 * first);
    }
    addDigits<<<1, 864, 0, c.stream>>>(out, totals, pairs);
  };
}

}  // namespace

INSTRUCTION(bitsum) {
  i64 rows = j["rows"].num();
  if (!rows) return {};
  const Buffer &in = c.buffer(j["in"]);
  auto from = [&](auto source, int digits) { return addRows(c, c.at<Fe>(j["out"]), c.at<u32>(j["bits"]), source, digits); };
  if (in.kind == Buffer::Int) return from(Digits<i8>{c.at<i8>(j["in"]), in.n, in.digits, rows}, in.digits);
  return from(Digits<Fe>{c.at<Fe>(j["in"]), 0, 1, rows}, 12);
}

static Step sumRows(Card &c, const Json &j, bool ring, i64 rows, const u32 *left) {
  i64 len = j["len"].num(), padded = roundUp(len, 16);
  if (!rows || !len) return {};
  REQUIRE(len <= 1 << 24);
  View in = c.view(j["in"]);
  i64 n = in.b->n;
  int digits = in.b->digits;
  Fe *out = c.at<Fe>(j["out"]);
  const u32 *bits = c.at<u32>(j[ring ? "b1" : "bits"]);
  // Short rows are added up first. Long ones are first brought down to 128 sums each.
  if (len % 16 == 0 && len <= 512 && !ring) return addRows(c, out, left, Digits<i8>{(i8 *)in.p, n, digits, rows, (int)len}, digits, bits);

  // Rows that don't start on multiples of 16 are copied first.
  bool aligned = (len | in.o | in.c | (digits > 1 ? n : 0)) % 16 == 0;
  i8 *source = (i8 *)in.p, *x = aligned ? source : c.scratch<i8>(digits * rows * padded);
  i8 *right = c.scratch<i8>(128 * padded);
  i32 *sums = c.scratch<i32>(digits * rows * 128);
  const Gemm *product = Gemm::prepare(c, {rows, 128, padded, padded, padded, digits, aligned && digits > 1 ? n : rows * padded});
  const Digits<i32> first{sums, rows * 128, digits, rows};
  const int more = digits + ceilDiv(ceilLog2(len), 8);
  Step finish = ring ? ringOfRows(c, j, first, more) : addRows(c, out, left, first, more);
  Windows windows = nonzeroWindows(c, *in.b);  // A frame's zeros needn't be written if they meet zeros.
  std::erase_if(windows, [&](auto window) { return !aligned || in.o || in.c || len % window.second; });
  readsOnly(c, *in.b, windows);
  return [=, &c, workspace = product->ownWorkspace(c)] {
    for (int d = 0; d < digits && !aligned; d++)
      CUDA(cudaMemcpy2DAsync(x + d * rows * padded, padded, source + d * n, len, len, rows, cudaMemcpyDeviceToDevice, c.stream));
    if (ring) layPolynomials<<<dim3(ceilDiv(padded, 256), 128), 256, 0, c.stream>>>(right, (const u8 *)bits, 16, len, padded);
    else bitsToBytes<<<dim3(ceilDiv(padded, 2048), 128), 256, 0, c.stream>>>(right, bits, len, padded);
    for (auto [own, room] : windows) CUDA(cudaMemset2DAsync(right + own, room, 0, room - own, 128 * len / room, c.stream));
    product->run(x, right, sums, c.stream, workspace);
    finish();
  };
}

#ifdef CHAIN
static Step sumLiveRows(Card &c, const Json &j) {
  const i64 rows = j["rows"].num(), len = j["len"].num(), first = j["in"]["o"].num();
  const u32 *left = c.at<u32>(j["left"]);
  const Units *units = c.buffer(j["in"]).units.get();
  REQUIRE(units->size % len == 0 && first % units->size == 0 && rows * len % units->size == 0);
  std::vector<u32> live;
  for (i64 run = 0; run < rows * len / units->size; run++)
    if (units->isLive(first / units->size + run)) live.push_back(run);
  if (live.empty()) return {};
  const i64 size = units->size / len, n = size * live.size();
  u32 *picked = c.scratch<u32>(roundUp(n, 32) * 4);
  Step pick = [=, &c, runs = c.constant(live)] { pickColumns<<<ceilDiv(n, 32), 128, 0, c.stream>>>(picked, left, runs, size, n); };
  return sequence({pick, sumRows(c, j, false, n, picked)});
}

#endif
INSTRUCTION(subsets) {
#ifdef CHAIN
  if (c.buffer(j["in"]).units) return sumLiveRows(c, j);
#endif
  return sumRows(c, j, false, j["rows"].num(), c.at<u32>(j["left"]));
}
INSTRUCTION(ring) { return sumRows(c, j, true, j["rows"].num(), nullptr); }
