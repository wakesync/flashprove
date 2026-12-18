// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Folds of bfloat16 numbers as limbs: digitfold and limbsums (spec/MACHINE.md, section 14).
#include "limbs.cuh"

#include "sum.cuh"

namespace {

i64 present(const View &x, i64 n) { return std::min<i64>(n, x.b->bytes / 2 - x.o); }

// ---- The rows' sums under the digits of their weights

struct Digits {
  static constexpr int LOW = 40;  // An unusual number is added in two words.
  const u16 *x;
  const Fe *a;
  u32 rows, len, height;  // a block takes so many rows
  bool limbs;             // whether they stay apart
  Window *window;
  i8 *table;  // on (row / 4, digit, row % 4)
  i64 *bins;  // on (limb and word, or last the window; digit; column % 4; column / 4)

  HD i64 binCount() const { return (2 * LIMBS + 1) * 16 * roundUp(len, 4); }
  __device__ i64 &bin(int k, int digit, u32 column) const { return bins[((k * 16 + digit) * 4 + column % 4) * ceilDiv(len, 4) + column / 4]; }

  __device__ __forceinline__ void addOne(u32 row, u32 column) const {
    const Limb limb(x[(i64)row * len + column]);
#pragma unroll 1
    for (int d = 0; d < 16; d++) {
      const i64 digit = table[row / 4 * 64 + 4 * d + row % 4];
      addTo(bin(2 * limb.number, d, column), digit * i64(limb.value & (1ll << LOW) - 1));
      addTo(bin(2 * limb.number + 1, d, column), digit * i64(limb.value >> LOW));
    }
  }

  __device__ i128 sum(int limb, int digit, u32 column) const {
    const int above = limb - window->shift / 64;
    const i128 usual = bin(2 * LIMBS, digit, column) * (i128)window->unit().lo;
    i128 total = bin(2 * limb, digit, column) + bin(2 * limb + 1, digit, column) * (i128(1) << LOW);
    if (above == 0) total += limbs || limb == LIMBS - 1 ? usual : (u64)usual;
    if (above == 1 && !limbs) total += usual >> 64;
    return total;
  }
};

__global__ void startDigits(const Digits job, i64 zeros, i64 sampled) {
  if (!blockIdx.x) return void(*job.window = Window::of(job.x, sampled, 4, job.limbs));
  const u32 first = (blockIdx.x - 1) * 256 + threadIdx.x, step = (gridDim.x - 1) * 256;
  for (i64 i = first; i < zeros / 2; i += step) ((uint4 *)job.bins)[i] = {};
  for (u32 row = first; row < roundUp(job.rows, 8); row += step) {
    const u128 digits = signedDigits(row < job.rows ? job.a[row] : Fe{});
#pragma unroll
    for (int d = 0; d < 16; d++) job.table[row / 4 * 64 + 4 * d + row % 4] = digits >> 8 * d;
  }
}

__global__ void addDigitsSingly(const Digits job) {
  if (const i64 i = blockIdx.x * 256ll + threadIdx.x; i / job.len < job.rows) job.addOne(i / job.len, i % job.len);
}

// The sums of an integer's two halves are good for 256 rows.
__global__ void __launch_bounds__(64, 4) addDigits(const Digits job, const Alive eights, const Alive segments) {
  __shared__ uint4 tables[256];
  auto eight = [&](u32 i) { return 8 * eights[min(blockIdx.x * 32 + i, eights.size - 1)]; };
  const u32 column = eight(threadIdx.x / 2) + threadIdx.x % 2 * 4, first = segments[blockIdx.y] * job.height, rows = min(job.height, job.rows - first);
  const u16 *x = job.x + (i64)first * job.len + eight(threadIdx.x / 32 * 16 + threadIdx.x % 16);
  const bool spare = blockIdx.x * 32 + threadIdx.x / 2 >= eights.size;
  const Window window = *job.window;
#pragma unroll
  for (int k = 0; k < 4; k++) tables[64 * k + threadIdx.x] = ((const uint4 *)job.table)[first + min(64 * k + threadIdx.x, rows - 1 | 7)];
  __syncthreads();
  i32 lows[4][16] = {}, highs[4][16] = {};
  goDown<2>(rows, [&](u32 row) { return x + min(row, rows - 1) * job.len; }, [&](u32 row, u32 (&words)[16]) {
    u32 found = window.sift(words);
#pragma unroll
    for (int r = 0; r < 8; r += 2) {
      uint4 table[4];
#pragma unroll
      for (int i = 0; i < 4; i++) table[i] = tables[row + r / 4 * 4 + i];
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const u32 one = window.integer(words[2 * r + k / 2], k), two = window.integer(words[2 * r + 2 + k / 2], k);
        const u32 low = __byte_perm(one, two, 0x5410), high = __byte_perm(one, two, 0x7632), *digits = (const u32 *)table;
#pragma unroll
        for (int d = 0; d < 16; d++) {
          if (r % 4) asm("dp2a.hi.u32.s32 %0, %2, %4, %0; dp2a.hi.s32.s32 %1, %3, %4, %1;" : "+r"(lows[k][d]), "+r"(highs[k][d]) : "r"(low), "r"(high), "r"(digits[d]));
          else asm("dp2a.lo.u32.s32 %0, %2, %4, %0; dp2a.lo.s32.s32 %1, %3, %4, %1;" : "+r"(lows[k][d]), "+r"(highs[k][d]) : "r"(low), "r"(high), "r"(digits[d]));
        }
      }
    }
    for (; found && !spare; found &= found - 1)
      if (const u32 i = Window::firstOf(found); row + i / 4 < rows) job.addOne(first + row + i / 4, column + i % 4);
  });
  if (spare) return;
  i64 *bins = &job.bin(2 * LIMBS, 0, column);
#pragma unroll
  for (u32 i = 0; i < 64; i++) addTo(bins[job.len / 4 * i], lows[i % 4][i / 4] + highs[i % 4][i / 4] * 0x10000ll);
}

using Coefficients = i64[64][3];

// A block takes 512 columns of one limb and digit, and a warp one digit of b.
__global__ void __launch_bounds__(512) weighColumns(const Digits job, const Fe *b, Fe *out, Coefficients *coefs) {
  __shared__ i128 sums[512];
  __shared__ i8 digits[16][512];
  const u32 column = blockIdx.x * 512 + threadIdx.x, limb = blockIdx.y / 16, digit = blockIdx.y % 16, warp = threadIdx.x / 32;
  const i128 sum = sums[threadIdx.x] = column < job.len ? job.sum(limb, digit, column) : 0;
  if (out && column < job.len) out[(i64)blockIdx.y * job.len + column] = fromSigned(sum);
  if (!__syncthreads_or(sum || limb - job.window->shift / 64 <= !job.limbs)) return;  // only unusual numbers reach other limbs
  const u128 own = signedDigits(b[min(column, job.len - 1)]);
#pragma unroll
  for (int e = 0; e < 16; e++) digits[e][threadIdx.x] = own >> 8 * e;
  __syncthreads();
  i128 total = 0;
  for (u32 i = threadIdx.x % 32; i < 512; i += 32) total += sums[i] * digits[warp][i];
  for (int mask = 16; mask; mask /= 2) total += wide(shuffleXor(narrow(total), mask));
  if (i64 *to = (*coefs)[8 * limb + digit + warp]; threadIdx.x % 32 == 0) addTo(to[0], u32(total)), addTo(to[1], u32(total >> 32)), addTo(to[2], total >> 64);
}

__global__ void addCoefficients(Fe *out, const Coefficients *coefs, bool carry) {
  __shared__ i128 totals[64];
  const i64 *own = (*coefs)[threadIdx.x];
  totals[threadIdx.x] = own[0] + own[1] * (i128(1) << 32) + own[2] * (i128(1) << 64);
  __syncthreads();
  i128 total = 0;
  for (u32 i = carry ? 0 : threadIdx.x; i <= threadIdx.x; i++) total = totals[i] + (total >> 8);
  tasks::scatter(out + threadIdx.x, fromSigned(carry && threadIdx.x < 63 ? total & 255 : total));
}

__global__ void joinDigits(const Digits job, Fe *out) {
  const u32 column = blockIdx.x * 256 + threadIdx.x;
  if (column >= job.len) return;
  Fe total{};
  for (int d = 16; d--;) total = times256(total) + fromSigned(job.sum(blockIdx.y, d, column));
  out[blockIdx.y * job.len + column] = total;
}

// For few rows a thread takes a column.
__global__ void addFewRows(const u16 *x, const Fe *w, Fe *out, u32 len, const Alive rows, const Alive eights) {
  const u32 column = blockIdx.x * 32 + threadIdx.x;
  if (column >= len) return;
  Fe totals[LIMBS] = {};
#pragma unroll 4
  for (u32 i = 0, n = rows.size * eights.has(column / 8); i < n; i++) {
    const u32 row = rows[i];
    const Limb limb(x[(i64)row * len + column]);
    const Fe term = w[row] * fromSigned(limb.value);
#pragma unroll
    for (int l = 0; l < LIMBS; l++) totals[l] += l == limb.number ? term : Fe{};
  }
#pragma unroll
  for (int l = 0; l < LIMBS; l++) out[(i64)l * len + column] = totals[l];
}

// Zeroed coefficients follow the bins.
std::pair<Digits, Step> prepareDigits(Card &c, const Json &j, const Fe *a, bool limbs) {
  const View x = c.view(j["in"]);
  const i64 rows = j["rows"].num(), len = j["len"].num(), height = std::clamp<i64>(std::bit_floor<u64>(rows * ceilDiv(len, 256) / (4 * c.sms)), 32, 256);
  REQUIRE(x.b->bf16.is && rows < 1 << 23 && len < 1 << 23);
  Digits job{(const u16 *)x.p, a, u32(rows), u32(len), u32(height), limbs, c.scratch<Window>(1), c.scratch<i8>(16 * roundUp(rows, 8)), nullptr};
  const i64 zeros = job.binCount() + sizeof(Coefficients) / 8;
  const bool aligned = (x.o | x.c | len) % 8 == 0;
  job.bins = c.scratch<i64>(zeros);
  Windows read;
  const Alive columns(c, x, len, 8, &read), segments(c, x, rows * len, height * len, &read);
  if (aligned) readsOnly(c, *x.b, read);
  else REQUIRE(present(x, rows * len) == rows * len);
  return {job, [=, &c] {
    startDigits<<<4 * c.sms, 256, 0, c.stream>>>(job, zeros, present(x, rows * len));
    if (!aligned) addDigitsSingly<<<ceilDiv(rows * len, 256), 256, 0, c.stream>>>(job);
    else if (columns.size && segments.size) addDigits<<<dim3(ceilDiv(columns.size, 32), segments.size), 64, 0, c.stream>>>(job, columns, segments);
  }};
}

// ---- Each row's sum

struct Along {
  const u16 *x;
  const Fe *w;
  Fe *out;
  u32 rows, len;
  Window *window;
  int4 *table;  // on (column / 64, column % 8, column / 8 % 8)

  __device__ Fe one(u32 row, u32 column) const {
    const Limb limb(x[(i64)row * len + column]);
    return w[limb.number * len + column] * fromSigned(limb.value);
  }
};

__global__ void addAlongSingly(const Along job) {
  Fe total{};
  for (u32 column = threadIdx.x; column < job.len; column += 32) total += job.one(blockIdx.x, column);
  job.out[blockIdx.x] = warpSum(total);
}

__global__ void weighEach(const Along job) {
  if (const u32 row = blockIdx.x * blockDim.x + threadIdx.x; row < job.rows) job.out[row] = job.one(row, 0);
}

__global__ void startAlong(const Along job, i64 sampled) {
  const Window window = *job.window = Window::of(job.x, sampled, 3, true);
  for (u32 i = threadIdx.x; i < job.len; i += 256) job.table[i / 64 * 64 + i % 8 * 8 + i / 8 % 8] = signedWords(job.w[USUAL_LIMB * job.len + i] * window.unit());
}

// Eight threads share four rows.
__global__ void __launch_bounds__(128, 4) addAlong(const Along job, const Alive alive) {
  __shared__ u32 allRows[16][4];
  __shared__ Fe unusual[4][128];
  const Window window = *job.window;
  const u32 part = threadIdx.x % 8, *rows = allRows[threadIdx.x / 8];
  if (threadIdx.x < 64) allRows[threadIdx.x / 4][threadIdx.x % 4] = alive[min(blockIdx.x * 64 + threadIdx.x, alive.size - 1)];
  __syncthreads();
  const uint4 *x[4];
  uint4 next[4];
  SteppedSums sums[4];
#pragma unroll
  for (int r = 0; r < 4; r++) x[r] = (const uint4 *)(job.x + (i64)rows[r] * job.len) + part, next[r] = loadEightHalves(x[r]), unusual[r][threadIdx.x] = {};
#pragma unroll 1
  for (u32 column = 0; column < job.len; column += 64) {
    alignas(16) u32 words[16];
#pragma unroll
    for (int r = 0; r < 4; r++) ((uint4 *)words)[r] = std::exchange(next[r], loadEightHalves(x[r] + min(column + 64, job.len - 64) / 8));
    u32 found = window.sift(words);
#pragma unroll
    for (int k = 0; k < 8; k++) {
      const int4 weight = __ldg(job.table + column + part + 8 * k);
#pragma unroll
      for (int r = 0; r < 4; r++) sums[r].add(window.integer(words[4 * r + k / 2], k), weight);
    }
    for (u32 i; i = Window::firstOf(found), found; found &= found - 1) unusual[i / 8][threadIdx.x] += job.one(rows[i / 8], column + 8 * part + i % 8);
  }
#pragma unroll
  for (int k = 0; k < 4; k++) {
    trade(sums[0].word[k], sums[1].word[k], 1), trade(sums[2].word[k], sums[3].word[k], 1);
    trade(sums[0].word[k] += sums[1].word[k], sums[2].word[k] += sums[3].word[k], 2), sums[0].word[k] += sums[2].word[k];
  }
  __syncwarp();
  Fe total = sums[0].value();
  for (int i = 0; i < 4; i++) total += unusual[part % 4][threadIdx.x ^ i];
  job.out[rows[part % 4]] = total + shuffleXor(total, 4);
}

__global__ void spreadLimbs(u16 *out, const u16 *in, i64 n, i64 quarter) {
  const i64 i = blockIdx.x * 256ll + threadIdx.x;
  if (i >= n) return;
  const int limb = Limb(in[i]).number;
  out[limb * quarter + i] = in[i] - (limb << 13);
}

}  // namespace

INSTRUCTION(digitfold) {
  const auto [job, add] = prepareDigits(c, j, c.at<Fe>(j["a"]), j.has("sums"));
  return [job = job, add = add, &c, b = c.at<Fe>(j["b"]), out = c.at<Fe>(j["out"]), sums = job.limbs ? c.at<Fe>(j["sums"]) : nullptr] {
    Coefficients *coefs = (Coefficients *)(job.bins + job.binCount());
    add();
    weighColumns<<<dim3(ceilDiv(job.len, 512), 16 * LIMBS), 512, 0, c.stream>>>(job, b, sums, coefs);
    addCoefficients<<<1, 64, 0, c.stream>>>(out, coefs, !job.limbs);
  };
}

INSTRUCTION(limbsums) {
  Fe *out = c.at<Fe>(j["out"]);
  const View x = c.view(j["in"]);
  const i64 rows = j["rows"].num(), len = j["len"].num();
  REQUIRE(x.b->bf16.is);
  if (Windows read; j["down"].flag() && rows <= 256) {
    const Alive eights(c, x, len, 8, &read), some(c, x, rows * len, len, &read);
    readsOnly(c, *x.b, read);
    return [=, &c, w = c.at<Fe>(j["w"])] { addFewRows<<<ceilDiv(len, 32), 32, 0, c.stream>>>((const u16 *)x.p, w, out, len, some, eights); };
  }
  if (j["down"].flag()) {
    const auto [job, add] = prepareDigits(c, j, c.at<Fe>(j["w"]), true);
    return [job = job, add = add, out, &c] { add(), joinDigits<<<dim3(ceilDiv(job.len, 256), LIMBS), 256, 0, c.stream>>>(job, out); };
  }
  const Along job{(const u16 *)x.p, c.at<Fe>(j["w"]), out, u32(rows), u32(len), c.scratch<Window>(1), c.scratch<int4>(len)};
  if (len == 1 && present(x, rows) == rows) return [=, &c] { weighEach<<<ceilDiv(rows, 256), 256, 0, c.stream>>>(job); };
  return [=, &c, alive = Alive(c, x, rows * len, len)] {
    if (alive.size < rows) CUDA(cudaMemsetAsync(out, 0, rows * sizeof(Fe), c.stream));
    if (len > 1024 || len % 64 || (x.o | x.c) % 8) {
      if (alive.size) addAlongSingly<<<alive[alive.size - 1] + 1, 32, 0, c.stream>>>(job);
      return;
    }
    startAlong<<<1, 256, 0, c.stream>>>(job, present(x, rows * len));
    if (alive.size) addAlong<<<ceilDiv(alive.size, 64), 128, 0, c.stream>>>(job, alive);
  };
}

void dealLimbs(u16 *out, const u16 *in, i64 n, i64 quarter, cudaStream_t stream) { spreadLimbs<<<ceilDiv(n, 256), 256, 0, stream>>>(out, in, n, quarter); }
