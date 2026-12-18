// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// gram (spec/MACHINE.md, section 7): a table's subset sums and row values, in one pass.
//
// Both are counts of common bits: of a row with a subset, or with one binary digit of a claim's weights. So they are
// one product of 0/1 matrices. A block takes 128 rows, numbered through all chunks, against a set of 128 columns.
// Set 0 is psi, and the claims follow. The blocks for a run of places start together.
#include "bits.cuh"
#include "padding.h"

namespace {

using bits::ByPlace, bits::ByStep;
using Total = unsigned long long;

constexpr int THREADS = 128, DEPTH = 16;
extern __shared__ __align__(128) u32 shared[];
constexpr int ALONE = 114 << 10;     // leaves no room for a second block, and so half of the registers to the main track
constexpr int MOST_ADDED = 1 << 19;  // rows of L that go through totals

struct Claim {
  const Fe *wa, *wl;
  Fe *z;
};

struct Job {
  const u32 *planes, *psi;
  const uint4 *mix;  // With a period, psi repeats, and these bytes pick a run's counts for 160 sums a row (spec/MACHINE.md, section 12).
  int period;
  const Claim *claims;
  u32 *columns;
  int sets, A, R;
  i64 stride, rows, allRows;  // J2 R; the rows that are worked; J1 J2 R
  Distinct chunks;
  int runs, length;  // a block takes one run of a

  // Blocks add up their counts here: 128 a row for L (with several runs), four limbs a row for z.
  u32 *subsetTotals;
  Total *limbs;

  i8 *L;
  int digits;
  i64 digitStride;

  HD u32 *column(i64 set, int k, int a) const { return columns + 128 * ((set - !psi) * roundUp(A, DEPTH) + a - a % DEPTH) + k * DEPTH + a % DEPTH; }
  HD const u32 *word(u32 row, i64 a) const {
    if (chunks.items) row = chunks[row / R] * R + row % R;
    return planes + (row / (u32)stride * A + a) * stride + row % (u32)stride;
  }
  HD i64 workedRow(u32 row) const { return chunks.items ? chunks.rank(row / R) * R + row % R : row; }
  HD bool addsSubsets() const { return runs > 1 || chunks.items; }
};

// A thread lays out one a's 128 columns of one set: psi's, or the binary digits of wa[a] wl[lane].
__global__ void __launch_bounds__(THREADS) makeColumns(Job job) {
  i64 a = blockIdx.x * THREADS + threadIdx.x, set = blockIdx.y + !job.psi;
  if (a >= (set || !job.period ? job.A : min(job.A, job.period))) return;
  alignas(16) u32 x[128];
  if (set == 0) {
#pragma unroll
    for (int i = 0; i < 32; i++) ((uint4 *)x)[i] = ((const uint4 *)job.psi)[32 * a + i];
  } else {
    Claim claim = job.claims[set - 1];
    Fe wa = claim.wa[a];
#pragma unroll
    for (int lane = 0; lane < 32; lane++) {
      Fe w = wa * claim.wl[lane];
      x[lane] = w.lo, x[32 + lane] = w.lo >> 32, x[64 + lane] = w.hi, x[96 + lane] = w.hi >> 32;
    }
#pragma unroll
    for (int i = 0; i < 5 * 64; i++) {  // transposes each 32 words
      u32 s = 1 << i / 64, k = i % 64 / s * 2 * s + i % s, low = ~0u / ((1u << s) + 1), u = x[k], v = x[k + s];
      x[k] = u ^ ((u ^ v << s) & ~low), x[k + s] = v ^ ((v ^ u >> s) & low);
    }
  }
  u32 *out = job.column(set, 0, a);
#pragma unroll
  for (int k = 0; k < 128; k++) out[k * DEPTH] = x[k];
}

// L[i] to L[i + 3]. The signed digits of a count n are the bytes of (n + BIAS) ^ BIAS.
__device__ __forceinline__ void writeDigits(const Job &job, i64 i, uint4 n) {
  constexpr u32 BIAS = 0x80808080;
  i8 *out = job.L + i;
#pragma unroll 1
  for (int d = 0, pick = 0x40; d < job.digits; d++, pick += 0x11, out += job.digitStride) {
    u32 low = __byte_perm(n.x + BIAS, n.y + BIAS, pick), high = __byte_perm(n.z + BIAS, n.w + BIAS, pick);
    u32 word = d < 4 ? __byte_perm(low, high, 0x5410) ^ BIAS : 0;
    if ((size_t)out % 4) memcpy(out, &word, 4);
    else __stcs((u32 *)out, word);
  }
}

constexpr int LINE = 132, SHARED = 128 * LINE * sizeof(u32);  // a row's counts, padded, take the stages' place

// A function of its own.
__device__ __noinline__ void productToShared(ByPlace<128, u64, 32> left, ByStep right, int places) {
  bits::multiply<2, 2, DEPTH, 4>(left, right, places, cute::make_coord_iterator(places / DEPTH), shared, [](int, int) { return true; }, [](int m, int n, uint2 two) { (uint2 &)shared[m * LINE + n] = two; });
}

__global__ void __launch_bounds__(THREADS, 2) countTiles(Job job) {
  const int first = blockIdx.x / job.sets * 128, set = blockIdx.x % job.sets + !job.psi, a = blockIdx.y * job.length, places = min(job.length, job.A - a);
  int rows = min(job.rows - first, (i64)128), own = threadIdx.x % 32 * 4, warp = threadIdx.x / 32;
  int whole = places / DEPTH * DEPTH;
  // A thread always fetches the same four rows, so with a pointer for each thread the rows may belong to several j1.
  ByPlace<128, u64, 32> left{job.word(first + own, a) - own, job.stride, whole ? rows : 0};
  const int back = set || !job.period ? 0 : a / job.period * job.period;
  productToShared(left, {job.column(set, 0, a - back)}, max(whole, DEPTH));
  __syncthreads();
  for (int rest = a + whole, m = threadIdx.x; rest < a + places && m < rows; rest++) {  // what doesn't fill a step
    const u32 word = *job.word(first + m, rest), *column = job.column(set, 0, rest - back);
    for (int k = 0; k < 128; k++) shared[m * LINE + k] += __popc(word & __ldg(column + k * DEPTH));
  }
  __syncthreads();

  if (set > 0) {
    for (int limb = 0; limb < 4 && threadIdx.x < rows; limb++) {
      Total sum = 0;
#pragma unroll
      for (int k = 0; k < 32; k++) sum += (Total)shared[threadIdx.x * LINE + 32 * limb + k] << k;
      atomicAdd(job.limbs + (4 * (set - 1) + limb) * job.rows + first + threadIdx.x, sum);
    }
  } else if (job.period) {  // Counts are under 2^16, as psi has a 0 in each row. Totals lie by pair of sums, then by row.
    const uint4 *mix = job.mix + a / job.period * 80, *counts = (const uint4 *)(shared + threadIdx.x * LINE);
    Total *out = (Total *)job.subsetTotals + first + threadIdx.x;
#pragma unroll 2
    for (int g = 0; g < 16 && threadIdx.x < rows; g++) {
      const uint4 x = counts[2 * g], y = counts[2 * g + 1];
      const u32 p = x.x | x.y << 16, q = x.z | x.w << 16, r = y.x | y.y << 16, s = y.z | y.w << 16;
#pragma unroll
      for (int i = 5 * g; i < 5 * g + 5; i++) {
        const uint4 m = __ldg(mix + i);
        const u32 u = __dp2a_hi(s, m.y, __dp2a_lo(r, m.y, __dp2a_hi(q, m.x, __dp2a_lo(p, m.x, 0u))));
        const u32 v = __dp2a_hi(s, m.w, __dp2a_lo(r, m.w, __dp2a_hi(q, m.z, __dp2a_lo(p, m.z, 0u))));
        atomicAdd(out + i * job.rows, (Total)v << 32 | u);
      }
    }
  } else if (!job.addsSubsets()) {
    for (int m = warp; m < rows; m += THREADS / 32) writeDigits(job, 128ll * (first + m) + own, (uint4 &)shared[m * LINE + own]);
  } else {
    for (int i = 2 * threadIdx.x; i < 128 * rows; i += 2 * THREADS)
      atomicAdd((Total *)(job.subsetTotals + 128 * first + i), (Total &)shared[i / 128 * LINE + i % 128]);
  }
}

__global__ void finishTotals(Job job, int claimCount) {
  i64 start = blockIdx.x * blockDim.x + threadIdx.x, step = gridDim.x * blockDim.x, n = job.rows, all = job.allRows;
  const u32 pitch = roundUp(job.R, 16), fours = all / job.R * pitch / 4;
  for (i64 i = start; job.period && i < 80ll * fours; i += step) {
    const u32 chunk = i % fours * 4 / pitch, row = i % fours * 4 % pitch, pair = i / fours;
    uint4 x{}, y{};
    if (row < job.R) {
      const uint4 *two = (const uint4 *)(job.subsetTotals + 2 * (pair * n + job.workedRow(chunk * job.R + row)));
      x = two[0], y = two[1];
    }
    const i64 at = (chunk * 160ll + 2 * pair) * pitch + row;
    writeDigits(job, at, {x.x, x.z, y.x, y.z}), writeDigits(job, at + pitch, {x.y, x.w, y.y, y.w});
  }
  for (i64 i = start; job.psi && !job.period && job.addsSubsets() && i < 32 * all; i += step)
    writeDigits(job, 4 * i, ((uint4 *)job.subsetTotals)[32 * job.workedRow(i / 32) + i % 32]);
  for (i64 i = start; i < claimCount * all; i += step) {
    const Total *limb = job.limbs + i / all * 4 * n + job.workedRow(i % all);
    u128 low = limb[0] + ((u128)limb[n] << 32), high = limb[2 * n] + ((u128)limb[3 * n] << 32) + (low >> 64);
    job.claims[i / all].z[i % all] = reduceShort(high << 64 | (u64)low, high >> 64);
  }
}

}  // namespace

INSTRUCTION(gram) {
  i64 J1 = j["J1"].num(), A = j["A"].num(), J2 = j["J2"].num(), R = j["R"].num(), allRows = J1 * J2 * R;
  const Buffer &table = c.buffer(j["planes"]);
  const Sources sources = sourcesOf(c, allRows > MOST_ADDED ? 0 : J2 > 1 ? J1 * A * J2 : J1, {&table});
  const Distinct distinct(c, sources);
  const i64 chunks = distinct.among(J1 * J2), rows = chunks * R;
  const bool withPsi = j.has("psi");
  const Buffer L = withPsi ? c.buffer(j["L"]) : Buffer{Buffer::Int};
  REQUIRE((size_t)c.at<u32>(j["planes"]) % 16 == 0 && L.kind == Buffer::Int && !j.has("G"));
  REQUIRE(rows > 0 && allRows < 1 << 30 && A > 0 && A <= 1 << 25 && J1 * A * J2 < 1 << 27);  // so that counts fit in 32 bits
  CUDA(cudaFuncSetAttribute(countTiles, cudaFuncAttributeMaxDynamicSharedMemorySize, ALONE));
  std::vector<Claim> claims;
  for (const Json &claim : j["claims"]) claims.push_back({c.at<Fe>(claim["wa"]), c.at<Fe>(claim["wl"]), c.at<Fe>(claim["z"])});
  int count = claims.size(), sets = withPsi + count;
  if (!sets) return {};
  i64 blocks = ceilDiv(rows, 128) * sets;

  // A block's end is priced as 150 places, and runs have a greatest length. They should
  // also fill whole waves. There is only one if L's totals would pass 256 MB.
  auto time = [&](int length) { return ceilDiv(ceilDiv(A, length) * blocks, 2 * c.sms) * (length + 150); };
  const int period = j["period"].num();  // A run divides it.
  REQUIRE(!period || (period <= 2048 && 2048 % period == 0 && period % DEPTH == 0 && R % 4 == 0 && A < 1 << 22));
  int longest = period ? period : 4096, length = std::min(128, longest);
  for (int other = length; other <= longest; other += period ? other : DEPTH)
    if (time(other) < time(length)) length = other;
  if (withPsi && !period && rows > MOST_ADDED) length = A;
  int runs = ceilDiv(A, length);

  size_t limbs = 4 * count * rows, totals = limbs + (period ? 80 * rows : withPsi && (runs > 1 || sources.size()) ? 64 * rows : 0);
  Total *memory = c.scratch<Total>(totals);
  Job job{.planes = c.at<u32>(j["planes"]), .mix = period ? c.at<uint4>(j["mix"]) : nullptr, .period = period, .claims = count ? c.constant(claims) : nullptr,
          .columns = c.scratch<u32>(128 * roundUp(A, DEPTH) * sets), .sets = sets, .A = (int)A, .R = (int)R, .stride = J2 * R,
          .rows = rows, .allRows = allRows, .chunks = distinct, .runs = runs, .length = length,
          .subsetTotals = (u32 *)(memory + limbs), .limbs = memory, .digits = L.digits, .digitStride = L.n};
  if (withPsi) job.psi = c.at<u32>(j["psi"]), job.L = c.at<i8>(j["L"]);
  const int sharedBytes = c.track == 1 && withPsi && (period || L.n < 256 * allRows) ? ALONE : SHARED;  // Reads that share their L have no rounds beside them.
  return [=, &c] {
    CUDA(cudaMemsetAsync(memory, 0, totals * sizeof(Total), c.stream));
    makeColumns<<<dim3(ceilDiv(A, THREADS), sets), THREADS, 0, c.stream>>>(job);
    countTiles<<<dim3(blocks, runs), THREADS, sharedBytes, c.stream>>>(job);
    finishTotals<<<8 * c.sms, 256, 0, c.stream>>>(job, count);
  };
}
