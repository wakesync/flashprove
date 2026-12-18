// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// From bits to numbers and back: values, formula, lanefolds and binary (MACHINE.md section 7).
#include <utility>

#include "forms.h"
#include "padding.h"
#include "views.h"

namespace {

constexpr int BLOCK = 256;

// A form is a constant plus a few *addends*: binary numbers in which every bit is 0, a plane or a plane's complement.
// Distinct powers of two as coefficients need just one. A thread adds them for 32 lanes at once, one word a bit.
struct alignas(16) AddendDigit {
  struct {
    i16 plane = -1, flip = 0;  // planes count among the used ones
  } bits[8];
};

struct ValuesJob {
  u8 *out;
  const u32 *planes, *used;
  const AddendDigit *addends;  // digit after digit
  i64 n, threads;
  u32 R, slots, width, digits, count, usedCount;
  Distinct runs;      // of 32 entries
  u32 constant[128];  // each bit in all lanes
};

template <int MaxDigits> __global__ void __launch_bounds__(BLOCK) valuesKernel(const ValuesJob job) {
  // The warp reads its threads' planes together, into shared memory.
  extern __shared__ int4 room[];
  const u32 x = blockIdx.x * blockDim.x + threadIdx.x, lane = threadIdx.x % 32, last = job.threads - 1;
  const u32 own = job.runs[min(x, last)], place = __shfl_sync(~0u, own, 0) / job.slots;
  const u32 offset = (own / job.slots - place) * job.R + own % job.slots * job.width;
  u32 *planes = (u32 *)room + (threadIdx.x - lane) * job.usedCount;
  for (u32 first = 0; first < job.usedCount; first += 32) {
    const u32 *from = job.planes + (i64)place * job.R + job.used[min(first + lane, job.usedCount - 1)];
    u32 words[32];
#pragma unroll
    for (int e = 0; e < 32; e++) words[e] = __ldg(from + __shfl_sync(~0u, offset, e));
    if (first + lane < job.usedCount) {
#pragma unroll
      for (int e = 0; e < 32; e++) planes[32 * (first + lane) + (e ^ lane)] = words[e];
    }
  }
  __syncwarp();
  if (x > last) return;
  u32 sum[8 * MaxDigits];
#pragma unroll
  for (int b = 0; b < 8 * MaxDigits; b++) sum[b] = job.constant[b];
#pragma unroll 1
  for (int k = 0; k < job.count; k++) {
    u32 carry = 0;
#pragma unroll
    for (int d = 0; d < MaxDigits; d++) {
      const AddendDigit digit = job.addends[k * MaxDigits + d];
#pragma unroll
      for (int b = 0; b < 8; b++) {
        u32 y = sum[8 * d + b], z = 0;
        if (int plane = digit.bits[b].plane; plane >= 0) z = planes[32 * plane + (lane ^ plane % 32)];
        z ^= digit.bits[b].flip;
        sum[8 * d + b] = y ^ z ^ carry;
        carry = (y & z) | (carry & (y | z));
      }
    }
  }
#pragma unroll
  for (int d = 0; d < MaxDigits; d++) {
    if (d >= job.digits) continue;
    u32 *digit = sum + 8 * d, lanes[8];
    digit[7] = ~digit[7];  // takes off the 128 that the constant added
    transposeBytes(digit);
#pragma unroll
    for (int q = 0; q < 8; q++) lanes[q] = bytesOf(digit + q % 2 * 4, q / 2);
    u8 *out = job.out + d * job.n + 32ll * own;
    if ((u64)out % 16 == 0) {
      ((uint4 *)out)[0] = {lanes[0], lanes[1], lanes[2], lanes[3]};
      ((uint4 *)out)[1] = {lanes[4], lanes[5], lanes[6], lanes[7]};
    } else {
#pragma unroll
      for (int l = 0; l < 32; l++) out[l] = lanes[l / 4] >> l % 4 * 8;
    }
  }
}

// Up to 32 of a form's planes, with its values on each five of them.
struct FormPart {
  u32 planes[32];
  u32 values[7][32];
};

struct LanesJob {
  Fe *out;
  const Fe *w;
  const u32 *planes;
  const FormPart *parts;
  u32 J1, A, J2, R, slots, width;
};

// Thread i of a warp gives plane i and gets lane i.
__device__ __forceinline__ u32 laneOf(u32 word) {
#pragma unroll
  for (int d = 16; d; d /= 2) {
    bool upper = threadIdx.x & d;
    u32 other = __shfl_xor_sync(~0u, word, d), kept = ~0u / ((1u << d) + 1) ^ -(u32)upper;
    other = __funnelshift_l(other, other, upper ? 32 - d : d);
    asm("lop3.b32 %0, %1, %0, %2, 0xca;" : "+r"(word) : "r"(kept), "r"(other));  // word where kept, else other
  }
  return word;
}

// The values of a form that would need many addends. A warp takes 32 entries in turn, and a thread one lane of each.
// The parts of the values' high words follow those of the low ones.
template <int Parts, int Words> __global__ void __launch_bounds__(BLOCK) listedValuesKernel(const ValuesJob job, const FormPart *parts) {
  const u32 lane = threadIdx.x % 32, first = blockIdx.x * BLOCK + threadIdx.x - lane;
  if (first >= job.threads) return;
  const u32 own = job.runs[min(first + lane, (u32)job.threads - 1)], place = __shfl_sync(~0u, own, 0) / job.slots;
  const u32 offset = (own / job.slots - place) * job.R + own % job.slots * job.width;
  const u32 *planes[Parts];
  u32 values[Words * Parts][7];
#pragma unroll
  for (int p = 0; p < Words * Parts; p++) {
    planes[p % Parts] = job.planes + (i64)place * job.R + parts[p % Parts].planes[lane];
#pragma unroll
    for (int f = 0; f < 7; f++) values[p][f] = parts[p].values[f][lane];
  }
#pragma unroll 1
  for (u32 e = 0; e < 32; e += 8) {
    u32 words[8][Parts];
#pragma unroll
    for (int k = 0; k < 8 * Parts; k++) words[k / Parts][k % Parts] = __ldg(planes[k % Parts] + __shfl_sync(~0u, offset, e + k / Parts));
#pragma unroll
    for (int i = 0; i < 8; i++) {
      u64 value = 0;
#pragma unroll
      for (int p = 0; p < Parts; p++) {
        const u32 bits = laneOf(words[i][p]);
#pragma unroll
        for (int k = 0; k < 7 * Words; k++) value += (u64)__shfl_sync(~0u, values[k / 7 * Parts + p][k % 7], bits >> 5 * (k % 7)) << 32 * (k / 7);
      }
      u8 *out = job.out + 32ll * __shfl_sync(~0u, own, e + i) + lane;
#pragma unroll
      for (int d = 0; d < 4 * Words; d++)
        if (d < job.digits && first + e + i < job.threads) out[d * job.n] = value >> 8 * d ^ 128;
    }
  }
}

Step listedValues(Card &c, const ValuesJob &job, const Json &coefs, const std::vector<u32> &used, u64 constant) {
  const int count = ceilDiv(used.size(), 32), words = ceilDiv(job.digits, 4);
  std::vector<FormPart> parts(2 * count);
  for (int p = 0; p < count; p++) {
    const int bits = std::min<int>(32, used.size() - 32 * p);
    for (int five = 0; five < 32; five++) {
      parts[p].planes[five] = used[32 * p + std::min(five, bits - 1)];
      for (int f = 0; f < 7; f++) {
        u64 value = p || f ? 0 : constant;
        for (int b = 5 * f; b < std::min(5 * f + 5, bits); b++) value += (u64)toSigned(coefs[used[32 * p + b]].fe()) * (five >> b % 5 & 1);
        parts[p].values[f][five] = value, parts[count + p].values[f][five] = value >> 32;
      }
    }
  }
  static constexpr void (*kernels[2][3])(ValuesJob, const FormPart *) = {
      {listedValuesKernel<1, 1>, listedValuesKernel<2, 1>, listedValuesKernel<3, 1>},
      {listedValuesKernel<1, 2>, listedValuesKernel<2, 2>, listedValuesKernel<3, 2>}};
  return [job, kernel = kernels[words - 1][count - 1], listed = c.constant(parts), &c] {
    kernel<<<ceilDiv(job.threads, BLOCK), BLOCK, 0, c.stream>>>(job, listed);
  };
}

// A warp takes one a. Weights meet the values in limbs of 22 bits, so that nothing carries.
template <int Fives> __global__ void __launch_bounds__(BLOCK) laneFoldsKernel(const LanesJob job) {
  constexpr int PARTS = ceilDiv(Fives, 7), LIMBS = 6;
  struct alignas(16) Term {
    i32 limbs[LIMBS];
    i64 offset;
  };
  extern __shared__ int4 room[];
  Term *terms = (Term *)room;
  const u32 count = job.J1 * job.J2 * job.slots, lane = threadIdx.x % 32, a = (blockIdx.x * BLOCK + threadIdx.x) / 32;
  for (u32 i = threadIdx.x; i < roundUp(count, 8); i += BLOCK) {  // Terms of weight 0 fill the last eight.
    u32 chunk = i % count / job.slots;
    terms[i].offset = ((i64)(chunk / job.J2) * job.A * job.J2 + chunk % job.J2) * job.R + i % job.slots * job.width;
    for (int k = 0; k < LIMBS; k++) terms[i].limbs[k] = i < count ? wide(job.w[i]) >> 22 * k & 0x3fffff : 0;
  }
  __syncthreads();
  const u32 *planes[PARTS];
  u32 values[Fives];
  i64 sums[LIMBS] = {};
#pragma unroll
  for (int f = 0; f < Fives; f++) {
    planes[f / 7] = job.planes + (i64)min(a, job.A - 1) * job.J2 * job.R + job.parts[f / 7].planes[lane];
    values[f] = job.parts[f / 7].values[f % 7][lane];
  }
  for (u32 first = 0; first < count; first += 8) {
    u32 words[8][PARTS];
#pragma unroll
    for (int k = 0; k < 8 * PARTS; k++) words[k / PARTS][k % PARTS] = planes[k % PARTS][terms[first + k / PARTS].offset];
#pragma unroll
    for (int i = 0; i < 8; i++) {
      u32 value = 0;
#pragma unroll
      for (int f = 0; f < Fives; f++) {
        if (f % 7 == 0) words[i][f / 7] = laneOf(words[i][f / 7]);
        value += __shfl_sync(~0u, values[f], words[i][f / 7] >> 5 * (f % 7));
      }
#pragma unroll
      for (int k = 0; k < LIMBS; k++) sums[k] += (i64)(i32)value * terms[first + i].limbs[k];
    }
  }
  Fe total{};
#pragma unroll
  for (int k = LIMBS; k--;) total = mulAdd(total, Fe{1 << 22}, fromSigned(sums[k]));
  if (a < job.A) job.out[32ll * a + lane] = total;
}

// Four folds of plain numbers in one read.
__global__ void __launch_bounds__(BLOCK) numberFoldsKernel(const LanesJob job) {
  extern __shared__ int4 room[];
  uint4 *weights = (uint4 *)room;
  const u32 count = job.J2 * job.slots, lane = threadIdx.x % 32, a = (blockIdx.x * BLOCK + threadIdx.x) / 32;
  for (u32 i = threadIdx.x; i < 4 * roundUp(count, 8); i += BLOCK) weights[i] = i / 4 < count ? ((const uint4 *)job.w)[i % 4 * count + i / 4] : uint4{};
  __syncthreads();
  const u32 *planes = job.planes + (i64)min(a, job.A - 1) * job.J2 * job.R + min(lane, job.width - 1);
  u64 sums[4][4] = {};
  Fe totals[4] = {};
  for (u32 first = 0; first < count; first += 8) {
    u32 words[8];
#pragma unroll
    for (int i = 0; i < 8; i++) words[i] = __ldcs(planes + min(first + i, count - 1) * job.width);
#pragma unroll
    for (int i = 0; i < 8; i++) {
      const u32 value = laneOf(lane < job.width ? words[i] : 0);
#pragma unroll
      for (int f = 0; f < 4; f++) {
        const uint4 w = weights[4 * (first + i) + f];
        sums[f][0] += (u64)value * w.x, sums[f][1] += (u64)value * w.y, sums[f][2] += (u64)value * w.z, sums[f][3] += (u64)value * w.w;
      }
    }
    if (first + 8 < count && (first + 8) << job.width) continue;  // until 32 bits of values could be full
#pragma unroll
    for (int f = 0; f < 4; f++) {
      totals[f] += mulAdd(reduceShort(wide({sums[f][1], sums[f][3]}), 0), Fe{1ull << 32}, reduceShort(wide({sums[f][0], sums[f][2]}), 0));
      sums[f][0] = sums[f][1] = sums[f][2] = sums[f][3] = 0;
    }
  }
#pragma unroll
  for (int f = 0; f < 4; f++)
    if (a < job.A) job.out[32ll * (f * job.A + a) + lane] = totals[f];
}

// Four or five forms of one table, in one read. The first four are runs of doubling coefficients, and share their weights in pairs.
// The last one's planes fill up their words: parts of two such runs, and then five others in the second word and ten in the fourth. Values under 2^25 meet limbs of 19 bits, so that doubles are exact.
constexpr int FORMS = 5, MOST_TERMS = 512, JOINED_WARPS = 12;
struct JoinedJob {
  struct {
    Fe *out;
    const Fe *w;
    u32 length, lower, upper, factors[2], constant, listed;  // The second run is the last form's.
  } forms[FORMS];
  const u32 *planes;  // for each lane, a byte for each word
  LanesJob last;
};

template <int N> __global__ void __launch_bounds__(32 * JOINED_WARPS, 1) joinedFoldsKernel(const __grid_constant__ JoinedJob all) {
  constexpr int LIMBS = 7, AHEAD = 4;
  struct alignas(16) Term {
    double limbs[LIMBS];
    i64 offset;
  };
  extern __shared__ int4 room[];
  auto terms = (Term(*)[MOST_TERMS])room;
  const LanesJob &job = all.last;
  const u32 count = job.J1 * job.J2 * job.slots, lane = threadIdx.x % 32;
  for (u32 at = threadIdx.x; at < (N + 1) / 2 * MOST_TERMS; at += blockDim.x) {
    const u32 i = at % MOST_TERMS, chunk = i % count / job.slots;
    terms[0][at].offset = ((i64)(chunk / job.J2) * job.A * job.J2 + chunk % job.J2) * job.R + i % count % job.slots * job.width;
    for (int k = 0; k < LIMBS; k++) terms[0][at].limbs[k] = i < count ? u32(wide(all.forms[at / MOST_TERMS * 2].w[i]) >> 19 * k) % (1 << 19) : 0;
  }
  __syncthreads();
  const u32 planes = all.planes[lane];
  u32 values[3];
#pragma unroll
  for (int f = 0; f < 3 && N == FORMS; f++) values[f] = job.parts->values[f][lane];
  const u32 halves = lane & 16 ? 0x3276 : 0x5410, bytes = lane & 8 ? 0x3715 : 0x6240;
  auto turned = [&](u32 word) {  // laneOf, with whole bytes first
    word = __byte_perm(word, __shfl_xor_sync(~0u, word, 16), halves);
    word = __byte_perm(word, __shfl_xor_sync(~0u, word, 8), bytes);
#pragma unroll
    for (int d = 4; d; d /= 2) {
      const u32 other = __shfl_xor_sync(~0u, word, d), kept = ~0u / ((1u << d) + 1) ^ -(u32)!!(lane & d);
      asm("lop3.b32 %0, %1, %0, %2, 0xca;" : "+r"(word) : "r"(kept), "r"(__funnelshift_l(other, other, lane & d ? 32 - d : d)));
    }
    return word;
  };
  for (u32 a = blockIdx.x * JOINED_WARPS + __shfl_sync(~0u, threadIdx.x / 32, 0); a < job.A; a += gridDim.x * JOINED_WARPS) {
    const u32 *first = job.planes + (i64)a * job.J2 * job.R;
    double sums[N][LIMBS] = {};
    for (u32 at = 0; at < count; at += AHEAD) {
      u32 words[AHEAD][FORMS - 1];
      asm volatile("prefetch.global.L2 [%0];" ::"l"(first + terms[0][min(at + 2 * AHEAD + lane / 8, count - 1)].offset + min(lane % 8 * 32, job.width - 1)));
#pragma unroll
      for (int i = 0; i < AHEAD; i++) {
        const u32 *entry = first + terms[0][at + i].offset;
#pragma unroll
        for (int f = 0; f + 1 < FORMS; f++) words[i][f] = entry[__byte_perm(planes, 0, 0x4440 + f)];
      }
#pragma unroll
      for (int i = 0; i < AHEAD; i++) {
        u32 last = all.forms[FORMS - 1].constant;
        Term term;
#pragma unroll
        for (int f = 0; f < N; f++) {
          const auto &form = all.forms[f];
          u32 value = last;
          if (f + 1 < FORMS) {
            const u32 bits = turned(words[i][f]);
            value = form.constant + (bits & form.lower) * form.factors[0];
            if (f < 3 && N == FORMS) last += (bits >> form.length & form.upper) * form.factors[1];
#pragma unroll
            for (int k = f / 2; N == FORMS && f % 2 && k <= f - f / 2; k += 1 + (f == 1)) last += __shfl_sync(~0u, values[k], bits >> (form.listed + 5 * (k / 2)));
          }
          if (f % 2 == 0) term = terms[f / 2][at + i];
#pragma unroll
          for (int k = 0; k < LIMBS; k++) sums[f][k] += (double)(i32)value * term.limbs[k];
        }
      }
    }
#pragma unroll
    for (int f = 0; f < N; f++) {
      Fe total{};
#pragma unroll
      for (int k = LIMBS; k--;) total = mulAdd(total, Fe{1 << 19}, fromSigned((i64)sums[f][k]));
      all.forms[f].out[32ll * a + lane] = total;
    }
  }
}

__global__ void binaryKernel(Fe *out, Numbers in, u32 n, u32 width, Fe offset) {
  u32 x = blockIdx.x * BLOCK + threadIdx.x, b = x % width;
  if (x >= n) return;
  Fe y = in[x / width] + offset;
  out[x] = Fe{(b < 64 ? y.lo : y.hi) >> b % 64 & (b < 128)};
}

// The job has its sizes and addresses, and j the form.
Step prepareValues(Card &c, ValuesJob job, const Json &j) {
  static const std::map<int, void (*)(ValuesJob)> kernels = {{1, valuesKernel<1>}, {2, valuesKernel<2>}, {3, valuesKernel<3>},
                                                             {4, valuesKernel<4>}, {6, valuesKernel<6>}, {16, valuesKernel<16>}};
  auto [digits, kernel] = *kernels.lower_bound(job.digits);

  // Signed digits are those of the value plus 0x80...80, each less 128.
  const u128 start = toSigned(j["c0"].fe()) + ~(u128)0 / 255 * 128;
  u128 constant = start;
  std::vector<AddendDigit> addends;
  std::vector<u32> used;
  u32 taken[128] = {};
  for (i16 plane = 0; plane < (i16)j["coefs"].size(); plane++) {
    // Write the coefficient with few terms of +-2^b, and use -x = (not x) - 1.
    u128 coef = toSigned(j["coefs"][plane].fe());
    if (coef) used.push_back(plane);
    for (int b = 0; b < 8 * (int)job.digits; b++, coef /= 2) {
      if (coef % 2 == 0) continue;
      bool negative = coef % 4 == 3;
      coef += negative, constant -= (u128)negative << b;
      job.count = std::max(job.count, taken[b] + 1);
      addends.resize(job.count * digits);
      addends[taken[b]++ * digits + b / 8].bits[b % 8] = {i16(used.size() - 1), (i16)-negative};
    }
  }
  if (job.count > 2 && job.digits <= 8 && used.size() <= 96) return listedValues(c, job, j["coefs"], used, start);
  for (int b = 0; b < 128; b++) job.constant[b] = -(u32)(constant >> b & 1);
  if (job.count) job.addends = c.constant(addends), job.used = c.constant(used), job.usedCount = used.size();
  REQUIRE(job.usedCount <= 384);
  const int block = job.usedCount <= 192 ? 64 : 32;
  return [=, kernel = kernel, &c] { kernel<<<ceilDiv(job.threads, block), block, 4 * block * job.usedCount, c.stream>>>(job); };
}

bool sameEntries(const View &a, const View &b) {
  if (a.o != b.o || a.c != b.c || a.s != b.s || a.ls != b.ls) return false;
  return a.l && b.l ? a.l->b == b.l->b && sameEntries(*a.l, *b.l) : a.l == b.l;
}

}  // namespace

std::optional<Pair> Pair::of(const Card &c, const View &u, const View &other) {
  if (!u.form || !other.form || Coded::of(c, u) || Coded::of(c, other) || u.o || u.c || !sameEntries(u, other)) return {};
  const Json &f = *u.form, &g = *other.form;
  const uint4 *table = c.at<uint4>(f["planes"]);
  std::vector<i64> own = f["coefs"].nums(), others = g["coefs"].nums();
  int width = f["width"].num(), start = std::ranges::find(own, 1) - own.begin(), fine = start - (std::ranges::find(others, 1) - others.begin());
  auto full = [&](const Json &j) { return j["width"].num() == width && j["R"].num() == j["slots"].num() * width; };
  if (table != c.at<uint4>(g["planes"]) || (u64)table % 16 || !full(f) || !full(g) || f["c0"].num()) return {};
  const bool cross = g["on"].num();
  const int extra = std::ranges::count_if(own, [](i64 coef) { return coef > 128; }), before = start + extra - FINE, unused = FINE - fine - extra;
  if (before < 0 || start + extra + 8 > width || extra > 2 || unused < 0 || (unused > 2 && !cross) || u.b->digits + other.b->digits > 4) return {};
  const u32 *gate = f.has("gate") ? c.at<u32>(f["gate"]) : nullptr;
  if (gate != (g.has("gate") ? c.at<u32>(g["gate"]) : nullptr) || (gate && (extra || f["on"].num() || f["from"].num() != start || g["from"].num() != start))) return {};
  if (cross) return own == others && !g["c0"].num() && (start | width) % 4 == 0 ? std::optional(Pair{table, before, 0, 0, width, 0, 0, u.b, (Fe *)u.p, gate, true}) : std::nullopt;
  for (int shift = 0, constant = g["c0"].num(); shift + extra <= SHIFT; shift++) {
    std::vector<i64> first(width), second(width);
    for (int i = 0; i < extra + 8; i++) first[start + i] = 1 << i, second[start + i] = 1 << (shift + i);
    for (int i = 0; i < fine; i++) second[start - fine + i] = 1 << i;
    if (first == own && second == others && constant >= -(1 << shift) && constant <= 0)
      return Pair{table, before, unused, extra, width, shift, constant, u.b, (Fe *)u.p, gate, false};
  }
  return {};
}

static __global__ void gateKernel(u32 *out, const ValuesJob job, const u32 *gate, u32 from, u32 off) {
  const i64 at = (i64)blockIdx.x * BLOCK + threadIdx.x, slot = at / job.width, plane = at % job.width, row = slot / job.slots * job.R + slot % job.slots * job.width + plane;
  if (slot < job.threads) out[row] = job.planes[row] & (plane < from ? ~0u : gate[slot] ^ off);
}

static Step valuesInto(Card &c, const Json &j, const Buffer &out, u8 *to) {
  ValuesJob job{to, c.at<u32>(j["planes"]), nullptr, nullptr, out.n, j["places"].num() * j["slots"].num()};
  job.R = j["R"].num(), job.slots = j["slots"].num(), job.width = j["width"].num(), job.digits = out.digits;
  REQUIRE(out.kind == Buffer::Int && out.digits <= 16 && j["coefs"].size() <= job.width);
  if (!job.threads) return {};
  if (j.has("gate")) {
    u32 *gated = c.scratch<u32>(j["places"].num() * job.R);
    Step first = [=, &c, gate = c.at<u32>(j["gate"]), from = j["from"].num(), off = j["on"].num() - 1] {
      gateKernel<<<ceilDiv(job.threads * job.width, BLOCK), BLOCK, 0, c.stream>>>(gated, job, gate, from, off);
    };
    job.planes = gated;
    return sequence({first, prepareValues(c, job, j)});
  }
  if (j.has("out") && out.n == 32 * job.threads && c.buffer(j["planes"]).n == j["places"].num() * job.R) {
    inheritRepeats(c, j["out"], j["planes"]);
    job.runs = {c, sourcesOf(c, job.threads, {&out}, {&c.buffer(j["planes"])})}, job.threads = job.runs.among(job.threads);
  }
  return prepareValues(c, job, j);
}

std::optional<Coded> Coded::of(const Card &c, const View &v) {
  if (!v.form || !v.form->has("steps")) return {};
  static const std::string_view parts[] = {"step", "factor", "product", "mark"};
  const Json &j = *v.form;
  Coded x{Part(std::ranges::find(parts, j["part"].text) - parts), c.at<i8>(j["codes"])};
  x.many = j["steps"].size() > 8, x.codes = &c.buffer(j["codes"]), x.room = (Fe *)(x.p + roundUp(x.codes->n, 256));
  for (int i = 0; i < (int)j["steps"].size(); i++) {
    const u64 step = j["steps"][i].num(), bytes[] = {step % 256, (step + 128) / 256, step / 256};
    for (int kind = 0; kind < 3; kind++) (i >= 8 ? x.further[kind][i / 8 - 1] : kind < 2 ? x.first[kind] : x.high) |= bytes[kind] << i % 8 * 8;
  }
  return x;
}

std::optional<Coded> Coded::of(const Card &c, const View &step, const View &factor) {
  const auto x = of(c, step), y = of(c, factor);
  return x && y && x->part == STEP && y->part == FACTOR && x->p == y->p && sameEntries(step, factor) ? x : std::nullopt;
}

// A thread takes four entries.
template <bool MANY> static __global__ void __launch_bounds__(BLOCK) decodeKernel(const Coded x, u32 *out, i64 quads, int digits) {
  const i64 quad = (i64)blockIdx.x * BLOCK + threadIdx.x;
  if (quad >= quads) return;
  const u32 *in = (const u32 *)x.p + quad / 8 * 16 + quad % 8, bytes = in[0], nibbles = in[8];
  u32 values[4];
#pragma unroll
  for (int i = 0; i < 4; i++) {
    const u32 step = x.part == x.FACTOR ? 1 : x.step<MANY>(nibbles, i), factor = x.part == x.STEP ? 1 : x.factor<MANY>(bytes, nibbles, i);
    values[i] = ((x.part == x.MARK ? x.mark<MANY>(nibbles, i) : step * factor) + 0x8080) ^ 0x8080;
  }
#pragma unroll
  for (int d = 0; d < 3; d++)
    if (d < digits) out[d * quads + quad] = bytesOf(values, d);
}

Step writeOut(Card &c, View &v) {
  if (v.b->kind == Buffer::Field || v.form->has("side")) {
    Step step = Offers<Step, View &>::first(c, v);
    return REQUIRE(step), v.form = nullptr, step;
  }
  u8 *room = c.scratch<u8>(v.b->n * v.b->digits);
  v.p = room + v.o + v.c * c.id;
  if (const auto x = Coded::of(c, v)) {
    REQUIRE(v.b->digits <= 3);
    v.form = nullptr;
    return [=, b = v.b, &c] { (x->many ? decodeKernel<true> : decodeKernel<false>)<<<ceilDiv(b->n / 4, BLOCK), BLOCK, 0, c.stream>>>(*x, (u32 *)room, b->n / 4, b->digits); };
  }
  return valuesInto(c, *std::exchange(v.form, nullptr), *v.b, room);
}

INSTRUCTION(values) { return valuesInto(c, j, c.buffer(j["out"]), c.at<u8>(j["out"])); }

struct FormulaJob {
  struct {
    u32 *digits;
    i64 count, stride;
  } in[4], out;
  i64 quads, forms, factors, shift;
};

// A thread takes four entries.
static __global__ void __launch_bounds__(BLOCK) formulaKernel(const FormulaJob job) {
  const i64 quad = (i64)blockIdx.x * BLOCK + threadIdx.x;
  if (quad >= job.quads) return;
  u64 total[4] = {1, 1, 1, 1};
#pragma unroll
  for (int f = 0; f < 4; f++) {
    if (f >= job.forms) continue;
    u64 x[4] = {};
    for (int d = job.in[f].count; d--;) {
      const u32 word = job.in[f].digits[d * job.in[f].stride + quad];
#pragma unroll
      for (int e = 0; e < 4; e++) x[e] = 256 * x[e] + i8(word >> 8 * e);
    }
#pragma unroll
    for (int e = 0; e < 4; e++) total[e] = f < job.factors ? total[e] * x[e] : total[e] + x[e];
  }
#pragma unroll
  for (int e = 0; e < 4; e++) total[e] = ((i64)total[e] >> job.shift) + 0x8080808080808080;
  for (int d = 0; d < job.out.count; d++) {
    u32 low[4];
#pragma unroll
    for (int e = 0; e < 4; e++) low[e] = total[e], total[e] >>= 8;
    job.out.digits[d * job.out.stride + quad] = bytesOf(low, 0) ^ 0x80808080;
  }
}

// The forms' values pass through scratch memory, some places at a time.
INSTRUCTION(formula) {
  const Buffer &out = c.buffer(j["out"]);
  const i64 places = j["places"].num(), R = j["R"].num(), slots = j["slots"].num(), most = std::min(places, (1 << 21) / slots + 1), room = 32 * slots * most;
  FormulaJob job{.forms = (i64)j["forms"].size(), .factors = j["factors"].num(), .shift = j["shift"].num()};
  REQUIRE(out.kind == Buffer::Int && out.digits <= 8 && out.n >= 32 * slots * places && job.forms <= 4);
  for (int f = 0; f < job.forms; f++) job.in[f] = {c.scratch<u32>(j["forms"][f]["digits"].num() * room / 4), j["forms"][f]["digits"].num(), room / 4};
  std::vector<Step> steps;
  for (i64 first = 0; first < places; first += most) {
    const i64 runs = slots * std::min(most, places - first);
    for (int f = 0; f < job.forms; f++) {
      ValuesJob values{(u8 *)job.in[f].digits, c.at<u32>(j["planes"]) + first * R, nullptr, nullptr, room, runs};
      values.R = R, values.slots = slots, values.width = j["width"].num(), values.digits = job.in[f].count;
      steps.push_back(prepareValues(c, values, j["forms"][f]));
    }
    job.out = {c.at<u32>(j["out"]) + 8 * slots * first, out.digits, out.n / 4}, job.quads = 8 * runs;
    steps.push_back([job, &c] { formulaKernel<<<ceilDiv(job.quads, BLOCK), BLOCK, 0, c.stream>>>(job); });
  }
  return [steps] {
    for (const Step &step : steps) step();
  };
}

static Step laneFolds(Card &c, const Json &j) {
  std::vector<FormPart> parts(3);
  int used = 0;
  std::fill_n(parts[0].values[0], 32, j["c0"].num());
  for (size_t plane = 0; plane < j["coefs"].size(); plane++) {
    const u32 coef = j["coefs"][plane].num(), bit = used % 32;
    if (!coef) continue;
    REQUIRE(used < 96);
    FormPart &part = parts[used++ / 32];
    std::fill(part.planes + bit, part.planes + 32, plane);
    for (int five = 0; five < 32; five++) part.values[bit / 5][five] += coef * (five >> bit % 5 & 1);
  }
  auto size = [&](const char *key) { return (u32)j[key].num(); };
  const LanesJob job{c.at<Fe>(j["out"]), c.at<Fe>(j["w"]), c.at<u32>(j["planes"]), c.constant(parts),
                     size("J1"), size("A"), size("J2"), size("R"), size("slots"), size("width")};
  const u32 count = job.J1 * job.J2 * job.slots;
  REQUIRE(count <= 1024);
  auto kernel = used <= 5 ? laneFoldsKernel<1> : used <= 32 ? laneFoldsKernel<7> : used <= 57 ? laneFoldsKernel<12> : laneFoldsKernel<21>;
  const int folds = j["folds"].num(1);
  bool plain = folds == 4 && job.J1 == 1 && job.width <= 29 && job.R == job.slots * job.width && !j["c0"].num() && used == job.width && count <= 512;
  for (int b = 0; b < used; b++) plain &= j["coefs"][b].num() == 1ll << b;
  if (plain) return [=, &c] { numberFoldsKernel<<<ceilDiv(32ll * job.A, BLOCK), BLOCK, 64 * roundUp(count, 8), c.stream>>>(job); };
  return [=, &c] {
    LanesJob one = job;
    for (int f = 0; f < folds; f++, one.out += 32ll * job.A, one.w += count) kernel<<<ceilDiv(32ll * job.A, BLOCK), BLOCK, 32 * roundUp(count, 8), c.stream>>>(one);
  };
}

// The loader puts neighbouring lines on one table under "before".
INSTRUCTION(lanefolds) {
  const Json &before = j["before"];
  const int n = before.size() + 1;
  bool fits = n == FORMS - 1 || n == FORMS;
  JoinedJob all{};
  FormPart listed{};
  std::vector<u32> planes(32);
  int filled[FORMS] = {};
  auto put = [&](int word, int plane) { planes[std::min(filled[word]++, 31)] |= plane << 8 * word; };
  for (int f = 0; f < n && fits; f++) {
    const Json &own = f + 1 < n ? before[f] : j;
    std::vector<i64> coefs = own["coefs"].nums();
    std::vector<std::pair<int, int>> runs{{0, 0}, {0, 0}};  // length and first plane
    i64 most = std::abs(own["c0"].num());
    for (size_t plane = 0; plane < coefs.size(); most += std::abs(coefs[plane++])) {
      if (plane && coefs[plane] && coefs[plane] == 2 * coefs[plane - 1]) runs.back().first++;
      else if (coefs[plane]) runs.push_back({1, plane});
    }
    std::ranges::sort(runs, std::greater{});
    auto &form = all.forms[f];
    form = {c.at<Fe>(own["out"]), c.at<Fe>(own["w"]), (u32)runs[0].first, (1u << runs[0].first) - 1, 0, {(u32)coefs[runs[0].second]}, (u32)own["c0"].num()};
    fits = most < 1 << 25 && coefs.size() <= 256 && (f % 2 == 0 || form.w == all.forms[f - 1].w) && (f + 1 == FORMS || !runs[1].first);
    auto run = [&](int word, int first, int length, bool own) {
      if (!own) all.forms[word].upper = (1u << length) - 1, all.forms[word].factors[1] = coefs[first];
      for (int i = first; i < first + length; i++) put(word, i), coefs[i] = 0;
    };
    if (f + 1 < FORMS) {
      run(f, runs[0].second, runs[0].first, true);
      continue;
    }
    const int some = std::min(runs[0].first, 32 - filled[0]), more = std::min(runs[0].first - some, 32 - filled[2]);
    run(0, runs[0].second, some, false), run(2, runs[0].second + some, more, false), run(1, runs[1].second, runs[1].first, false);
    int used = 0;
    for (int word : {1, 3}) all.forms[word].listed = filled[word];
    for (size_t plane = 0; plane < coefs.size(); plane++) {
      if (!coefs[plane]) continue;
      put(used < 5 ? 1 : 3, plane);
      for (int five = 0; five < 32 && used < 15; five++) listed.values[used / 5][five] += coefs[plane] * (five >> used % 5 & 1);
      used++;
    }
    fits &= used <= 15 && std::ranges::max(filled) <= 32;
  }
  auto size = [&](const char *key) { return (u32)j[key].num(); };
  constexpr int BYTES = 3 * 64 * MOST_TERMS;
  if (!fits || size("J1") * size("J2") * size("slots") > MOST_TERMS) {
    std::vector<Step> steps;
    for (const Json &own : before) steps.push_back(laneFolds(c, own));
    steps.push_back(laneFolds(c, j));
    return [=] {
      for (const Step &step : steps) step();
    };
  }
  all.planes = c.constant(planes);
  all.last = {nullptr, nullptr, c.at<u32>(j["planes"]), c.constant(std::vector{listed}), size("J1"), size("A"), size("J2"), size("R"), size("slots"), size("width")};
  const auto kernel = n == FORMS ? joinedFoldsKernel<FORMS> : joinedFoldsKernel<FORMS - 1>;
  CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, BYTES));
  return [=, &c] { kernel<<<std::min<int>(c.sms, ceilDiv(all.last.A, JOINED_WARPS)), 32 * JOINED_WARPS, BYTES, c.stream>>>(all); };
}

INSTRUCTION(binary) {
  Fe *out = c.at<Fe>(j["out"]), offset = j["offset"].fe();
  Numbers in = Numbers::of(c.view(j["in"]));
  i64 width = j["width"].num(), n = j["n"].num() * width;
  if (!n) return {};
  return [=, &c] { binaryKernel<<<ceilDiv(n, BLOCK), BLOCK, 0, c.stream>>>(out, in, n, width, offset); };
}
