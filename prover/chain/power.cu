// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "power" (spec/LONG.md, section 1).
// Where bases are few, each has a table of its powers for every byte of an exponent.
// THIRD_PARTY.md lists its sums of even and odd words for sppark, and the offset of its digits for the TFHE library.
#include <set>

#include "g127.h"
#include "../functions/transpose.cuh"
#include "units.h"

namespace {

constexpr int THREADS = 1024, SHARED_BYTES = 224 << 10;

// Index number x is factor x / outputs of output x mod outputs.
struct Job {
  Bin *out;
  const Bin *bases, *tables;
  Numbers exponents;
  u32 outputs, factors;
  int bytes, shared;  // of an exponent; the tables' entries, if they fit into shared memory
  Path toOut, toBase, toTable, toExponent;
  Paths paths;
};

// Entry (base, byte, v) is that base to the power v x 256^byte.
__global__ void tableKernel(Bin *tables, const Bin *bases, Paths paths, Path toBase, int bytes) {
  Bin x = power(bases[paths.follow(toBase, blockIdx.x)], threadIdx.x);
  for (int b = 0; b < bytes; b++, x = power(x, 256)) tables[(blockIdx.x * bytes + b) * 256 + threadIdx.x] = x;
}

__device__ __forceinline__ u128 exponent(const Numbers &in, i64 i) {
  if (!in.digits) return wide(((const Fe *)in.p)[i]);
  u64 half[2] = {};
#pragma unroll
  for (int d = 0; d < 15; d++) half[d / 8] |= u64(d < in.digits ? __ldg((const u8 *)in.p + d * in.n + i) : 0) << d % 8 * 8;
  const u128 signs = ~(u128)0 / 255 * 128;
  return (wide({half[0], half[1]}) ^ signs) - signs;
}

template <bool SHARED> __global__ void __launch_bounds__(THREADS) powerKernel(const Job job) {
  extern __shared__ Bin copied[];
  for (int i = threadIdx.x; i < job.shared; i += blockDim.x) copied[i] = job.tables[i];
  __syncthreads();
  for (u32 output = blockIdx.x * blockDim.x + threadIdx.x; output < job.outputs; output += gridDim.x * blockDim.x) {
    Bin product{1};
    for (u32 factor = 0, index = output; factor < job.factors; factor++, index += job.outputs) {
      u128 e = exponent(job.exponents, job.paths.follow(job.toExponent, index));
      if (SHARED || job.tables) {
        const Bin *table = (SHARED ? copied : job.tables) + (u32)job.paths.follow(job.toTable, index);
#pragma unroll
        for (int b = 0; b < 16; b++)
          if (b < job.bytes) product = mulLoose(product, table[256 * b + u8(e >> 8 * b)]);
      } else {
        Bin square = job.bases[job.paths.follow(job.toBase, index)];
        for (int b = 0; b < 8 * job.bytes; b++, e >>= 1, square = mulLoose(square, square)) product = mulLoose(product, e & 1 ? square : Bin{1});
      }
    }
    job.out[job.paths.follow(job.toOut, output)] = tighten(product);
  }
}

// ---- With the bases' logarithms, an output is one power of T. Ten bits of the exponent take one look-up.

constexpr int WINDOW = 10, WINDOWS = 13, MOST_BASES = 8, LOG_THREADS = 512;

struct PowersOfT {
  Bin *table;

  PowersOfT() {
    std::vector<Bin> all(WINDOWS << WINDOW, Bin{1});
    Bin x{2};
    for (size_t i = 0; i < all.size(); i++) {
      if (i % (1 << WINDOW)) all[i] = all[i - 1] * x;
      if (i % (1 << WINDOW) == (1 << WINDOW) - 1) x = all[i] * x;
    }
    CUDA(cudaMalloc(&table, all.size() * sizeof(Bin)));
    CUDA(cudaMemcpy(table, all.data(), all.size() * sizeof(Bin), cudaMemcpyHostToDevice));
  }
};

struct LogJob {
  Bin *out;
  const u8 *digits;
  const Fe *logs;
  const Bin *table;
  i64 n, steps[MOST_BASES];  // between digits, and from the first factor's exponent to each
  int entries[MOST_BASES], factors, bytes;
  u32 fours;
  Path toOut, toExponent;
  Paths paths;
};

// A sum of products modulo 2^127 - 1, under 2^128. There 2^128 is 2.
__device__ __forceinline__ u128 moduloOrder(const Acc &sum) {
  auto fold = [](u128 x) { return x % SIZE_OF_G + (x >> 127); };
  const u128 more = wide({(sum.odd[1] >> 32) + 2 * sum.carry[3], sum.carry[1] + ((u64)sum.carry[2] << 32)}) + (((u128)sum.odd[2] + sum.carry[0]) << 32);
  const u128 upper = fold(fold(wide({sum.even[2], sum.even[3]})) + more);
  const u128 lower = fold(fold(wide({sum.even[0], sum.even[1]})) + fold(2 * upper));
  return fold(lower + fold((u128)sum.odd[1] << 96)) + ((u128)sum.odd[0] << 32);
}

// A thread takes four outputs, whose exponents lie side by side. Adding 128 to each digit makes it a plain byte.

__device__ __forceinline__ u32 unseen(u32 x) {
  asm("" : "+r"(x));
  return x;
}

__global__ void __launch_bounds__(LOG_THREADS) powerByLogs(const LogJob job) {
  extern __shared__ Bin copied[];
  __shared__ Fe logs[MOST_BASES], taken;
  for (int i = threadIdx.x; i < WINDOWS << WINDOW; i += blockDim.x) copied[i] = job.table[i];
  if (threadIdx.x < job.factors) {
    const Fe *halves = job.logs + 2 * job.entries[threadIdx.x];
    logs[threadIdx.x] = narrow(wide(halves[0]) + ((u128)halves[1].lo << 64));
  }
  __syncthreads();
  if (threadIdx.x == 0) {
    Acc sum;
    for (int k = 0; k < job.factors; k++) sum.add(logs[k], narrow((~(u128)0 / 255 * 128) >> (128 - 8 * job.bytes)));
    taken = narrow(2 * (SIZE_OF_G - 1) - moduloOrder(sum));
  }
  __syncthreads();
  for (u32 four = blockIdx.x * blockDim.x + threadIdx.x; four < job.fours; four += gridDim.x * blockDim.x) {
    const u8 *first = job.digits + job.paths.follow(job.toExponent, four);
    Acc sums[4];
#pragma unroll
    for (Acc &sum : sums) sum.even[0] = taken.lo, sum.even[1] = taken.hi;
#pragma unroll 1
    for (int k = 0; k < job.factors; k++) {
      u32 x[4][4];
#pragma unroll
      for (int d = 0; d < 16; d++) x[d / 4][d % 4] = unseen(d < job.bytes ? __ldcs((const u32 *)(first + job.steps[k] + d * job.n)) : 0x80808080) ^ 0x80808080;
#pragma unroll
      for (int w = 0; w < 4; w++) turnBytes(x[w]);
#pragma unroll
      for (int i = 0; i < 4; i++) sums[i].add(logs[k], {x[0][i] | (u64)x[1][i] << 32, x[2][i] | (u64)x[3][i] << 32});
    }
    Bin *out = job.out + job.paths.follow(job.toOut, four);
#pragma unroll
    for (int i = 0; i < 4; i++) {
      const u128 e = moduloOrder(sums[i]);
      auto look = [&](int w) { return copied[(w << WINDOW) + (u32(e >> WINDOW * w) & (1 << WINDOW) - 1)]; };
      Bin a = look(0), b = look(1);
#pragma unroll
      for (int w = 2; w + 1 < WINDOWS; w += 2) a = mulLoose(a, look(w)), b = mulLoose(b, look(w + 1));
      const Bin product = mulLoose(a, look(WINDOWS - 1)) * b;
      __stcs((ulonglong2 *)out + i, ulonglong2{product.lo, product.hi});
    }
  }
}

Step prepareByLogs(Card &c, const Fe *logs, Dims dims, View out, const View &base, View in) {
  if (in.b->kind != Buffer::Int || in.b->bf16 || base.l) return {};
  LogJob job{(Bin *)out.p, (const u8 *)in.p, logs, c.state<PowersOfT>().table, in.b->n, {0}, {int(base.o + base.c * c.id)}, 1, in.b->digits};
  int fast = -1;
  i64 places = in.b->n | (i64)in.p | in.ls;
  for (int d = 0; d < dims.size(); d++) {
    if (out.stride(d) == 1 && in.stride(d) == 1 && !listHas(out, d) && !listHas(in, d)) fast = d;
    else places |= in.stride(d);
    if (has(out, d) && base.stride(d)) return {};
    if (has(out, d)) continue;
    if (job.factors * dims[d] > MOST_BASES || listHas(in, d)) return {};
    for (int i = job.factors; i < job.factors * dims[d]; i++)
      job.steps[i] = job.steps[i - job.factors] + in.stride(d), job.entries[i] = job.entries[i - job.factors] + base.stride(d);
    job.factors *= std::exchange(dims[d], 1);
  }
  if (fast < 0 || (places | dims[fast]) % 4) return {};
  dims[fast] /= 4, out.s[fast] = in.s[fast] = 4;
  const Walk walk{dims, memoryOrder(dims, out)};
  job.fours = volume(dims), job.toOut = job.paths.add(walk, out), job.toExponent = job.paths.add(walk, in);
  constexpr int BYTES = sizeof(Bin) * WINDOWS << WINDOW;
  CUDA(cudaFuncSetAttribute(powerByLogs, cudaFuncAttributeMaxDynamicSharedMemorySize, BYTES));
  return [=, &c] { powerByLogs<<<std::min<i64>(c.sms, ceilDiv(job.fours, LOG_THREADS)), LOG_THREADS, BYTES, c.stream>>>(job); };
}

// For a view that may name an entry twice. One thread does it all.
__global__ void collectKernel(Bin *out, Paths paths, Path toOut, const Bin *in, u32 n) {
  for (u32 i = 0; i < n; i++) out[paths.follow(toOut, i)] = Bin{1};
  for (u32 i = 0; i < n; i++) out[paths.follow(toOut, i)] *= in[i];
}

// The dims that a view has, in the order of its memory.
Walk walkThrough(const Dims &dims, const View &v) {
  Walk walk{dims, memoryOrder(dims, v)};
  std::erase_if(walk.order, [&](int d) { return !has(v, d); });
  return walk;
}

// The view that takes steps of one size on this walk.
View counting(const Walk &walk, i64 step) {
  Dims strides(walk.dims.size());
  for (int d : walk.order) strides[d] = step, step *= walk.dims[d];
  return listView(nullptr, strides);
}

bool mayRepeat(const Walk &walk, const View &v) {
  i64 span = 0;
  for (int d : walk.order) {
    if (listHas(v, d) || std::abs(v.stride(d)) <= span) return true;
    span += std::abs(v.stride(d)) * (walk.dims[d] - 1);
  }
  return false;
}

}  // namespace

static Step preparePower(Card &c, const Json &j, Dims dims, View out, View base, View in) {
  if (!volume(dims)) return {};
  simplify(dims, {&out, &base, &in});
  if (j.has("logs") && !mayRepeat(walkThrough(dims, out), out))
    if (Step step = prepareByLogs(c, c.at<Fe>(j["logs"]), dims, out, base, in)) return step;
  const i64 outputs = extent(dims, out), bases = extent(dims, base);
  Job job{(Bin *)out.p, (const Bin *)base.p, nullptr, Numbers::of(in), u32(outputs), u32(volume(dims) / outputs)};
  job.bytes = job.exponents.digits ? job.exponents.digits : 16;
  const Walk all{dims, memoryOrder(dims, out)}, ofOut = walkThrough(dims, out), ofBase = walkThrough(dims, base);

  Step before, after;
  if (i64 entries = bases * job.bytes * 256; volume(dims) >= 256 * bases && entries <= 1 << 24) {
    Paths paths;
    Path toBase = paths.add(ofBase, base);
    Bin *tables = c.scratch<Bin>(entries);
    before = [=, &c] { tableKernel<<<bases, 256, 0, c.stream>>>(tables, job.bases, paths, toBase, job.bytes); };
    job.tables = tables, job.toTable = job.paths.add(all, counting(ofBase, job.bytes * 256));
    if (entries * sizeof(Bin) <= SHARED_BYTES && outputs >= THREADS * c.sms) job.shared = entries;
  } else {
    job.toBase = job.paths.add(all, base);
  }
  if (mayRepeat(ofOut, out)) {
    Paths paths;
    Path toOut = paths.add(ofOut, out);
    job.out = c.scratch<Bin>(outputs);
    after = [=, &c] { collectKernel<<<1, 1, 0, c.stream>>>((Bin *)out.p, paths, toOut, job.out, job.outputs); };
  }
  job.toOut = job.paths.add(all, after ? counting(ofOut, 1) : out), job.toExponent = job.paths.add(all, in);

  CUDA(cudaFuncSetAttribute(powerKernel<true>, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED_BYTES));
  Step launch = [=, &c] {
    if (job.shared) powerKernel<true><<<c.sms, THREADS, job.shared * sizeof(Bin), c.stream>>>(job);
    else powerKernel<false><<<ceilDiv(outputs, 128), 128, 0, c.stream>>>(job);
  };
  return sequence({before, launch, after});
}

INSTRUCTION(power) {
  Dims dims = j["dims"].nums();
  const View out = c.view(j["out"]), base = c.view(j["base"]), in = c.view(j["in"]);
  if (!hasUnits(out) && !hasUnits(in)) return preparePower(c, j, dims, out, base, in);
  const Picks picks(c, dims, {out, base, in});
  REQUIRE(std::ssize(std::set(picks.at[0].begin(), picks.at[0].end())) + hasUnits(out) * picks.count() >= picks.count());
  std::vector<u32> some[2];
  for (u32 i : picks.liveIn(0)) some[picks.isDead(2, i)].push_back(i);
  std::vector<Step> steps;
  for (int dead = 0; dead < 2; dead++)
    for (const auto &piece : picks.pieces(some[dead])) {
      const std::vector<View> views = picks.on(c, piece);
      dims = picks.dims, dims.push_back(piece.size());
      const Fe one{1};
      if (!dead) steps.push_back(preparePower(c, j, dims, views[0], views[1], views[2]));
      for (size_t d = 0; dead && d < dims.size(); d++) dims[d] = has(views[0], d) ? dims[d] : 1;
      if (dead) steps.push_back(prepareCopy(c, dims, fieldView((Fe *)views[0].p, views[0].s), fieldView(c.constant(&one, 1), {})));
    }
  return sequence(steps);
}
