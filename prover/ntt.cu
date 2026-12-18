// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Reed-Solomon encoding (spec/MACHINE.md, section 5): the transform of ntt.h in a few passes through the card's memory.
#include "ntt.h"

#include "commit.h"

using namespace ntt;

namespace {

// A pass transforms bits high - 1 down to low of the index. Its tiles take 2^columnBits neighbours at each value
// of those bits. The last pass has low = 0 and contiguous tiles.
struct Pass {
  int logN, high, low, columnBits;
  u32 above;  // what the block's first position has above the tiles' bits
  u32 runs;   // of 2^low positions, that are wanted of the block
  Fe wrap;    // the value of X^(2^logN) in this block, times 2^128
};

// Starts a copy to shared memory, or writes 0 there.
__device__ __forceinline__ void startCopy(Fe *to, const Fe *from, bool zero = false) {
  asm volatile("{.reg .pred p; setp.ne.u32 p, %2, 0; cp.async.cg.shared.global.L2::128B [%0], [%1], 16, p;}"
               :: "r"((u32)__cvta_generic_to_shared(to)), "l"(from), "r"((u32)zero));
}
__device__ __forceinline__ void finishCopies() { asm volatile("cp.async.wait_all;" ::: "memory"); }

// The bits that a row's indices need, but at least "low". Above them the transform would only copy.
__device__ __forceinline__ int bitsOf(const Row &row, int low) { return max(32 - __clz(max((u32)row.size(), 1) - 1), low); }

// A row that is little more than a tail is copied down to this bit, and skips the rounds above it.
constexpr int TAIL_BITS = 6;

// Fills a tile: its entry i is the row's coefficient (origin + place(i)) & mask.
template <int Bits, class Place>
__device__ __forceinline__ void readRow(Fe *tile, const Row &row, u32 origin, Place place, u32 mask) {
  constexpr int THREADS = tileThreads(Bits);
  const u32 tails = row.tails, len = row.len;
  Fe *to = tile + padded(threadIdx.x);
  u32 start = origin + place(threadIdx.x), step = place(THREADS), slowBelow = ~0u;
  if (!row.digits) {
#pragma unroll
    for (u32 i = 0; i < (1 << Bits) / THREADS; i++) {
      u32 entry = ((start + i * step) & mask) - tails;
      startCopy(to + padded(i * THREADS), (const Fe *)row.entries + entry, entry >= len);
    }
    finishCopies();
    slowBelow = tails;
  }
  if ((start & mask) >= slowBelow) return;
#pragma unroll 1
  for (u32 i = 0; i < (1 << Bits) / THREADS; i++)
    if (u32 k = (start + i * step) & mask; k < slowBelow) to[padded(i * THREADS)] = row.coefficient(k);
}

// The same for the row's remainder modulo X^(mask + 1) - wrap.
template <class Place> __device__ __forceinline__ void foldRow(Fe *tile, const Row &row, u32 origin, Place place, u32 mask, Fe wrap) {
  const u32 beyond = (max((u32)row.size(), 1) - 1) & ~mask;
#pragma unroll 1
  for (u32 i = 4 * threadIdx.x; i < 1 << LARGE; i += 4 * tileThreads(LARGE))
#pragma unroll 1
    for (i32 k = beyond + ((origin + place(i)) & mask); k >= 0; k -= mask + 1) {
      Fe x[4] = {}, *to = tile + padded(i);
      if (k < row.size()) row.quad(k, x);
      if (__any_sync(~0u, k + mask + 1 < (u32)row.size())) {
        Long sums[4];
#pragma unroll
        for (int e = 0; e < 4; e++) sums[e] = montgomery(to[e], wrap) + Long{x[e], 0};
        shorten<4>(sums, [&](int e) -> Fe & { return x[e]; });
      }
#pragma unroll
      for (int e = 0; e < 4; e++) to[e] = x[e];
    }
}

// The first pass reads or folds the rows, and the others work in place.
enum Kind { READ, FOLD, MIDDLE, LAST };

template <int Bits, Kind K>
__global__ void __launch_bounds__(tileThreads(Bits), 3) passKernel(Pass p, const Row *rows, Twiddles twiddle, Fe *code) {
  extern __shared__ Fe tile[];
  constexpr int THREADS = tileThreads(Bits), EACH = (1 << Bits) / THREADS;
  constexpr bool First = K == READ || K == FOLD;
  if (K == LAST) p.low = p.columnBits = 0;
  // Neighbouring blocks share cache lines of data in the early passes, and twiddles in the last.
  u32 outer = blockIdx.z * gridDim.y + blockIdx.y, number = p.low ? blockIdx.x : outer, r = p.low ? outer : blockIdx.x;
  u32 above = number >> (p.low - p.columnBits);
  // A thread moves the entries start, start + step, ... of the code word.
  auto place = [&](u32 i) { return (i >> p.columnBits << p.low) + (i & ((1 << p.columnBits) - 1)); };
  u32 origin = place(above << Bits) + (number << p.columnBits & ((1u << p.low) - 1));
  u32 start = origin + place(threadIdx.x), step = place(THREADS);
  Fe *mine = tile + padded(threadIdx.x);
  code += ((i64)r << p.logN) + start;

  auto onlyTail = [&] { return Bits == LARGE && rows[r].size() <= 1 << TAIL_BITS; };
  if constexpr (First) {
    Row row = rows[r];
    p.high = min(bitsOf(row, p.low), p.high);
    const u32 mask = (1u << (onlyTail() ? TAIL_BITS : p.high)) - 1;
    if constexpr (K == FOLD) {
      foldRow(tile, row, origin, place, mask, p.wrap);
    } else {
      readRow<Bits>(tile, row, origin, place, mask);
    }
  } else {
#pragma unroll
    for (u32 i = 0; i < EACH; i++) startCopy(mine + padded(i * THREADS), code + (u64)i * step);
    if (onlyTail()) p.high = TAIL_BITS;
    finishCopies();
  }

  const u32 wanted = First && p.low ? min(p.runs - (above << (Bits - p.columnBits)), 1 << (Bits - p.columnBits)) << p.columnBits : 1 << Bits;
  above += p.above;
  if constexpr (First || Bits == SMALL) {
    transform<Bits, First>(tile, p.columnBits + p.high - p.low, p.columnBits, above, twiddle, wanted);
  } else {  // only full rounds, whose strides can be constants
#pragma unroll
    for (int b = Bits - 3; b >= 0; b -= 3)
      if (b >= p.columnBits && b - p.columnBits + p.low < p.high) round<Bits, 3, false>(tile, b, above, twiddle);
    __syncthreads();
  }

  // Values of p and above are rare, so the careful loop runs only if some highest word is all ones.
  if (p.logN >= Bits) {
    u32 highest = 0;
#pragma unroll
    for (u32 i = 0; i < EACH; i++) {
      if (i * THREADS >= wanted) break;
      Fe x = mine[padded(i * THREADS)];
      code[(u64)i * step] = x, highest = max(highest, u32(x.hi >> 32));
    }
    if (highest != ~0u) return;
  }
#pragma unroll 1
  for (u32 i = 0; i < EACH && (start + i * step) >> p.logN == 0; i++) code[i * step] = canonical(mine[padded(i * THREADS)]);
}

const auto LARGE_KERNELS = std::array{passKernel<LARGE, READ>, passKernel<LARGE, FOLD>, passKernel<LARGE, MIDDLE>, passKernel<LARGE, LAST>};

// The runs' w are the powers of the root of order 8 x runs, in bit-reversed order.
__global__ void tableKernel(Fe *table, int logRuns, Fe root) {
  u32 run = blockIdx.x * blockDim.x + threadIdx.x;
  Fe w = power(root, __brev(run) >> (32 - logRuns)), x{WRAP};
  for (int k = 1; k < 8; k++) table[Twiddles::index(run, k)] = x *= w;
}

// One block of positions' tables for the rounds at b = 0, 3 and 6, one after the other. A run's w is that of its low
// nine bits, from the plain table, times that of the rest. A block of threads makes 8 times 512 runs.
__global__ void __launch_bounds__(448) blockTableKernel(Fe *out, const Fe *plain, u32 block, u32 runs, Fe root) {
  __shared__ Fe factors[8][7];
  for (int round = 0; round < blockIdx.x; round++) out += 7 * runs, runs /= 8;
  u32 i = threadIdx.x, start = blockIdx.y * 8 * 512;
  if (start >= runs) return;
  if (i < 8 * 7) factors[i / 7][i % 7] = Fe{WRAP} * power(root, (__brev(block * runs + start + i / 7 * 512) >> 3) * (i % 7 + 1));
  __syncthreads();
  for (u32 k = i; k < 7 * 512; k += 448) {
    Fe low = plain[k];
    for (u32 n = 0; n < 8 && start + n * 512 < runs; n++) {
      Long x = montgomery(low, factors[n][i / 8 % 7]);
      out[7 * (start + n * 512) + k] = narrow(wide(x.low) - (WRAP & x.top));
    }
  }
}

// ---- Values at a few positions. The transform's highest bits leave remainders short enough to evaluate directly.

struct Remainders {
  const Row *rows;
  const u32 *pos;
  Fe *powers;   // on (k, q): x^k for k up to 8, and then the power that leaps over a run of tiles
  Fe *partial;  // on (row, run, q)
  u32 t, run, wanted;
  int finer, low, columnBits;
};

__global__ void pointsKernel(Remainders job, Fe root) {
  const u32 q = blockIdx.x, k = threadIdx.x;
  job.powers[k * job.t + q] = power(root, __brev(job.pos[q] >> job.finer) * (k <= 8 ? k : job.run << job.columnBits));
}

// A block goes down a run of one row's tiles. A thread takes a position, and goes on with Horner's rule through
// its remainder in each tile, eight coefficients at a time.
__global__ void __launch_bounds__(256, 3) remaindersKernel(const Remainders job, Twiddles twiddle) {
  extern __shared__ Fe tile[];
  const int low = job.low, bits = job.columnBits;
  const u32 first = job.run * blockIdx.x;
  Fe *sums = job.partial + ((u64)blockIdx.y * gridDim.x + blockIdx.x) * job.t;
  for (u32 q = threadIdx.x; q < job.t; q += 256) sums[q] = {};
  auto place = [&](u32 i) { return (i >> bits << low) + i % (1 << bits); };
#pragma unroll 1
  for (u32 number = min(first + job.run, (u32)ceilDiv(min(job.rows[blockIdx.y].size(), 1l << low), 1 << bits)); number-- > first;) {
    Row row = job.rows[blockIdx.y];
    int high = bitsOf(row, low);
    readRow<LARGE>(tile, row, number << bits, place, (1u << high) - 1);
    transform<LARGE, true>(tile, bits + high - low, bits, 0, twiddle, job.wanted);
#pragma unroll 1
    for (u32 q = (threadIdx.x + 32 * number) % 256; q < job.t; q += 256) {  // The warps take turns to be idle.
      const u32 start = padded(job.pos[q] >> job.finer >> low << bits), turn = q - start;  // so that neighbours read different banks
      Fe value = sums[q], powers[9];
#pragma unroll
      for (int k = 0; k < 9; k++) powers[k] = job.powers[(k < 8 ? (k + turn) % 8 : k) * job.t + q];
#pragma unroll 1
      for (int at = padded((1 << bits) - 8); at >= 0; at -= padded(8)) {
        Acc sum;
#pragma unroll
        for (int k = 0; k < 8; k++) sum.add(tile[start + at + (k + turn) % 8], powers[k]);
        sum.add(value, powers[8]);
        value = sum.value();
      }
      sums[q] = value;
    }
    __syncthreads();
  }
}

__global__ void joinKernel(Remainders job, u32 runs, Fe *values) {
  const u32 q = blockIdx.x * 32 + threadIdx.x, row = blockIdx.y;
  if (q >= job.t) return;
  Fe leap = job.powers[9 * job.t + q], sum{};
#pragma unroll 4
  for (int k = runs; k--;) sum = mulAdd(sum, leap, job.partial[((u64)row * runs + k) * job.t + q]);
  values[row * job.t + q] = sum;
}

u32 reversed(u32 x) { return x ? reversed(x / 2) / 2 | x << 31 : 0; }

struct Table {
  Twiddles twiddles{};
  i64 runs = 0;
};

}  // namespace

Twiddles twiddles(Card &c, i64 n) {
  auto &[t, runs] = c.state<Table>();
  if (i64 wanted = std::max<i64>(n, 1 << LARGE) / 8; runs < wanted) {
    runs = wanted;
    CUDA(cudaFree((Fe *)t.table));  // only the sizing pass has seen it
    CUDA(cudaMalloc(&t.table, 7 * runs * sizeof(Fe)));
    std::ranges::fill(t.late, t.table);
    tableKernel<<<runs / 256, 256, 0, c.stream>>>((Fe *)t.table, ceilLog2(runs), rootOfUnity(8 * runs));
    CUDA(cudaStreamSynchronize(c.stream));
    for (auto kernel : LARGE_KERNELS)
      CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, tileBytes(LARGE)));
  }
  return t;
}

Encode prepareEncode(Card &c, const std::vector<Row> &hostRows, i64 n, i64 all) {
  REQUIRE(hostRows.size() < 1 << 16);
  i64 longest = 1 << (LARGE + 6);
  for (const Row &row : hostRows) longest = std::max(longest, row.size());
  int logN = ceilLog2(n), blocks = all / n, top = std::min(logN, ceilLog2(longest));
  bool fold = longest > n || std::ranges::any_of(hostRows, [](auto &row) { return row.digits > 0; });  // also for ints
  const Row *rows = c.constant(hostRows);
  // With several blocks, the plain table serves down to bit 9, and each block makes its own for the rest.
  Twiddles plain = twiddles(c, blocks > 1 ? n * blocks >> 9 : n);
  Fe *tables = blocks > 1 ? c.scratch<Fe>(n) : nullptr;
  static const Fe root = rootOfUnity(1ul << 32);

  return [=](int block, int first, int end, Fe *code, cudaStream_t stream) {
    Twiddles own = plain;
    Fe *table = tables;
    if (tables && !first) blockTableKernel<<<dim3(3, n / 8 / (8 * 512)), 448, 0, stream>>>(tables, plain.table, block, n / 8, root);
    for (int round = 0; round < 3 && blocks > 1; round++) {
      i64 runs = n >> (3 * round + 3);
      own.late[round] = table - 7 * block * runs, table += 7 * runs;
    }
    int count = end - first, high = top, bits = blocks == 1 && logN < 2 * SMALL + (count <= 4) ? SMALL : LARGE;
    Fe wrap = Fe{WRAP} * power(root, reversed(block));
    do {
      // An early pass has at most 128 columns, and a large one at least four. A middle pass takes 6 or 9 bits.
      int low = high <= bits ? 0 : high < 2 * LARGE - 1 ? std::min(bits, high - bits + 6) : high < 29 ? LARGE + 6 : LARGE + 9;
      Pass pass = {logN, high, low, low ? bits - (high - low) : 0, u32(block * n >> std::max(high, bits)), (u32)ceilDiv(n, 1 << low), wrap};
      Kind kind = high < top ? (low ? MIDDLE : LAST) : fold ? FOLD : READ;
      auto kernel = bits == LARGE ? LARGE_KERNELS[kind] : kind == LAST ? passKernel<SMALL, LAST> : passKernel<SMALL, READ>;
      u32 tiles = ceilDiv(roundUp(n, 1l << high), 1 << bits), layers = 1 << ceilLog2(ceilDiv(tiles, 1 << 15));
      dim3 grid = low ? dim3(tiles, count) : dim3(count, tiles / layers, layers);
      kernel<<<grid, tileThreads(bits), tileBytes(bits), stream>>>(pass, rows + first, low ? plain : own, code);
      high = low;
    } while (high);
  };
}

Step prepareColumnsByTransform(Card &c, const Json &j, const u32 *pos, Fe *values) {
  std::vector<Row> rows = parseRows(c, j);
  const i64 count = rows.size(), t = j["t"].num();
  REQUIRE(count == j["rows"].num());
  if (!count) return {};
  // A level costs half a product for each position of the code, and halves the products that are left for Horner's rule.
  const i64 n = j["n"].num();
  const int finer = j["woven"].flag() ? ceilLog2(c.cards) : 0, levels = std::clamp(ceilLog2(t) - 1, 4, 9);
  const int low = std::max(ceilLog2(n) - finer, LARGE) - levels;
  const u32 wanted = ceilDiv(n >> finer, 1 << low) << (LARGE - levels);
  const i64 tiles = 1 << (low + levels - LARGE), run = ceilDiv(tiles, std::clamp(36 * c.sms / count, 1l, 256l)), runs = ceilDiv(tiles, run);
  const Remainders job{c.constant(rows), pos, c.scratch<Fe>(10 * t), c.scratch<Fe>(count * runs * t), (u32)t, (u32)run, wanted, finer, low, LARGE - levels};
  CUDA(cudaFuncSetAttribute(remaindersKernel, cudaFuncAttributeMaxDynamicSharedMemorySize, tileBytes(LARGE)));

  return [=, &c, twiddle = twiddles(c, 1 << LARGE), root = rootOfUnity(1ul << 32)] {
    pointsKernel<<<t, 10, 0, c.stream>>>(job, root);
    remaindersKernel<<<dim3(runs, count), 256, tileBytes(LARGE), c.stream>>>(job, twiddle);
    joinKernel<<<dim3(ceilDiv(t, 32), count), 32, 0, c.stream>>>(job, runs, values);
  };
}
