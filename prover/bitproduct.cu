// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction bitproduct of spec/MACHINE.md, section 11.
//
// A coefficient of b[a] times a row's word counts the bits that the word shares with a shifted b[a]. So a run's sums are
// one product of 0/1 matrices. The products with b2, d and then c are small.
#include <cuda_pipeline.h>

#include "bits.cuh"
#include "padding.h"

namespace {

constexpr int COEFS = 192;                                       // of one row in one run
constexpr int TILE = 96, DEPTH = 16, STAGES = 4, THREADS = 128;  // rows and places in a step
constexpr int SHARED = STAGES * DEPTH * (COEFS + TILE) * sizeof(u32);
using Total = unsigned long long;

// A row's polynomial has YS powers of y and so many of x; after d and c it has WIDE.
template <int YS> constexpr int XS = 64 * YS - 32;
template <int YS> constexpr int WIDE = XS<YS> + 160;

// The J2 places with one j1 and a count as one long place.
struct Table {
  const u32 *planes, *c;
  u32 *ofRuns, *counts;  // [run][32 rows][coefficient][row], and [row][coefficient]; rows count through the chunks
  i8 *L;
  i64 digitStride;
  int J1, A, J2, R, c0, digits, size;  // size: coefficients of a row
  Distinct chunks;
  // Committed row i is the sum of the terms (row, factor) from starts[i] to starts[i + 1].
  int pairs;
  const int *starts;
  const int2 *terms;

  HD i64 groups() const { return (J1 * J2 * R + 31) / 32; }
  __device__ u32 *ofRun(int run, u32 row) const { return ofRuns + (run * groups() + row / 32) * (32 * COEFS) + row % 32; }
  __device__ u32 &count(i64 chunk, u32 row, u32 k) const { return counts[(chunk * R + row) * size + k]; }
  __device__ void addCommitted(u32 *four, int chunk, int row, int k) const {
    for (int i = starts ? starts[row] : 0; i < (starts ? starts[row + 1] : 1); i++) {
      const int2 term = starts ? terms[i] : int2{row, 1};
      const uint4 x = (const uint4 &)count(chunk, term.x, k);
      four[0] += term.y * x.x, four[1] += term.y * x.y, four[2] += term.y * x.z, four[3] += term.y * x.w;
    }
  }
};

struct Task {
  int table, chunk, row, rows, a, places;
};

// Bits 64 h and up of column j. A whole warp calls it.
__device__ u64 halfColumn(const u32 *bits, int h, u32 j) {
  const u32 *own = bits + j / 32 * 128 + 64 * h + threadIdx.x % 32;
  return __ballot_sync(~0u, own[0] >> j % 32 & 1) | (u64)__ballot_sync(~0u, own[32] >> j % 32 & 1) << 32;
}

// Lane l of word 96 h + i is b[a]'s coefficient of x^(i - l) y^h. A warp takes one a and h.
__global__ void shiftCoins(const u32 *b, u32 *shifted) {
  const u32 warp = blockIdx.x * 8 + threadIdx.x / 32;
  const u128 bits = (u128)halfColumn(b, warp % 2, warp / 2) << 31;
  for (int i = threadIdx.x % 32; i < 96; i += 32) shifted[96l * warp + i] = __brev(bits >> i);
}

__global__ void __launch_bounds__(THREADS, 2) countShared(const Table *tables, const Task *tasks, const u32 *shifted, int run) {
  extern __shared__ __align__(128) u32 stages[];
  const Task task = tasks[blockIdx.x];
  const Table table = tables[task.table];
  const i64 stride = table.J2 * table.R;
  const int steps = ceilDiv(task.places, DEPTH);
  const bits::ByPlace<COEFS, u64, 8> left{shifted + (i64)(task.a % run) * COEFS, COEFS, COEFS};
  const u32 *place = table.planes + (task.chunk / table.J2 * table.A + task.a) * stride + task.chunk % table.J2 * table.R;
  const bits::ByPlace<TILE, u32, 8> right{place + task.row, stride, task.rows};
  const u32 first = task.chunk * table.R + task.row;
  u32 *counts = table.ofRun(task.a / run, 0);
  __builtin_assume(__isGlobal(counts));
  bits::multiply<2, 2, DEPTH, STAGES>(left, right, task.places, cute::make_coord_iterator(steps), stages, [](int, int) { return true; }, [&](u32 k, u32 row, uint2 two) {
    if (row < task.rows) atomicAdd((Total *)(counts + ((first + row) / 32 * COEFS + k) * 32l + (first + row) % 32), two.x | (Total)two.y << 32);
  });
}

// A thread has eight powers of x in "sums", and in x their coefficients after those of the eight below. This adds them
// times one byte of each half of a public column, whose bits are the same for the whole warp. They go two at a time.
template <class T> __device__ __forceinline__ void addByte(T (*sums)[8], const u32 (&x)[16], const u64 (&halves)[2], int byte) {
  const u32 bytes[] = {u32(halves[0] >> 8 * byte), u32(halves[1] >> 8 * byte)};
#pragma unroll
  for (int i = 0; i < 8; i++) {
    T *to = sums[i % 2];
    const u32 *from = x + 8 - i / 2 * 2;
    const bool low = bytes[i % 2] & 1 << i / 2 * 2, high = bytes[i % 2] & 2 << i / 2 * 2;
    if (low) {
      if (high) {
        for (int e = 0; e < 8; e++) to[e] += (T)from[e] + from[e - 1];
      } else {
        for (int e = 0; e < 8; e++) to[e] += from[e];
      }
    } else if (high) {
      for (int e = 0; e < 8; e++) to[e] += from[e - 1];
    }
  }
}

// A lane has one row.
template <int YS> __global__ void __launch_bounds__(2 * XS<YS>, 3) timesB2(const Table *tables, const Task *tasks, const u32 *b2, int run) {
  const Task task = tasks[blockIdx.x];
  const Table &table = tables[task.table];
  const int own = threadIdx.x / 32 * 2 + blockIdx.y, row = task.row + threadIdx.x % 32, runs = ceilDiv(table.A, run);
  __shared__ uint4 staged[2][8 * COEFS];
  auto stage = [&](int k) {
    for (int i = threadIdx.x; i < 8 * COEFS && k < runs; i += blockDim.x) __pipeline_memcpy_async(&staged[k % 2][i], (const uint4 *)table.ofRun(k, task.row) + i, 16);
    __pipeline_commit();
  };
  stage(0);
  u32 sums[3][8] = {};
  for (int k = 0; k < runs; k++) {
    stage(k + 1);
    const u64 halves[] = {YS > 2 ? halfColumn(b2, 0, k) : 1, YS > 2 ? halfColumn(b2, 1, k) : 0};
    __pipeline_wait_prior(1);
    __syncthreads();
#pragma unroll
    for (int h = 0; h < 2; h++) {
      u32 x[16] = {};
      auto fetch = [&, in = (const u32 *)staged[k % 2] + h * 96 * 32 + threadIdx.x % 32](int eight) {
        for (int e = 0; e < 8; e++) x[8 + e] = x[e], x[e] = (u32)eight < 12 ? in[(8 * eight + e) * 32] : 0;
      };
      int byte = max(own - 12, 0);
      fetch(own - byte);
#pragma unroll 1
      for (; byte <= min(own, 7); byte++) fetch(own - byte - 1), addByte(sums + h, x, halves, byte);
    }
    __syncthreads();
  }
  for (int i = 0; i < 2 * YS && row < table.J1 * table.J2 * table.R; i++) {
    const u32 *four = sums[i / 2] + i % 2 * 4;
    (uint4 &)table.count(0, row, i / 2 * XS<YS> + 8 * own + i % 2 * 4) = {four[0], four[1], four[2], four[3]};
  }
}

// In these two, task.a is the number of the chunk's polynomial. A warp has one task here.
template <int YS> using OfChunk = Total[YS + 1][WIDE<YS>];
template <int YS, class T> __global__ void __launch_bounds__(128, 4) timesD(const Table *tables, const Task *tasks, u32 count, const u32 *d, OfChunk<YS> *ofChunks) {
  const u32 warp = blockIdx.x * 4 + threadIdx.x / 32, lane = threadIdx.x % 32;
  if (warp >= count) return;
  const Task task = tasks[warp];
  const Table &table = tables[task.table];
#ifdef CHAIN
  const int step = YS > 2 && table.A >> 19 ? 2 : 4;  // A long table's rows go one at a time, since two could pass 32 bits.
#endif
  T sums[YS + 1][8] = {};
#pragma unroll 1
  for (int row = task.row; row < task.row + task.rows; row += 2) {
    const u64 halves[] = {halfColumn(d, 0, row / 2), halfColumn(d, 1, row / 2)};
#pragma unroll
    for (int h = 0; h < YS; h++) {
#ifdef CHAIN
#pragma unroll 1
      for (int first = 0; first < 4; first += step) {
        u32 pair[8] = {}, x[16];
        for (int k = 0; k < 4; k++)
          if (u32 i = 8 * lane + k % 2 * 4 - k / 2 * 32; i < XS<YS> && first <= k && k < first + step) table.addCommitted(pair + k % 2 * 4, task.chunk, row + k / 2, h * XS<YS> + i);
        for (int e = 0; e < 8; e++) x[e] = pair[e];
#pragma unroll 1
        for (int byte = 0; byte < 8; byte++) {
          for (int e = 0; e < 8; e++) x[8 + e] = x[e], x[e] = __shfl_sync(~0u, pair[e], (lane - byte - 1) % 32);  // The last eight lanes have zeros.
          addByte(sums + h, x, halves, byte);
        }
      }
#else
      u32 pair[8] = {}, x[16];
      for (int k = 0; k < 4; k++)
        if (u32 i = 8 * lane + k % 2 * 4 - k / 2 * 32; i < XS<YS>) table.addCommitted(pair + k % 2 * 4, task.chunk, row + k / 2, h * XS<YS> + i);
      for (int e = 0; e < 8; e++) x[e] = pair[e];
#pragma unroll 1
      for (int byte = 0; byte < 8; byte++) {
        for (int e = 0; e < 8; e++) x[8 + e] = x[e], x[e] = __shfl_sync(~0u, pair[e], (lane - byte - 1) % 32);  // The last eight lanes have zeros.
        addByte(sums + h, x, halves, byte);
      }
#endif
    }
  }
  for (int i = 0; i < 8 * YS + 8; i++)
    if (8 * lane < XS<YS> + 96) atomicAdd(&ofChunks[task.a][i / 8][8 * lane + i % 8], (Total)sums[i / 8][i % 8]);
}

// A thread has one power of x.
template <int YS> __global__ void __launch_bounds__(WIDE<YS>, 3) timesC(const Table *tables, const Task *tasks, const OfChunk<YS> *ofChunks, Fe *out) {
  __shared__ Total all[YS + 1][64 + WIDE<YS>];
  const Task task = tasks[blockIdx.x];
  const Table &table = tables[task.table];
  const u64 halves[] = {halfColumn(table.c, 0, table.c0 + task.chunk), halfColumn(table.c, 1, table.c0 + task.chunk)};
  for (int h = 0; h <= YS; h++) all[h][threadIdx.x % 64] = 0, all[h][64 + threadIdx.x] = ofChunks[task.a][h][threadIdx.x];
  __syncthreads();
  Total sums[YS + 2] = {};
#pragma unroll
  for (int i = 0; i < 64; i++)
    for (int k = 0; k < 2 * YS + 2; k++) sums[k / 2 + k % 2] += all[k / 2][64 + threadIdx.x - i] * u32(halves[k % 2] >> i & 1);
  for (int h = 0; h < YS + 2; h++) atomicAdd((Total *)&out[WIDE<YS> * h + threadIdx.x].lo, sums[h]);
}

// A block has one power of y.
template <int YS> __global__ void timesColumn(const Fe *in, const u32 *bits, int column, Fe *out, bool add) {
  const u64 halves[] = {halfColumn(bits, 0, column), halfColumn(bits, 1, column)};
  u128 sum = add ? out[blockIdx.x * blockDim.x + threadIdx.x].lo : 0;
  for (int k = 0; k < 128; k++)
    if (const u32 h = blockIdx.x - k / 64, i = threadIdx.x - k % 64; h < YS + 2 && i < WIDE<YS> && halves[k / 64] >> k % 64 & 1) sum += in[WIDE<YS> * h + i].lo;
  out[blockIdx.x * blockDim.x + threadIdx.x] = narrow(sum);
}

// A thread writes four coefficients of L at a time.
__global__ void writeDigits(const Table *tables, const Task *tasks) {
  const Task task = tasks[blockIdx.x];
  const Table table = tables[task.table];
  const i64 source = table.chunks.source(task.chunk), size = table.R * table.size;
  for (u32 i = 4 * (blockIdx.y * blockDim.x + threadIdx.x); i < size; i += 4 * gridDim.y * blockDim.x) {
    const uint4 four = (const uint4 &)table.count(source, 0, i);
    u32 x[] = {four.x, four.y, four.z, four.w};
    for (i64 digit = 0; digit < table.digits; digit++) {
      (char4 &)table.L[digit * table.digitStride + task.chunk * size + i] = make_char4(x[0], x[1], x[2], x[3]);
      for (u32 &y : x) y = y + 128 >> 8;
    }
  }
}

void readForms(Card &c, const Json &j, Table &table) {
  std::vector<int> starts{0};
  std::vector<int2> terms;
  for (int slot = 0; slot < j["slots"].num(); slot++)
    for (const Json &form : j["forms"]) {
      int row = slot * form.size();
      for (const Json &factor : form)
        if (row++; factor.num()) terms.push_back({row - 1, (int)factor.num()});
      REQUIRE(row <= table.R);
      starts.push_back(terms.size());
    }
  table.pairs = starts.size() / 2, starts.push_back(terms.size());
  table.starts = c.constant(starts), table.terms = c.constant(terms);
}

// Sets "out" to the sum over some tables, without the factor c1.
template <int YS> Step prepare(Card &c, const Json &j, const std::vector<const Json *> &some, Fe *out) {
  constexpr int SIZE = YS * XS<YS>;
  const bool small = YS == 2 && std::ranges::all_of(some, [](const Json *t) { return (*t)["A"].num() <= 1 << 12 && !t->has("forms"); });
  const int run = YS > 2 ? j["run"].num() : 1 << 25;
  i64 allRows = 0, allChunks = 0, ofRuns = 0, longest = 0, words = 0;
  for (const Json *x : some) {
    const Json &t = *x;
    const i64 chunks = t["J1"].num() * t["J2"].num(), R = t["R"].num(), A = t["A"].num();
    allChunks += chunks, allRows += chunks * R, words += chunks * R * A, longest = std::max(longest, roundUp(std::min<i64>(A, run), 32));
    ofRuns += ceilDiv(A, run) * roundUp(chunks * R, 32) * COEFS;
  }
  const int PAIRS = std::clamp<i64>(allRows / (32 * c.sms), 1, small ? 16 : 4);  // for one warp
  const size_t bytes = allChunks * sizeof(OfChunk<YS>) + ofRuns * sizeof(u32);
  const auto ofChunks = (OfChunk<YS> *)c.scratch<u8>(bytes);
  u32 *cleared = (u32 *)(ofChunks + allChunks), *counts = c.scratch<u32>(allRows * SIZE), *shifted = c.scratch<u32>(longest * COEFS);

  std::vector<Table> tables;
  std::vector<Task> tiles, groups, pairs, chunks;
  for (const Json *x : some) {
    const Json &t = *x;
    const Buffer &L = c.buffer(t["L"]), &planes = c.buffer(t["planes"]);
    const int k = tables.size(), first = chunks.size(), J1 = t["J1"].num(), A = t["A"].num(), J2 = t["J2"].num(), R = t["R"].num();
#ifdef CHAIN
    // A place adds at most 3,584 to a coefficient: twice the peak of a product of 32, 64 and 64 ones.
    REQUIRE(R % 4 == 0 && A > 0 && (YS > 2 ? A <= 1 << 20 : A < 1 << 25) && L.n >= (i64)J1 * J2 * R * SIZE);
#else
    REQUIRE(R % 4 == 0 && A > 0 && A < 1 << (YS > 2 ? 19 : 25) && L.n >= (i64)J1 * J2 * R * SIZE);
#endif
    const Sources sources = rowsOf(c, planes) == J1 * A ? sourcesOf(c, J1 * A * J2, {&planes}) : Sources();
    auto source = [&](int chunk) { return sources.empty() ? chunk : chunk / J2 * J2 + (int)sources[chunk % J2]; };
    tables.push_back({c.at<u32>(t["planes"]), c.at<u32>(t["c"]), cleared, counts, c.at<i8>(t["L"]), L.n, J1, A, J2, R, (int)t["c0"].num(), L.digits, SIZE, {c, sources}, R / 2});
    if (t.has("forms")) readForms(c, t, tables[k]);
    cleared += ceilDiv(A, run) * tables[k].groups() * 32 * COEFS, counts += (i64)J1 * J2 * R * SIZE;

    const int most = std::clamp<i64>(words / (16 * c.sms * TILE), 256, 2048);
    for (int chunk = 0, start = 0, grouped = 0; chunk < J1 * J2; chunk++) {
      chunks.push_back({k, chunk, 0, 0, first + source(chunk)});
      if (source(chunk) == chunk) {
        for (int pair = 0; pair < tables[k].pairs; pair += PAIRS) pairs.push_back({k, chunk, 2 * pair, 2 * std::min(PAIRS, tables[k].pairs - pair), first + chunk});
        for (grouped = std::max(grouped, chunk * R / 32 * 32); grouped < (chunk + 1) * R; grouped += 32) groups.push_back({k, 0, grouped});
        if ((chunk + 1) % J2 && source(chunk + 1) == chunk + 1) continue;
        for (int from = 0, rows = (chunk + 1 - start) * R; from < A; from += run)
          for (int a = from, end = std::min(A, from + run), step = roundUp(ceilDiv(end - a, ceilDiv(end - a, most)), DEPTH); a < end; a += step)
            for (int row = 0; row < rows; row += TILE) tiles.push_back({k, start, row, std::min(TILE, rows - row), a, std::min(step, end - a)});
      }
      start = chunk + 1;
    }
  }
  std::ranges::stable_sort(tiles, std::greater(), &Task::places);
  std::ranges::stable_sort(groups, std::greater(), [&](Task t) { return tables[t.table].A; });
  const u32 *b = c.at<u32>(j["b"]), *b2 = YS > 2 ? c.at<u32>(j["b2"]) : nullptr, *d = c.at<u32>(j["d"]);
  const u32 tileCount = tiles.size(), groupCount = groups.size(), pairCount = pairs.size();
  CUDA(cudaFuncSetAttribute(countShared, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED));

  return [=, &c, tables = c.constant(tables), tiles = c.constant(tiles), groups = c.constant(groups), pairs = c.constant(pairs),
          chunks = c.constant(chunks)] {
    CUDA(cudaMemsetAsync(ofChunks, 0, bytes, c.stream));
    CUDA(cudaMemsetAsync(out, 0, (YS + 2) * WIDE<YS> * sizeof(Fe), c.stream));
    if (!tileCount) return;
    shiftCoins<<<longest / 4, 256, 0, c.stream>>>(b, shifted);
    countShared<<<tileCount, THREADS, SHARED, c.stream>>>(tables, tiles, shifted, run);
    timesB2<YS><<<dim3(groupCount, 2), 2 * XS<YS>, 0, c.stream>>>(tables, groups, b2, run);
    (small ? timesD<YS, u32> : timesD<YS, Total>)<<<ceilDiv(pairCount, 4), 128, 0, c.stream>>>(tables, pairs, pairCount, d, ofChunks);
    timesC<YS><<<allChunks, WIDE<YS>, 0, c.stream>>>(tables, chunks, ofChunks, out);
    writeDigits<<<dim3(allChunks, 8), 256, 0, c.stream>>>(tables, chunks);
  };
}

}  // namespace

INSTRUCTION(bitproduct) {
  std::vector<const Json *> brief, others;
  for (const Json &t : j["tables"]) (t["A"].num() > j["run"].num() || t["size"].num() == 480 ? others : brief).push_back(&t);
  const u32 *c1 = j.has("c1") ? c.at<u32>(j["c1"]) : nullptr, *b2 = c.at<u32>(j["b2"]);
  Fe *out = c.at<Fe>(j["out"]), *ofCard = c1 ? c.scratch<Fe>(5 * WIDE<3>) : out, *ofBrief = c.scratch<Fe>(4 * WIDE<2>);
  return [=, &c, first = prepare<2>(c, j, brief, ofBrief), second = prepare<3>(c, j, others, ofCard)] {
    first(), second();
    timesColumn<2><<<5, WIDE<3>, 0, c.stream>>>(ofBrief, b2, 0, ofCard, true);
    if (c1) timesColumn<3><<<6, WIDE<3> + 64, 0, c.stream>>>(ofCard, c1, c.id, out, false);
  };
}
