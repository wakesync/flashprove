// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions "order" and "trees" (spec/LONG.md, section 1), and sums under a net's weights.
// Nets: cf. Bellare, Garay and Rabin. Trees: cf. Goldwasser, Kalai and Rothblum, and Thaler (CREDITS.md).
#include <cub/device/device_radix_sort.cuh>

#include "g127.h"
#include "gemm.h"
#include "sum.cuh"
#include "sum.h"
#include "units.h"

namespace {

__global__ void drawNumbers(Stream strings, u64 *numbers, u32 *names, u32 n) {
  const u32 i = blockIdx.x * 128 + threadIdx.x;
  if (4 * i >= n) return;
  const Digest x = strings.string(i);
  for (int k = 0; k < 4; k++) numbers[4 * i + k] = x.w[k], names[4 * i + k] = 4 * i + k;
}

__global__ void putRanks(const u32 *sorted, u32 *out, u32 n) {
  if (u32 i = blockIdx.x * 256 + threadIdx.x; i < n) out[sorted[i]] = i;
}

// ---- Products. A thread reads eight rows of one level, and writes their products in the next three.

constexpr int DEPTH = 3, LEAVES = 1 << DEPTH, THREADS = 256;

struct Levels {
  Bin *level[DEPTH + 1];  // null if it isn't written
  const u32 *pages[DEPTH + 1];
  u32 rows[DEPTH + 1];
};

struct Wires {
  const Bin *in;
  const u32 *pages, *list;
  u32 size, lines;
};

__device__ __forceinline__ Bin load(const Bin *p) {
  const ulonglong2 x = __ldg((const ulonglong2 *)p);
  return {x.x, x.y};
}

template <bool WIRED> __global__ void __launch_bounds__(THREADS, 3) treeKernel(Wires wires, Levels tree, u32 width) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x, first = blockIdx.y * LEAVES, page = blockIdx.z;
  if (WIRED && blockIdx.z + 2 < gridDim.z) {  // A later page comes in order.
    const u32 share = ceilDiv(wires.size, 8 * gridDim.x * gridDim.y), line = (blockIdx.y * gridDim.x + blockIdx.x) * share + threadIdx.x;
    if (threadIdx.x < share && 8 * line < wires.size) asm volatile("prefetch.global.L2 [%0];" ::"l"(wires.in + (i64)wires.pages[page + 2] * wires.size + 8 * line));
  }
  if (i >= width) return;
  auto node = [&](int level, int j) { return tree.level[level] + ((i64)tree.pages[level][page] * tree.rows[level] + (first >> level) + j) * width + i; };
  auto put = [&](int level, int j, Bin x) {
    if (tree.level[level] && (first >> level) + j < tree.rows[level]) __stcs((ulonglong2 *)node(level, j), ulonglong2{x.lo, x.hi});
  };
  Bin v[LEAVES];
  u32 w[LEAVES];
#pragma unroll
  for (int j = 0; WIRED && j < LEAVES; j++) w[j] = first + j < wires.lines ? __ldg(wires.list + (first + j) * width + i) : ~0u;
#pragma unroll
  for (int j = 0; j < LEAVES; j++) {
    v[j] = Bin{1};
    if (WIRED && first + j < wires.lines) {
      if (w[j] < wires.size) v[j] = load(wires.in + (i64)wires.pages[page] * wires.size + w[j]);
    } else if (first + j < tree.rows[0] && tree.level[0]) {
      v[j] = load(node(0, j));
    }
  }
#pragma unroll
  for (int j = 0; WIRED && j < LEAVES; j++)
    if (first + j < wires.lines) put(0, j, v[j]);
#pragma unroll
  for (int level = 1; level <= DEPTH; level++) {
#pragma unroll
    for (int j = 0; j < LEAVES >> level; j++) put(level, j, v[j] = v[2 * j] * v[2 * j + 1]);
  }
}

// Only the roots.
__global__ void __launch_bounds__(THREADS, 3) rootKernel(Wires wires, Bin *out, const u32 *pages, u32 width) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x;
  if (i >= width) return;
  const Bin *in = wires.in + (i64)wires.pages[blockIdx.y] * wires.size;
  Bin product{1};
  for (u32 first = 0; first < wires.lines; first += LEAVES) {
    Bin v[LEAVES];
    u32 w[LEAVES];
#pragma unroll
    for (int j = 0; j < LEAVES; j++) w[j] = first + j < wires.lines ? __ldg(wires.list + (first + j) * width + i) : ~0u;
#pragma unroll
    for (int j = 0; j < LEAVES; j++) v[j] = w[j] < wires.size ? load(in + w[j]) : Bin{1};
#pragma unroll
    for (int j = 0; j < LEAVES; j += 2) product = mulLoose(product, mulLoose(v[j], v[j + 1]));
  }
  out[(i64)pages[blockIdx.y] * width + i] = tighten(product);
}

// ---- Sums of products of two integers, where one has a single digit

struct Digits {
  Fe *out;
  const i32 *sums;
  u32 rows, columns, digits, parts;
  Path toOut;
  Paths paths;
  bool add;
};

__global__ void joinDigits(const Digits job, Fe scale) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x, n = job.rows * job.columns;
  if (i >= n) return;
  Fe total{};
  for (int d = job.digits; d--;) {
    i64 sum = 0;
    for (u32 part = 0; part < job.parts; part++) sum += job.sums[((i64)d * job.parts + part) * n + i];
    total = mulAdd(total, Fe{256}, fromSigned(sum));
  }
  Fe &out = job.out[job.paths.follow(job.toOut, i)];
  if (job.add) tasks::scatter(&out, total * scale);
  else out = total * scale;
}

}  // namespace

INSTRUCTION(order) {
  const i64 n = c.buffer(j["out"]).n, room = roundUp(n, 4);
  u64 *numbers = c.scratch<u64>(2 * room);
  u32 *names = c.scratch<u32>(2 * room);
  size_t bytes = 0;
  CUDA(cub::DeviceRadixSort::SortPairs(nullptr, bytes, numbers, numbers + room, names, names + room, n));
  return [=, &c, work = c.scratch<u8>(bytes), out = c.at<u32>(j["out"]), first = j["first"].num()]() mutable {
    drawNumbers<<<ceilDiv(n, 512), 128, 0, c.stream>>>(c.coins(first), numbers, names, n);
    CUDA(cub::DeviceRadixSort::SortPairs(work, bytes, numbers, numbers + room, names, names + room, n, 0, 64, c.stream));  // keeps the order of equals
    putRanks<<<ceilDiv(n, 256), 256, 0, c.stream>>>(names + room, out, n);
  };
}

INSTRUCTION(trees) {
  const i64 size = j["size"].num(), pages = j["pages"].num(), lines = j["lines"].num(), width = j["width"].num();
  const bool top = j["top"].flag();
  Dims rows{j["rows"].num()};
  while (rows.back() > 1) rows.push_back(rows.back() / 2 + (rows.back() / 2 % 2 && rows.back() > 2));
  REQUIRE(j["out"].size() == (top ? 1 : rows.size()) && lines <= rows[0] && rows[0] * width < 1ll << 32 && size < 1ll << 32);

  // Pages that are dead in all levels are left out. The others are found by their numbers.
  std::vector<View> views{c.view(j["in"])};
  for (const Json &out : j["out"]) views.push_back(c.view(out));
  std::vector<std::vector<u32>> numbers(views.size());
  auto entries = [&](int v) { return v == 0 ? size : top ? width : rows[v - 1] * width; };
  for (i64 page = 0; page < pages; page++) {
    auto isLive = [&](int v) { return !hasUnits(views[v]) || views[v].b->units->isLive((views[v].o + page * entries(v)) / views[v].b->units->size); };
    if (!isLive(1)) continue;
    for (size_t v = 0; v < views.size(); v++) {
      const Units *units = views[v].b->units.get();
      REQUIRE((!v || isLive(v)) && (!units || (units->size % entries(v) == 0 && views[v].o % entries(v) == 0)));
      numbers[v].push_back(units ? units->place(views[v].o + page * entries(v)) / entries(v) : page);
    }
  }
  for (View &v : views)
    if (hasUnits(v)) v.p = (Bin *)v.p - (v.b->units->before[v.o / v.b->units->size] * v.b->units->size + v.o % v.b->units->size);

  std::vector<Step> steps{fillOnes(c, *views[0].b)};
  for (i64 done = 0, count = numbers[0].size(), some; (some = std::min<i64>(count - done, 65535)); done += some) {
    auto list = [&](int v) { return c.constant(numbers[v]) + done; };
    const Wires wires{(const Bin *)views[0].p, list(0), c.at<u32>(j["wires"]), (u32)size, (u32)lines};
    if (top) {
      steps.push_back([=, &c, out = (Bin *)views[1].p, list = list(1)] { rootKernel<<<dim3(ceilDiv(width, THREADS), some), THREADS, 0, c.stream>>>(wires, out, list, width); });
      continue;
    }
    for (int from = 0; from == 0 || from + 1 < rows.size(); from += DEPTH) {
      Levels tree{};
      i64 groups = 1;
      for (int l = from; l < rows.size() && l <= from + DEPTH; l++) {
        tree.level[l - from] = (Bin *)views[l + 1].p, tree.pages[l - from] = list(l + 1), tree.rows[l - from] = rows[l];
        if (!l && views[1].b->leavesOf) tree.level[0] = nullptr;
        groups = std::max(groups, ceilDiv(rows[l], LEAVES >> (l - from)));
      }
      REQUIRE(groups < 1 << 16);
      steps.push_back([=, &c] { (from ? treeKernel<false> : treeKernel<true>)<<<dim3(ceilDiv(width, THREADS), groups, some), THREADS, 0, c.stream>>>(wires, tree, width); });
    }
  }
  return sequence(steps);
}

// out[row, column] = the sum over k of x[row, k] y[column, k], by a product of byte matrices for each digit of x.
SUM_PATH(bytes) {
  auto isPlain = [](const View &v) { return v.b->kind == Buffer::Int && !v.b->bf16 && !v.form && !v.l; };
  if (s.in.size() != 2 || !isPlain(s.in[0]) || !isPlain(s.in[1]) || (s.out.l && !s.add)) return {};
  const bool swapped = s.in[1].b->digits != 1;
  const View &x = s.in[swapped], &y = s.in[!swapped];
  int column = -1, k = -1;
  i64 m = 1, pitch = 0, span = 0;
  Walk walk{s.dims, {0}};
  for (int d : memoryOrder(s.dims, x)) {
    if (x.s[d] == 1 && y.s[d] == 1 && !has(s.out, d)) k = d;
    else if (y.s[d] > 0 && !x.s[d] && column < 0) walk.order[0] = column = d;
    else if (x.s[d] > 0 && !y.s[d] && x.s[d] == m * (pitch = pitch ? pitch : x.s[d])) m *= s.dims[d], walk.order.push_back(d);
    else return {};
  }
  for (int d : memoryOrder(s.dims, s.out)) {
    if (d != k && (!has(s.out, d) || (!s.add && std::abs(s.out.s[d]) <= span))) return {};
    span += std::abs(s.out.s[d]) * (s.dims[d] - 1);
  }
  if (y.b->digits != 1 || column < 0 || k < 0) return {};
  const i64 n = s.dims[column], digits = x.b->digits;
  pitch = pitch ? pitch : s.dims[k];
  i64 parts = 1;  // which fill the card, and keep the sums short
  while (s.dims[k] % (32 * parts) == 0 && (s.dims[k] >> 16 > parts || (s.dims[k] >> 11 >= parts && ceilDiv(m, 128) * ceilDiv(n, 128) * parts < 2 * c.sms))) parts *= 2;
  const i64 length = s.dims[k] / parts;
  if ((n | length | pitch | y.s[column] | x.b->n | (i64)x.p | (i64)y.p) % 16 || length > 1 << 16 || m * n >> 31 || volume(s.dims) < 1 << 16) return {};

  Digits job{(Fe *)s.out.p, c.scratch<i32>(digits * parts * m * n), (u32)m, (u32)n, (u32)digits, (u32)parts};
  job.toOut = job.paths.add(walk, s.out), job.add = s.add;
  const Gemm *gemm = Gemm::prepare(c, {m, n, length, pitch, y.s[column], parts, length, length});
  return [=, &c, own = gemm->ownWorkspace(c), scale = s.scale] {
    for (i64 d = 0; d < digits; d++) gemm->run((const i8 *)x.p + d * x.b->n, y.p, (i32 *)job.sums + d * parts * m * n, c.stream, own);
    joinDigits<<<ceilDiv(m * n, THREADS), THREADS, 0, c.stream>>>(job, scale);
  };
}
