// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Long rows of bfloat16 numbers as limbs: their two folds, and their values at some points (spec/MACHINE.md, section 14).
//
// Rows are cut into *tiles*. A *comb* is some tiles so far apart that a row's padding mostly takes all or none, and a
// *line* is a row's part of a comb. One kernel goes down a tile's rows, folds them, and writes each number's three
// digits in the window. A product of byte matrices then evaluates all lines at all points, as in columns.cu.
#define CUTE_SM90_EXTENDED_MMA_SHAPES_ENABLED
#include <numeric>

#include "../functions/ints/contract.cuh"
#include "limbs.cuh"

namespace {

constexpr u32 TILE = 1024, TEETH = 16, LINE = TEETH * TILE, MOST_ROWS = 512;
constexpr u32 COPIES = 16;  // of a total that many blocks add to

// The folds' other limbs lie in managed memory, which takes room only where it is touched.
struct Rest {
  u32 *touched;  // a bit for each (limb, column)
  Fe (*folds)[2];
  u32 quarter;

  static Rest of(Card &c, const Json &j) {
    const Json &where = j["rest"];
    Rest &rest = c.state<std::map<std::string, Rest>>()[c.buffer(where).name];
    rest.touched = c.at<u32>(where), rest.quarter = 8 * c.buffer(where).n / LIMBS;
    if (!rest.folds) CUDA(cudaMallocManaged(&rest.folds, sizeof *folds * LIMBS * rest.quarter));
    return rest;
  }

  __device__ __forceinline__ Fe *touch(u32 i) const {
    if (~atomicOr(touched + i / 32, 1u << i % 32) >> i % 32 & 1) folds[i][0] = folds[i][1] = {};
    return folds[i];
  }
};

// A block takes 32 words of one limb.
__global__ void __launch_bounds__(1024) restByWord(const Rest rest, u32 width, const Fe *w, Fe *out) {
  __shared__ Fe totals[32][32];
  const u32 lane = threadIdx.x % 32, warp = threadIdx.x / 32, places = rest.quarter / width, first = blockIdx.y * rest.quarter + 32 * blockIdx.x;
  Fe total{};
  for (u32 start = 32 * warp; start < places; start += 1024) {
    const u32 bits = start + lane < places ? rest.touched[(first + (start + lane) * width) / 32] : 0;
    for (u32 left = __ballot_sync(~0u, bits); left; left &= left - 1)
      if (const u32 place = start + __ffs(left) - 1, i = first + place * width + lane; rest.touched[i / 32] >> lane & 1)
        total += mulAdd(w[place], rest.folds[i][0], w[places + place] * rest.folds[i][1]);
  }
  totals[warp][lane] = total;
  __syncthreads();
  out[blockIdx.y * width + 32 * blockIdx.x + warp] = warpSum(totals[lane][warp]);
}

// A warp takes a place of one fold.
__global__ void restByPlace(const Rest rest, u32 width, const Fe *w, Fe *out) {
  Fe total{};
  for (u32 word = 32 * threadIdx.x; word < LIMBS * width; word += 1024)
    for (u32 i = word / width * rest.quarter + blockIdx.x * width + word % width, left = rest.touched[i / 32]; left; left &= left - 1)
      total = mulAdd(w[word + __ffs(left) - 1], rest.folds[i + __ffs(left) - 1][threadIdx.y], total);
  out[threadIdx.y * gridDim.x + blockIdx.x] = warpSum(total);
}

__global__ void restByEntry(const Rest rest, Fe *out) {
  const u32 i = blockIdx.x * 128 + threadIdx.x;
  out[blockIdx.y * LIMBS * rest.quarter + i] = rest.touched[i / 32] >> i % 32 & 1 ? rest.folds[i][blockIdx.y] : Fe{};
}

struct RowShape {
  u32 len, first;  // its first tile in its part
  Alive tiles;

  bool operator==(const RowShape &) const = default;
  HD bool has(u32 column) const { return column < len && tiles.has(first + column / TILE); }
};

struct alignas(16) Comb {
  u32 tile, first, count;  // its first tile; its lines
};
struct alignas(8) Line {
  u32 tile, row;
};

// The lines that aren't all padding.
struct Cut {
  std::vector<RowShape> shapes;
  std::vector<Comb> combs;
  std::vector<Line> lines;
  u32 gap = 1, tiles = 0;

  Cut(const std::vector<RowShape> &shapes) : shapes(shapes) {
    for (const RowShape &s : shapes) {
      if (const u64 common = std::lcm<u64>(gap, s.tiles.room[0]); common <= 128) gap = common;
      tiles = std::max<u32>(tiles, ceilDiv(s.len, TILE));
    }
    tiles = roundUp(tiles, gap * TEETH);
    for (u32 i = 0; i < tiles / TEETH; i++) {
      const u32 tile = i / gap * gap * TEETH + i % gap, first = lines.size();
      for (u32 row = 0, k; row < shapes.size(); row++) {
        for (k = 0; k < TEETH && !shapes[row].has((tile + k * gap) * TILE);) k++;
        if (k < TEETH) lines.push_back({tile, row});
      }
      if (lines.size() > first) combs.push_back({tile, first, u32(lines.size() - first)});
    }
  }
};

struct Job {
  const u16 *const *x, *zeros;
  const RowShape *shapes;
  const Comb *combs;
  const Line *lines;
  u32 rows, allRows, gap, t;
  Window *window;
  u32 *found;  // for each warp and eight lines, what any lane has sifted out; null if all numbers count as unusual

  const Fe *w;
  Fe *folds;
  Rest rest;
  int4 *weights;  // on (row, fold)

  Fe *near, *far;  // the points' powers, on (limb, entry of a tile, point) and on (tile, point)
  i64 *values;     // on (row, copy, 32 bits, point)

  // A grid is on (half of a tile, comb).
  __device__ u32 column(Comb comb) const { return (comb.tile + blockIdx.x / 2 * gap) * TILE + blockIdx.x % 2 * 512 + 4 * threadIdx.x; }
  __device__ u32 *foundAt(u32 column) const { return found + column / 128 * ceilDiv(rows, 8); }

  __device__ __forceinline__ void addValue(Line line, u32 point, Fe value) const {
    const u128 moved = wide(value * far[line.tile * t + point]);
#pragma unroll
    for (int k = 0; k < 4; k++) addTo(values[(4 * (COPIES * line.row + blockIdx.x % COPIES) + k) * t + point], u32(moved >> 32 * k));
  }
};

__global__ void startRows(const Job job, u64 lines) {
  const Window window = *job.window = Window::of([&](u64 random, int k) {
    const auto [tile, row] = job.lines[__umul64hi(random, lines)];
    return job.shapes[row].has(tile * TILE) ? job.x[row][tile * TILE + 4 * threadIdx.x + k] : 0;
  }, 3, true);
  for (u32 i = threadIdx.x; job.folds && i < 2 * job.rows; i += 256) job.weights[i] = signedWords(job.w[i % 2 * job.allRows + i / 2] * window.unit());
}

// out on (the grid's y, i, point) is the point to the power of y x jump + i x step.
__global__ void listPowers(Fe *out, const Fe *points, u32 t, u32 step, u32 jump) {
  for (u32 q = threadIdx.x; q < t; q += blockDim.x) {
    const Fe next = power(points[q], step);
    Fe y = power(next, 16 * blockIdx.x) * power(points[q], blockIdx.y * jump);
    for (u32 i = 0; i < 16; i++, y *= next) out[(16 * (blockIdx.y * gridDim.x + blockIdx.x) + i) * t + q] = y;
  }
}

// On (point, digit, entry of a line), with the digits in the order that gives a thread of the product the sums of one word.
__global__ void spellPowers(i8 *out, const Job job) {
  const u32 i = blockIdx.x * 256 + threadIdx.x, q = blockIdx.y;
  const u128 digits = signedDigits(job.near[(USUAL_LIMB * TILE + i % TILE) * job.t + q] * job.far[i / TILE * job.gap * job.t + q] * job.window->unit());
#pragma unroll
  for (int k = 0; k < 16; k++) out[(16 * q + k / 4 * 2 + k / 2 % 2 * 8 + k % 2) * LINE + i] = digits >> 8 * k;
}

struct Slab {
  u32 firstComb, combs, firstLine, lines;
};

// Without a branch.
__device__ __forceinline__ void storeIf(bool wanted, u32 *to, u32 x) {
  asm volatile("{ .reg .pred p; setp.ne.u32 p, %0, 0; @p st.global.u32 [%1], %2; }" ::"r"(u32(wanted)), "l"(to), "r"(x));
}

// digits is on (digit, line of the slab, entry).
template <bool FOLD, bool SPELL> __global__ void __launch_bounds__(128, 4) readRows(const Job job, const Slab slab, u32 *digits) {
  __shared__ int4 weights[MOST_ROWS + 16][2];
  __shared__ const u16 *places[MOST_ROWS + 16];
  const Comb comb = job.combs[slab.firstComb + blockIdx.y];
  const Window window = *job.window;
  const u32 column = job.column(comb), plane = slab.lines * (LINE / 4);
  for (u32 i = threadIdx.x; i < comb.count + 16; i += 128) {
    const u32 row = job.lines[comb.first + min(i, comb.count - 1)].row;
    if (FOLD) weights[i][0] = job.weights[2 * row], weights[i][1] = job.weights[2 * row + 1];
    places[i] = i < comb.count && job.shapes[row].has(column) ? job.x[row] + column / 512 * 512 : job.zeros;
  }
  __syncthreads();
  digits += (comb.first - slab.firstLine) * (LINE / 4) + blockIdx.x * 128 + threadIdx.x;
  SteppedSums sums[2][4];
  goDown<4>(comb.count, [&](u32 line) { return places[line] + (threadIdx.x / 32 * 128 + threadIdx.x % 16 * 8); }, [&](u32 first, u32 (&words)[16]) {
    job.foundAt(column)[first / 8] = __reduce_or_sync(~0u, window.sift(words));
#pragma unroll
    for (int r = 0; r < 8; r++, digits += LINE / 4) {
      u32 x[4];
#pragma unroll
      for (int k = 0; k < 4; k++) {
        x[k] = window.integer(words[2 * r + k / 2], k);
        if (FOLD) sums[0][k].add(x[k], weights[first + r][0]), sums[1][k].add(x[k], weights[first + r][1]);
      }
#pragma unroll
      for (int d = 0; d < 3; d++) {
        auto pair = [&](int k) { return __byte_perm(x[k] + 0x8080, x[k + 1] + 0x8080, d < 2 ? 0x5140 : 0x62); };
        if (SPELL) storeIf(first + r < comb.count, digits + d * plane, __byte_perm(pair(0), pair(2), d == 1 ? 0x7632 : 0x5410) ^ (d < 2 ? 0x80808080 : 0));
      }
    }
  });
  if (column >= job.rest.quarter) return;
#pragma unroll
  for (int fold = 0; fold < 2 * FOLD; fold++) {
    Fe *to = job.folds + fold * job.rest.quarter + column, old[4] = {to[0], to[1], to[2], to[3]};
#pragma unroll
    for (int k = 0; k < 4; k++) to[k] = old[k] + sums[fold][k].value();
  }
}

// A thread has the same columns as above. For the values, a warp's lanes take different points.
__global__ void __launch_bounds__(128, 8) addUnusual(const Job job) {
  __shared__ Fe limbs[4][32];
  __shared__ u32 places[4][32];
  const Comb comb = job.combs[blockIdx.y];
  const u32 lane = threadIdx.x % 32, warp = threadIdx.x / 32, left = job.column(comb);
  for (u32 first = 0; first < comb.count; first += 8)
    for (u32 found = job.found ? job.foundAt(left)[first / 8] : ~0u; found; found &= found - 1) {
      const u32 line = first + Window::firstOf(found) / 4, column = left + Window::firstOf(found) % 4;
      if (line >= comb.count) continue;
      const u32 row = job.lines[comb.first + line].row, there = job.shapes[row].has(column);
      u32 word[2] = {there ? job.x[row][column] : 0u, 0};
      const Limb limb(word[0]);
      const Fe value = fromSigned(limb.value);
      const u32 lanes = __ballot_sync(~0u, job.found ? job.window->sift(word) : there);
      limbs[warp][lane] = value, places[warp][lane] = (limb.number * TILE + column % TILE) * job.t;
      __syncwarp();
      for (u32 q = lane; q < job.t; q += 32) {
        Acc total;
        for (u32 some = lanes, k; k = __ffs(some) - 1, some; some &= some - 1) total.add(limbs[warp][k], job.near[places[warp][k] + q]);
        job.addValue({column / TILE, row}, q, total.value());
      }
      if (job.folds && lanes >> lane & 1) {
        Fe *to = limb.number == USUAL_LIMB ? job.folds + column : job.rest.touch(limb.number * job.rest.quarter + column);
        *to = mulAdd(job.w[row], value, *to);
        Fe *other = to + (limb.number == USUAL_LIMB ? job.rest.quarter : 1);
        *other = mulAdd(job.w[job.allRows + row], value, *other);
      }
      __syncwarp();
    }
}

// A tile has so many points.
template <int POINTS> struct Evaluation {
  using Shape = cute::tuple<int, int, int, int>;
  using Tile = cute::tuple<cute::_256, cute::Int<16 * POINTS>, cute::_64>;
  using Cluster = cute::tuple<cute::_2, cute::_1, cute::_1>;
  using StrideA = cute::tuple<i64, cute::_1, i64>;
  using StrideB = StrideA;
  using SwizzleA = cute::GMMA::Layout_K_SW64_Atom<i8>;
  using Schedule = cutlass::gemm::KernelTmaWarpSpecializedCooperative;
  using Order = void;

  Fe *out;  // on (digit and line, point)
  int rows, t;

  template <class S, class T> __device__ __forceinline__ void operator()(const S &sums, T tile, int thread) const {
    const int row = 256 * cute::get<0>(tile) + thread / 2 % 2 * 128 + thread / 32 * 16 + thread % 2 * 8 + thread % 32 / 4;
#pragma unroll
    for (int v = 0; v < POINTS; v++) {
      SteppedSums total;
      auto &w = total.word;
#pragma unroll
      for (int k = 0; k < 4; k++) {
        const int i = 8 * (k / 2 * POINTS + v) + k % 2 * 2;
        w[k] = ofBytes(sums(i), sums(i + 1), sums(i + 4), sums(i + 5));
      }
      trade(w[0], w[1], 1), trade(w[2], w[3], 1), trade(w[0], w[2], 2), trade(w[1], w[3], 2);
      if (const int q = POINTS * cute::get<1>(tile) + v; row < rows && q < t) out[row * t + q] = total.value();
    }
  }
};

template <int POINTS> Step prepareProduct(Card &c, Fe *sums, int rows, int t, const i8 *digits, const i8 *powers) {
  return ints::Contraction<Evaluation<POINTS>>::prepare(c, {sums, rows, t}, {rows, 16 * t, int(LINE), 1}, digits, {LINE, {}, 0}, powers, {LINE, {}, 0},
                                                        {1, cutlass::gemm::kernel::detail::RasterOrderOptions::AlongN});
}

__global__ void addLines(const Job job, const Slab slab, const Fe *sums) {
  if (const u32 i = blockIdx.x * 256 + threadIdx.x, n = slab.lines * job.t; i < n)
    job.addValue(job.lines[slab.firstLine + i / job.t], i % job.t, sums[i] + times256(sums[n + i] + times256(sums[2 * n + i])));
}

__global__ void finishValues(const Job job, Fe *out) {
  for (u32 q = threadIdx.x; q < job.t; q += blockDim.x) {
    SteppedSums total;
#pragma unroll
    for (int k = 0; k < 4 * COPIES; k++) total.word[k % 4] += job.values[(4 * COPIES * blockIdx.x + k) * job.t + q];
    out[blockIdx.x * job.t + q] = total.value();
  }
}

// Takes the usual numbers.
Step prepareSlabs(Card &c, const Job &job, const Cut &cut) {
  if (!job.t) return [=, &c, n = cut.combs.size()] { readRows<true, false><<<dim3(2 * TEETH, n), 128, 0, c.stream>>>(job, {}, nullptr); };
  const i64 tiles = ceilDiv(job.t, 13), points = ceilDiv(job.t, tiles);
  const u32 most = std::min<u32>(cut.lines.size(), ceilDiv(tiles, 2) * c.sms / 2 / tiles * 512 / 3);  // whole waves of the product's tiles
  i8 *powers = c.scratch<i8>(16 * job.t * LINE), *digits = c.scratch<i8>(3 * most * LINE);
  Fe *sums = c.scratch<Fe>(3 * most * job.t);
  std::vector<Step> steps{[=, &c] { spellPowers<<<dim3(LINE / 256, job.t), 256, 0, c.stream>>>(powers, job); }};
  for (u32 i = 0; i < cut.combs.size();) {
    Slab slab{i, 0, cut.combs[i].first, 0};
    for (; i < cut.combs.size() && slab.lines + cut.combs[i].count <= most; i++) slab.combs++, slab.lines += cut.combs[i].count;
    const int rows = 3 * slab.lines, t = job.t;
    const Step product = (points < 12 ? prepareProduct<11> : points < 13 ? prepareProduct<12> : prepareProduct<13>)(c, sums, rows, t, digits, powers);
    steps.push_back([=, &c] {
      (job.folds ? readRows<true, true> : readRows<false, true>)<<<dim3(2 * TEETH, slab.combs), 128, 0, c.stream>>>(job, slab, (u32 *)digits);
      product();
      addLines<<<ceilDiv(slab.lines * t, 256), 256, 0, c.stream>>>(job, slab, sums);
    });
  }
  return sequence(steps);
}

// The job has its folds already.
Step prepareSomeRows(Card &c, Job job, const std::vector<RowShape> &shapes, bool misfit, const Fe *points, Fe *values) {
  auto &cuts = c.state<std::vector<Cut>>();
  const auto known = std::ranges::find(cuts, shapes, &Cut::shapes);
  const Cut &cut = known == cuts.end() ? cuts.emplace_back(shapes) : *known;
  if (cut.lines.empty()) return [] {};

  const i64 t = job.t;
  job.weights = c.scratch<int4>(2 * shapes.size()), job.zeros = c.constant(std::vector<u16>(TILE)), job.shapes = c.constant(shapes);
  job.combs = c.constant(cut.combs), job.lines = c.constant(cut.lines), job.rows = shapes.size(), job.gap = cut.gap, job.window = c.scratch<Window>(1);
  if (t) job.near = c.scratch<Fe>(LIMBS * TILE * t), job.far = c.scratch<Fe>(cut.tiles * t), job.values = c.scratch<i64>(4 * COPIES * job.rows * t);
  if (!misfit) job.found = c.scratch<u32>(cut.tiles * (TILE / 128) * ceilDiv(job.rows, 8));

  return [=, &c, usual = job.found ? prepareSlabs(c, job, cut) : Step(), tiles = cut.tiles, combs = cut.combs.size(), lines = cut.lines.size()] {
    if (t) {
      CUDA(cudaMemsetAsync(job.values, 0, 4 * COPIES * job.rows * t * sizeof(i64), c.stream));
      listPowers<<<dim3(TILE / 16, LIMBS), 128, 0, c.stream>>>(job.near, points, t, 1, job.rest.quarter);
      listPowers<<<tiles / 16, 128, 0, c.stream>>>(job.far, points, t, TILE, 0);
    }
    if (usual) startRows<<<1, 256, 0, c.stream>>>(job, lines), usual();
    addUnusual<<<dim3(2 * TEETH, combs), 128, 0, c.stream>>>(job);
    if (t) finishValues<<<job.rows, 128, 0, c.stream>>>(job, values);
  };
}

}  // namespace

INSTRUCTION(restsums) {
  const Rest rest = Rest::of(c, j);
  const u32 width = j["width"].num();
  REQUIRE(width % 32 == 0 && rest.quarter % width == 0);
  return [=, &c, by = j["by"].str(), out = c.at<Fe>(j["out"]), w = j.has("w") ? c.at<Fe>(j["w"]) : nullptr] {
    if (by == "word") restByWord<<<dim3(width / 32, LIMBS), 1024, 0, c.stream>>>(rest, width, w, out);
    else if (by == "place") restByPlace<<<rest.quarter / width, dim3(32, 2), 0, c.stream>>>(rest, width, w, out);
    else restByEntry<<<dim3(LIMBS * rest.quarter / 128, 2), 128, 0, c.stream>>>(rest, out);
  };
}

Step prepareLimbRows(Card &c, const Json &j, i64 t, const Fe *points, Fe *values) {
  std::vector<RowShape> shapes;
  std::vector<const u16 *> starts;
  i64 misfit = 0, quarter = j["across"].num() / LIMBS;
  for (const Json &part : j["parts"]) {
    const View x = c.view(part);
    const i64 count = part["rows"].num(), len = part["len"].num();
    REQUIRE(x.b->bf16.is && part["stride"].num() == len && len <= quarter && (len % TILE == 0 || x.b->bytes >= 2 * x.b->n));
    const Alive tiles(c, x, count * len, TILE);
    for (i64 r = 0; r < count; r++) {
      starts.push_back((const u16 *)x.p + r * len);
      shapes.push_back({u32(len), u32(r * len / TILE), len % TILE ? Alive(c, x, 1, 1) : tiles});
    }
    misfit |= len % TILE | (x.o | x.c | quarter) % 8;
  }
  Job job{};
  job.x = c.constant(starts), job.allRows = shapes.size(), job.t = t, job.rest.quarter = quarter;
  if (j.has("rest")) job.w = c.at<Fe>(j["w"]), job.folds = c.at<Fe>(j["out"]), job.rest = Rest::of(c, j);
  std::vector<Step> steps;
  for (u32 row = 0; row < job.allRows; row += MOST_ROWS, job.x += MOST_ROWS, job.w += MOST_ROWS)
    steps.push_back(prepareSomeRows(c, job, {&shapes[row], &shapes[0] + std::min(row + MOST_ROWS, job.allRows)}, misfit, points, values + row * t));
  return sequence(steps);
}
