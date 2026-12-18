// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A Gram matrix counts the common bits of each pair of rows, so it is a product of 0/1 matrices. A block makes one tile
// of its lower triangle. Tiles are as large as registers allow, and both sides
// of the product share one copy of the rows.
#include "grams.h"

#include <cutlass/fast_math.h>

#include "bits.cuh"

namespace {

constexpr int THREADS = 256, DEPTH = 32, STAGES = 4, MAX_ROWS = 384, SHARED = MAX_ROWS * DEPTH * STAGES * sizeof(u32);

// So many rows against the first of them, with the warps that go down, and the price of a place.
struct Shape {
  int rows, columns, down, time;
};
constexpr Shape SHAPES[] = {{128, 128, 2, 190}, {192, 192, 2, 260}, {224, 224, 2, 290}, {256, 256, 2, 350}, {320, 64, 4, 260}, {384, 64, 4, 300}};
constexpr int SHAPE_COUNT = std::size(SHAPES);

// A block takes several spans. The blocks of one tile draw these by ticket, and so advance together.
struct Task {
  const u32 *words;
  u32 *totals, *tickets;
  int shape, rows, R, first, places;
  cutlass::FastDivmod own;
  int gap, stride, jump;  // after each run of its own places, numbers skip the gap and memory the jump
  u32 repeats, at, *begun;  // the last is null unless the strand leads
  bool whole;               // spans, each of which two tickets share, so that it takes as long as its check sums

  __device__ int number(int i) const { return at + first + i + own.div(max(first + i, 0)) * gap; }
  __device__ int place(int i) const { return u32(first + i) * stride + u32(own.div(max(first + i, 0))) * jump; }
};

// In each step of CUTLASS's loop a thread fetches from one place, and this tells it which.
// The next ticket is drawn well ahead, with the loop's barriers in between.
struct Steps {
  static constexpr int IN_SPAN = SPAN / DEPTH;
  const Task *task;
  volatile u32 *next;
  int left, step = 0;
  u32 ticket = 0;
  bool whole = false;

  __device__ void draw() { ticket = atomicAdd(task->tickets, 1); }
  __device__ void show() const {
    *next = ticket * IN_SPAN >> whole;
    if (task->begun) atomicMax(task->begun, task->number((ticket >> whole) * SPAN + SPAN / 2) / SPAN + 1);
  }
  __device__ int operator*() const {
    const int pair = step % 16, at = whole ? step / 32 * 32 + 2 * (pair ^ pair / 2) + step / 16 % 2 : step;  // in the order of sums.cu
    return task->place(at * DEPTH + threadIdx.x / (THREADS / DEPTH));
  }
  __device__ void operator++() {
    if (++step % 4 || !left) return;
    const int done = (step << whole) % IN_SPAN;
    if (done == 8 && threadIdx.x == 0) draw();
    if (done == 24 && threadIdx.x == 0) show();
    if (done == 0) step = *next, left--;
  }
};

template <class Side> struct Picked : Side {
  __device__ auto strides(auto) const { return cute::make_stride(cute::_1{}, cute::_0{}, this->stride); }
};

template <int SHAPE = 0> __device__ __forceinline__ void countTile(const Task &task, int shape, Steps steps) {
  constexpr Shape S = SHAPES[SHAPE];
  constexpr int SIDE = S.rows * DEPTH * STAGES, COLUMNS = S.columns, PATCH = 16 * S.down;
  if constexpr (SHAPE + 1 < SHAPE_COUNT) {
    if (shape > SHAPE) return countTile<SHAPE + 1>(task, shape, steps);
  }
  extern __shared__ __align__(128) u32 shared[];
  Picked<bits::ByPlace<S.rows, u64, THREADS / DEPTH, SIDE>> left{{task.words, task.R, task.rows}};  // staged where the right side looks
  bits::ByPlace<S.rows, u32, 8> right{nullptr, 0, 0};
  auto wanted = [](int m, int n) { return n < COLUMNS && n < m + PATCH; };
  bits::multiply<S.down, 8 / S.down, DEPTH, STAGES>(left, right, task.places, steps, shared - SIDE, wanted, [&](int m, int n, uint2 two) {
    const u64 both = (u64)(two.y * task.repeats) << 32 | two.x * task.repeats;
    asm volatile("red.global.add.u64 [%0], %1;" ::"l"(task.totals + m * MAX_ROWS + n), "l"(both));
  });
}

__global__ void __launch_bounds__(THREADS) countPairs(const Task *tasks) {
  __shared__ Task task;
  __shared__ u32 next;
  Steps steps{&task, &next};
  if (threadIdx.x == 0) task = tasks[blockIdx.x], steps.whole = task.whole, steps.draw(), steps.show();
  __syncthreads();
  steps.whole = task.whole, steps.left = (task.places - 1) / (SPAN >> task.whole), steps.step = next;
  countTile(task, __shfl_sync(~0u, task.shape, 0), steps);  // one shape a warp
  if (blockIdx.x == gridDim.x - 1) cudaGridDependencySynchronize();  // so that the launches end in order
}

__global__ void clearGrams(const Grams::Matrix *matrices) {
  const Grams::Matrix g = matrices[blockIdx.y];
  for (int i = blockIdx.x * blockDim.x + threadIdx.x; i < g.R * MAX_ROWS; i += gridDim.x * blockDim.x) g.totals[i] = 0;
}

__global__ void finishGrams(const Grams::Matrix *matrices) {
  const Grams::Matrix g = matrices[blockIdx.y];
  for (int i = blockIdx.x * blockDim.x + threadIdx.x, R = g.R; i < R * R; i += gridDim.x * blockDim.x)
    g.G[i] = Fe{g.totals[max(i / R, i % R) * MAX_ROWS + min(i / R, i % R)]};
}

Step forAll(Card &c, const std::vector<Grams::Matrix> &matrices, void kernel(const Grams::Matrix *)) {
  return [&c, kernel, n = matrices.size(), list = c.constant(matrices)] {
    if (n) kernel<<<dim3(32, n), 256, 0, c.stream>>>(list);
  };
}

}  // namespace

// Either each token has the same chunks, which then form strands, or the table is one row of long chunks.
void Grams::add(Card &c, const Json &table, i64 firstPlace, const Numbering &numbering, Sources sources) {
  const Buffer &planes = c.buffer(table["planes"]);
  const int R = table["R"].num();
  REQUIRE(R <= MAX_ROWS);
  matrices.push_back({c.at<Fe>(table["G"]), c.scratch<u32>(MAX_ROWS * MAX_ROWS), R});

  const bool byToken = sources.size() && rowsOf(c, planes) > 1;
  if (sources.empty() && rowsOf(c, planes) == 1) sources = alike(c, table["J1"].num(1), planes);
  if (sources.empty()) sources = {0};
  std::vector<u32> repeats(sources.size());
  for (u32 source : sources) repeats[source]++;
  const i64 chunks = sources.size(), each = table["places"].num() / chunks;
  const u32 *words = c.at<u32>(table["planes"]);
  const size_t before = strands.size();
  // A strand follows the places' numbers, unless it would then be short.
  const i64 A = numbering.A, J2 = numbering.J2.n, pitch = numbering.pitch.n, J1 = numbering.count / (J2 * pitch);
  const bool byChunk = J2 > 1 && (byToken || chunks == 1) && J2 % chunks == 0 && (J1 == 1 || A * J2 >= 16 * SPAN);
  for (i64 chunk = 0, end = 1; chunk < chunks; chunk = end++) {
    while (end < chunks && repeats[end] == repeats[chunk]) end++;
    const i64 first = byToken ? chunk : chunk * each, n = (end - chunk) * each, j2 = chunk * J2 / chunks;
    if (!repeats[chunk]) continue;
    for (i64 j1 = 0; byChunk && j1 < J1; j1++)
      strands.push_back({matrices.back(), words + (j1 * A * J2 + j2) * R, A, pitch, n / J1, firstPlace + (j1 * J2 + j2) * pitch, repeats[chunk], J2, 1, true});
    if (byChunk) continue;
    const i64 own = byToken ? end - chunk : A * J2, room = byToken ? chunks : pitch * J2;
    strands.push_back({matrices.back(), words + first * R, own, room, n, firstPlace + first * pitch / A, repeats[chunk], 1, byToken ? room : own});
  }
  std::ranges::max_element(strands.begin() + before, strands.end(), {}, &Strand::places)->leads = true;
}

Grams::Work Grams::count(Card &c, i64 firstSpan, i64 endSpan, u32 *begun) const {
  i64 spans = 0;
  for (const Strand &s : strands) spans += s.places / SPAN;
  const i64 blockTime = std::clamp<i64>(spans, 800, 3000);  // for one place of each span
  u32 *tickets = c.scratch<u32>(9 * strands.size() + 1), used = 0;
  std::multimap<i64, Task> tasks;  // by where they begin
  double time = 0;
  for (const Strand &s : strands) {
    // The strand's spans are cut like the tick's, so the first and the last may be short.
    const i64 lead = s.at % SPAN;
    auto placeAt = [&](i64 span) { return std::clamp<i64>((span - s.at / SPAN) * s.own / s.room * SPAN - lead, 0, s.places); };
    for (i64 place = placeAt(firstSpan), end = placeAt(endSpan), n; place < end; place += n) {
      n = (place + lead) % SPAN || end - place < SPAN ? std::min(SPAN - (place + lead) % SPAN, end - place) : (end - place) / SPAN * SPAN;
      const int first = place + n - roundUp(n, DEPTH);  // the loop leaves out the start of its first step
      for (int row = 0, shape; row < s.R; row += SHAPES[shape].columns, used++) {
        shape = std::ranges::count_if(SHAPES, [&](Shape S) { return S.rows < s.R - row; });
        time += n * SHAPES[shape].time;
        for (i64 done = 0, most = SPAN * std::max<i64>(blockTime / SHAPES[shape].time, 1); done < n; done += most)
          tasks.insert({s.at + (place + done) * s.room / s.own,
                        {s.words + row, s.totals + row * (MAX_ROWS + 1), tickets + used, shape, s.R - row, s.R, first, (int)std::min(most, n - done),
                         (int)s.own, int(s.room - s.own), (int)s.stride, int(s.pitch - s.own * s.stride),
                         s.repeats, (u32)s.at, s.leads ? begun : nullptr, n % SPAN == 0}});
      }
    }
  }
  std::vector<Task> list;
  for (auto &[_, task] : tasks) list.push_back(task);
  CUDA(cudaFuncSetAttribute(countPairs, cudaFuncAttributeMaxDynamicSharedMemorySize, SHARED));
  auto prepare = [=, &c] { CUDA(cudaMemsetAsync(tickets, 0, 4 * used, c.stream)); };
  auto launch = [&c, n = list.size(), list = c.constant(list)] {
    if (n) c.launchEarly(countPairs, n, THREADS, SHARED, list);
  };
  return {prepare, launch, time};
}

Step Grams::clear(Card &c) const { return forAll(c, matrices, clearGrams); }
Step Grams::finish(Card &c) const { return forAll(c, matrices, finishGrams); }
