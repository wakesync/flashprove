// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction sum on a part, read from its codes: the scores' value, a gate's sum or any distance.
//
// A thread has a *column*, which is an index of the dims that the output keeps, and goes through the *rows*, which are
// those of the others. Rows that the output's list sends to one place form a *group*. Most entries are short integers
// over 2^POINT, and the others are reduced one by one.
#define MOD_Q
#include "folds.h"
#include "parts.cuh"

namespace exact {
using ::operator+, ::operator*;
namespace {

struct Job {
  Part part;
  Paths paths;
  Path xRow, weightRow, groupOf, xColumn, weightColumn, outColumn;
  const Fe *weights;
  Fe *out;
  i64 outStride, groupStride;
  u32 start, columns, listed, plain;  // there are so many plain rows for each entry of the list
  bool add, skips;  // whether a column that starts in the frame's padding is all 0
  int2 *rows, *groups;  // a row's entry and weight; a group's first row and end
  u32 *firsts;
#ifdef HYBRID
  int most;  // Groups may be cut into *segments* of so many rows,
  int2 *segments, *cuts;  // of which a group has a first and an end.
  Fe *partial;
#endif
};

// One block gives each group its rows, in any order, and each entry of the list its first.
__global__ void __launch_bounds__(1024) rankRows(const Job job, u32 groups) {
  __shared__ int taken;
  auto forAll = [](u32 n, auto visit) {
    for (u32 i = threadIdx.x; i < n; i += 1024) visit(i);
    __syncthreads();
  };
  auto append = [&](u32 i) { job.firsts[i] = atomicAdd(&job.groups[job.paths.follow(job.groupOf, i)].y, job.plain); };
  taken = 0, forAll(groups, [&](u32 i) { job.groups[i].y = 0; }), forAll(job.listed, append);
  forAll(groups, [&](u32 i) {
    if (const int rows = __ldcg(&job.groups[i].y)) job.groups[i].x = job.groups[i].y = atomicAdd(&taken, rows);
  });
  forAll(job.listed, append);
}

#ifdef HYBRID
// The same with segments, in two steps. An entry's first then counts from its group's.
__global__ void __launch_bounds__(256) countRows(const Job job) {
  if (const u32 i = blockIdx.x * 256 + threadIdx.x; i < job.listed) job.firsts[i] = atomicAdd(&job.groups[job.paths.follow(job.groupOf, i)].y, job.plain);
}

__global__ void __launch_bounds__(256) placeGroups(const Job job, u32 groups) {
  const u32 i = blockIdx.x * 256 + threadIdx.x;
  if (i >= groups) return;
  const int rows = job.groups[i].y, first = job.groups[i].x = atomicAdd(&job.groups[groups].x, rows), count = ceilDiv(rows, job.most), at = atomicAdd(&job.groups[groups].y, count);
  job.cuts[i] = {at, at + count};
  for (int k = 0; k < count; k++) job.segments[at + k] = {first + k * job.most, first + min((k + 1) * job.most, rows)};
}

__global__ void __launch_bounds__(256) joinSegments(const Job job, u32 outputs) {
  const u32 i = blockIdx.x * 256 + threadIdx.x, n = job.columns * outputs;
  const int2 cut = job.cuts[blockIdx.y];
  if (i >= n || cut.x == cut.y) return;
  Fe *out = job.out + job.paths.follow(job.outColumn, i / outputs) + blockIdx.y * job.groupStride + i % outputs * job.outStride, sum = job.add ? *out : 0;
#pragma unroll 4
  for (i64 k = cut.x; k < cut.y; k++) sum += job.partial[k * n + i];
  *out = sum;
}
#endif

__global__ void __launch_bounds__(256) sortRows(const Job job) {
  if (const u32 row = blockIdx.x * 256 + threadIdx.x; row < job.listed * job.plain)
    job.rows[job.firsts[row / job.plain] IF_HYBRID(+(job.most ? job.groups[job.paths.follow(job.groupOf, row / job.plain)].x : 0)) + row % job.plain] = make_int2(job.paths.follow(job.xRow, row), job.paths.follow(job.weightRow, row));
}

// V neighbours, which stay packed until they are used.
template <class T, int V> struct Packed {
  static constexpr int PER = std::min<int>(4 / sizeof(T), V);
  Run<std::conditional_t<sizeof(T) * V < 4, u16, u32>, V / PER> run = {};

  DEVICE void load(const T *from) { run = *(const decltype(run) *)from; }
  DEVICE u32 operator[](int v) const { return T(run.at[v / PER] >> 8 * sizeof(T) * (v % PER)); }
};

template <int N> struct Scores {
  static constexpr int V = N, POINT = 63;
  Packed<u8, V> keys;
  Packed<u16, V> cells;

  struct Total {
    WordAcc low, high;

    DEVICE void add(Fe weight, Fe x) { low.add(weight, x.lo), high.add(weight, x.lo >> 32); }
    DEVICE Fe value() const { return mulAdd(high.value(), Fe(1ull << 32), low.value()); }
  };

  DEVICE void load(const AnyCodes &codes, u32 i) { keys.load(codes.keys + i), cells.load(codes.cells + i); }
  DEVICE bool fits(const Site &, int v, Fe &x) const {
    constexpr u32 KEYS = POINT - 11;
    const u64 size = __ldg(curves().expSizes + (cells[v] >> 1 & 255));
    asm("shr.u64 %0, %1, %2;" : "=l"(x.lo) : "l"(size << (KEYS - 1)), "r"(keys[v]));  // 0 from 64 on
    return keys[v] - KEYS >= EXP_DEAD - KEYS;
  }
  static DEVICE Fe residue(const Part &part, u32 i) { return residueOf(valueOf(EXP, {part.codes.keys[i], part.codes.cells[i]})); }
};

// With the boundaries of such cells.
template <int N, Kind KIND> struct Distances {
  static constexpr int V = N, POINT = 112;
  Packed<u32, V> words[4];
  Packed<u8, V> levels, keys;
  Packed<u16, V> cells;
  using Total = Acc;

  DEVICE void load(const AnyCodes &codes, u32 i) {
    UNROLL for (int l = 0; l < 4; l++) {
      if (l + codes.site.words >= 4) words[l].load(codes.words + (l + codes.site.words - 4) * codes.n + i);
    }
    levels.load(codes.levels + i);
    if (KIND != SIGN) keys.load(codes.keys + i), cells.load(codes.cells + i);
  }
  DEVICE bool fits(const Site &site, int v, Fe &x) const {
    const Words<4> scaled = {{words[0][v], words[1][v], words[2][v], words[3][v]}};
    const int by = min(118 - POINT + site.first + 4 * int(levels[v]), 128);
    bool fitting = scaled.w[3] < BOXED & by > 2 & by <= scaled.lowest();
    Words<4> y = scaled >> by;
    if (KIND != SIGN) {
      const Numbers n(KIND, Cell::of(KIND, keys[v], cells[v]));
      const u32 up = unitOf(KIND) + 4 * n.level + POINT;
      y = y + (wordsOf<4>(n.edge) << up), y.w[3] += n.line << (lineUnitOf(GATE) + POINT - 96), fitting &= up < 112 | !n.edge;
    }
    x = fromSigned(wide({(u64)y.w[1] << 32 | y.w[0], (u64)y.w[3] << 32 | y.w[2]}));
    return fitting;
  }
  static DEVICE Fe residue(const Part &part, u32 i) { return residueOf({KIND != SIGN ? Part::SUM : Part::DISTANCE, part.codes}, i); }
};

template <int N> struct Stores : Scores<N> {
  static constexpr int POINT = 78;
  using Total = Acc;

  DEVICE bool fits(const Site &, int v, Fe &x) const {
    const Numbers n(STORE, Cell::of(STORE, this->keys[v], this->cells[v]));
    const u32 up = unitOf(STORE) + 4 * n.level + POINT;
    x = fromSigned((i128)n.size << up % 128);
    return up < 112 | !n.size;
  }
  static DEVICE Fe residue(const Part &part, u32 i) { return residueOf(valueOf(STORE, Cell::of(STORE, part.codes.keys[i], part.codes.cells[i]))); }
};

#ifdef HYBRID
// All keys fit but the last.
template <int N> struct Squares : Scores<N> {
  static constexpr int POINT = 2 - 2 * unitOf(SQUARE);

  DEVICE bool fits(const Site &, int v, Fe &x) const {
    const u32 root = rootOf(this->cells[v]), up = this->keys[v];
    x.lo = u64(root * root) << 8 * up;
    return up < 6;
  }
  static DEVICE Fe residue(const Part &part, u32 i) { return residueOf(valueOf(SQUARE, part.codes.cell(i))); }
};

// A gate's value, from 2^-55 to 2^8.
template <int N> struct Gates : Scores<N> {
  static constexpr int POINT = 55;

  struct Total : Scores<N>::Total {
    DEVICE void add(Fe weight, Fe x) { Scores<N>::Total::add(x.hi ? -weight : weight, x); }
  };

  DEVICE bool fits(const Site &, int v, Fe &x) const {
    const Number<2> value = valueOf(GATE, Cell::of(GATE, this->keys[v], this->cells[v]));
    const u64 size = llabs((i64)value.m.w[1] << 32 | value.m.w[0]);
    const u32 up = value.e + POINT;
    x = {size << up % 64, value.fill()};
    return up < __clzll(size) | !size;
  }
  static DEVICE Fe residue(const Part &part, u32 i) { return residueOf(valueOf(GATE, part.codes.cell(i))); }
};
#endif

// A thread reads V neighbours from each of so many rows at a time. They have V outputs if they are KEPT, and else V weights.
// If CUT, a block has a segment.
template <class Entries, bool KEPT, int ROWS> __global__ void __launch_bounds__(128, 4) sumPart(const Job job) {
  IF_HYBRID(constexpr bool CUT = KEPT && std::is_same_v<Entries, Squares<Entries::V>>;)
  constexpr int V = Entries::V, OUTPUTS = KEPT ? V : 1;
  __shared__ Fe others[OUTPUTS][128];
  const u32 column = blockIdx.x * 128 + threadIdx.x;
  const int2 group = IF_HYBRID(CUT ? job.segments[blockIdx.y] :) job.groups[blockIdx.y];
  if (column >= job.columns || !group.y) return;
  const u32 own = job.start + job.paths.follow(job.xColumn, column), start = job.skips ? job.part.codes.source(own) : own;
  const Fe *weights = job.weights + job.paths.follow(job.weightColumn, column);
  typename Entries::Total totals[OUTPUTS];
  UNROLL for (int v = 0; v < OUTPUTS; v++) others[v][threadIdx.x] = 0;

  const bool padded = job.skips && start % job.part.codes.row >= job.part.codes.live;
#pragma unroll 1
  for (int first = padded && job.part.codes.site.kind != EXP ? group.y : group.x; first < group.y; first += ROWS) {
#ifdef HYBRID
    Run<int2, ROWS> rows;
    if (!CUT) rows = *(const Run<int2, ROWS> *)(job.rows + first);
    UNROLL for (int r = 0; r < ROWS * CUT; r++) rows.at[r] = job.rows[min(first + r, group.y - 1)];
#else
    const auto rows = *(const Run<int2, ROWS> *)(job.rows + first);
#endif
    Entries entries[ROWS];
    u32 unusual = 0;
    UNROLL for (int r = 0; r < ROWS; r++) entries[r].load(job.part.codes, start + rows.at[r].x);
    UNROLL for (int i = 0; i < ROWS * V; i++) {
      Fe x(0);
      if (!entries[i / V].fits(job.part.codes.site, i % V, x)) x = 0, unusual |= 1u << i;
      IF_HYBRID(if (CUT && first + i / V >= group.y) x = 0, unusual &= ~(1u << i);)
      totals[i % OUTPUTS].add((weights + rows.at[i / V].y)[i % V / OUTPUTS], x);
    }
    for (; __builtin_expect(unusual != 0, 0); unusual &= unusual - 1) {
      const u32 i = __ffs(unusual) - 1;
      const int2 row = job.rows[first + i / V];
      others[i % OUTPUTS][threadIdx.x] += (weights + row.y)[i % V / OUTPUTS] * Entries::residue(job.part, start + row.x + i % V);
    }
  }

  Fe *out = job.out + job.paths.follow(job.outColumn, column) + blockIdx.y * job.groupStride;
  Fe scale = twoTo(-Entries::POINT);
  if (job.part.codes.span) scale *= job.part.codes.factor(start);
  UNROLL for (int v = 0; v < OUTPUTS; v++, out += job.outStride) {
    Fe sum = mulAdd(totals[v].value(), scale, others[v][threadIdx.x]);
    IF_HYBRID(if (CUT) job.partial[(i64(blockIdx.y) * job.columns + column) * V + v] = sum; else)
    *out = sum + (job.add ? *out : 0);
  }
}

struct Kernel {
  void (*run)(Job);
  int neighbours;
};

template <class Entries, bool KEPT, int ROWS> Kernel kernelFor(i64 summed) {
  return {summed / (KEPT ? 1 : Entries::V) % ROWS ? sumPart<Entries, KEPT, 1> : sumPart<Entries, KEPT, ROWS>, Entries::V};
}

}  // namespace

SUM_PATH(part) {
  const auto x = std::ranges::find_if(s.in, &View::form);
  auto part = x == s.in.end() || s.dims.empty() ? std::nullopt : Part::of(c, *x);
  if (!part) return {};
  Fold f{s, *x};
  f.in.erase(f.in.begin() + (x - s.in.begin()));
  const int run = memoryOrder(f.dims, f.x)[0];
  const auto plain = f.others(f.x, [&](int d) { return !has(f.out, d); }), listed = f.others(f.x, [&](int d) { return listHas(f.out, d); });
  const auto columns = f.others(f.x, [&](int d) { return f.out.stride(d); });
  auto steered = [&](const View &v) { return listHas(v, run) || std::ranges::any_of(columns, [&](int d) { return listHas(v, d); }); };

  const bool kept = has(f.out, run);
  const Site &site = part->codes.site;
  auto choose = kept ? kernelFor<Distances<2, SIGN>, true, 4> : kernelFor<Distances<8, SIGN>, false, 1>;
  if (part->which == Part::VALUE && site.kind == EXP) choose = kept ? kernelFor<Scores<2>, true, 8> : kernelFor<Scores<32>, false, 1>;
  else if (part->which == Part::VALUE && site.kind == STORE && kept) choose = kernelFor<Stores<2>, true, 4>;
  else if (part->which == Part::SUM && site.kind == GATE) choose = kept ? kernelFor<Distances<2, GATE>, true, 1> : kernelFor<Distances<8, GATE>, false, 1>;
  else if (part->which == Part::SUM && site.kind == STORE && !kept) choose = kernelFor<Distances<8, STORE>, false, 1>;
#ifdef HYBRID
  else if (part->which == Part::VALUE && site.kind == GATE) choose = kept ? kernelFor<Gates<2>, true, 4> : kernelFor<Gates<16>, false, 1>;
  else if (part->which == Part::VALUE && site.kind == SQUARE) choose = kept ? +[](i64) { return Kernel{sumPart<Squares<4>, true, 4>, 4}; } : kernelFor<Squares<32>, false, 1>;
#endif
  else if (part->which != Part::DISTANCE) return {};
  const bool square = IF_HYBRID(site.kind == SQUARE ||) false, cut = kept && square && part->which == Part::VALUE;
  const auto [kernel, V] = choose(f.size(plain));

  i64 places = f.dims[run] | f.x.o | f.x.c, span = 1;
  for (int d : plain + listed + columns) places |= d == run ? 0 : f.x.stride(d);
  for (int d : f.others(f.out, [&](int d) { return f.out.stride(d); })) {
    if (f.out.stride(d) < span) return {};
    span += f.out.stride(d) * (f.dims[d] - 1);
  }
  const i64 groups = !f.out.l ? 1 : f.out.ls < span ? 0 : ceilDiv(f.out.b->n - f.out.o, f.out.ls);
  if (places % V || f.x.stride(run) != 1 || f.x.l || steered(f.out) || groups < 1 || (groups | f.size(listed) * !cut) >> 16 || part->codes.highs) return {};

  // The factors of bare sums count among the weights, unless a column has just one.
  const i64 token = part->codes.span;
  auto leaves = [&](int d) { return f.x.s[d] && token % (f.x.s[d] * f.dims[d]); };
  if (token && (f.x.o | f.x.c)) return {};
  if (std::ranges::any_of(plain + listed, leaves)) {
    if (std::ranges::any_of(plain + listed + columns, [&](int d) { return leaves(d) && f.x.s[d] % token; })) return {};
    for (i64 &stride : f.in.emplace_back(fieldView(part->codes.factors, f.x.s)).s) stride /= token;
    part->codes.span = 0;
  }

  // The other operands are multiplied first.
  View weights = f.in.size() == 1 ? f.in[0] : f.x;
  Step multiply;
  if (weights.b->kind != Buffer::Field || weights.form || steered(weights) || weights.stride(run) != !kept || f.scale != Fe(1)) {
    if (kept && f.weighted(run)) return {};
    Sum product{f.dims, fieldView(nullptr, Dims(f.dims.size())), f.in, f.scale};
    i64 n = 1;
    for (int d : memoryOrder(f.dims, f.x)) {
      if (f.weighted(d) || (d == run && !kept)) product.out.s[d] = std::exchange(n, n * f.dims[d]);
      else product.dims[d] = 1;
    }
    product.out.p = c.scratch<Fe>(n), weights = product.out, multiply = prepareSum(c, product);
  }

  Job job{*part};
  job.outStride = f.out.s[run], f.dims[run] /= V;
  for (View *v : {&f.x, &weights, &f.out}) v->s[run] *= V;
  const i64 row = part->codes.row, live = part->codes.live;
  job.skips = volume(s.dims) == part->codes.n && extent(s.dims, f.x) == part->codes.n;
  auto endsRow = [&](int d) { return f.x.s[d] * s.dims[d] == row && square; };  // The row of a live pick is whole.
  for (int d : listed) job.skips &= f.x.s[d] % row == 0 || (endsRow(d) && f.add);
  for (int d : plain) {
    const i64 stride = f.x.s[d], reach = stride * f.dims[d];
    job.skips &= reach && (stride % row == 0 || 128 % reach == 0 || (reach < row && row % reach == 0 && square) || (reach == row && site.kind != EXP && part->codes.live % (4 * stride) == 0));
    if (job.skips && reach == row) f.dims[d] = std::min(f.dims[d], 4 * ceilDiv(std::max(part->codes.live, 1u), 4 * stride));
  }
  for (int d : listed) f.dims[d] = job.skips && endsRow(d) ? std::max<i64>(ceilDiv(live, f.x.s[d]), 1) : f.dims[d];
  if (!job.skips) part->codes.readsAllPadding(c);
  auto byColumn = [&](const View &v) { return job.paths.add({f.dims, columns}, listView(nullptr, v.s)); };
  job.xRow = job.paths.add({f.dims, plain + listed}, f.x), job.weightRow = job.paths.add({f.dims, plain + listed}, weights);
  job.xColumn = byColumn(f.x), job.weightColumn = byColumn(weights), job.outColumn = byColumn(f.out);
  job.groupStride = std::exchange(f.out.ls, 1), job.groupOf = job.paths.add({f.dims, listed}, f.out);
  job.weights = (const Fe *)weights.p, job.out = (Fe *)f.out.p, job.add = f.add, job.start = f.x.o + f.x.c * c.id;
  job.columns = f.size(columns), job.listed = f.size(listed), job.plain = f.size(plain);
  job.rows = c.scratch<int2>(f.size(plain + listed)), job.groups = c.scratch<int2>(groups + cut), job.firsts = c.scratch<u32>(job.listed);
#ifdef HYBRID
  if (const i64 rows = f.size(plain + listed); cut) {
    const i64 segments = groups + rows / (job.most = std::max<i64>(rows * job.columns >> 19, c.toy() ? 6 : 64));
    job.segments = c.scratch<int2>(segments), job.cuts = c.scratch<int2>(groups), job.partial = c.scratch<Fe>(segments * job.columns * V);
    REQUIRE(segments < 1 << 16);
    return [=, &c] {
      if (multiply) multiply();
      CUDA(cudaMemsetAsync(job.segments, 0, sizeof(int2) * segments, c.stream));
      CUDA(cudaMemsetAsync(job.groups, 0, sizeof(int2) * (groups + 1), c.stream));
      countRows<<<ceilDiv(job.listed, 256), 256, 0, c.stream>>>(job), placeGroups<<<ceilDiv(groups, 256), 256, 0, c.stream>>>(job, groups);
      sortRows<<<ceilDiv(rows, 256), 256, 0, c.stream>>>(job);
      kernel<<<dim3(ceilDiv(job.columns, 128), segments), 128, 0, c.stream>>>(job);
      joinSegments<<<dim3(ceilDiv(job.columns * V, 256), groups), 256, 0, c.stream>>>(job, V);
    };
  }
#endif
  return [=, &c] {
    if (multiply) multiply();
    rankRows<<<1, 1024, 0, c.stream>>>(job, groups);
    sortRows<<<ceilDiv(job.listed * job.plain, 256), 256, 0, c.stream>>>(job);
    kernel<<<dim3(ceilDiv(job.columns, 128), groups), 128, 0, c.stream>>>(job);
  };
}

}  // namespace exact
