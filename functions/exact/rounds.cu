// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The first six to ten rounds of the sum-check on products of parts (passes.cuh). All products that begin in the same
// round share their launches, and the host sees only their total.
#define MOD_Q
#include <array>
#include <ranges>

#include "distances.cuh"
#include "product.h"
#include "sum.h"

namespace exact {
namespace {

#ifdef CHAIN
constexpr int FEWEST_ROUNDS = 6, MOST_ROUNDS = 10, MOST_JOBS = 1 << 12;
#else
constexpr int FEWEST_ROUNDS = 6, MOST_ROUNDS = 10, MOST_JOBS = 1 << 10;
#endif

// One launch serves many jobs.
template <class Job> struct Jobs {
  const Job *all;
  const u32 *ofBlock;

  DEVICE u32 block() const { return ofBlock[blockIdx.x] / MOST_JOBS; }
  DEVICE const Job &own() const {
    __shared__ Run<u32, sizeof(Job) / 4> job;
    if (threadIdx.x < sizeof(Job) / 4) job.at[threadIdx.x] = ((const u32 *)(all + ofBlock[blockIdx.x] % MOST_JOBS))[threadIdx.x];
    return __syncthreads(), (const Job &)job;
  }
};

template <class Job> struct Launch {
  std::vector<Job> all;
  std::vector<u32> ofBlock;

  // A twin's blocks take turns with those of the job before it, so that what both read comes from the cache.
  void add(const Job &job, u32 blocks, bool twin = false) {
    REQUIRE(all.size() < MOST_JOBS);
#ifdef CHAIN
    REQUIRE(blocks <= ~0u / MOST_JOBS);
#endif
    for (u32 i = 0; i < blocks; i++) ofBlock.push_back(i * MOST_JOBS + all.size());
    if (all.push_back(job); twin) std::inplace_merge(ofBlock.end() - 2 * blocks, ofBlock.end() - blocks, ofBlock.end());
  }
  Step step(Card &c, auto run) const {
    return [run, jobs = Jobs<Job>{c.constant(all), c.constant(ofBlock)}, blocks = int(ofBlock.size())] { run(jobs, blocks); };
  }
};

// ---- Tables

// A product of field operands, at every so many entries.
struct Weight {
  static constexpr int MOST = 12;
  u32 unit, count;
  struct Dim {
    u32 below, n, stride;
    const Fe *operand;  // at its last dim
  } dims[MOST];

  Weight between(i64 from, i64 to) const {
    Weight part{u32(from)};
    part.count = std::copy_if(dims, dims + count, part.dims, [&](Dim d) { return from <= d.below && d.below < to; }) - part.dims;
    return part;
  }
  DEVICE Fe operator[](u32 i) const {
    Fe x(1);
    for (u32 d = 0, entry = 0, some = 0; d < count; d++) {
      entry += i * unit / dims[d].below % dims[d].n * dims[d].stride;
      if (dims[d].operand) x = some++ ? x * dims[d].operand[entry] : dims[d].operand[entry], entry = 0;
    }
    return x;
  }
};

// Each row's weight times: the first "count" scales under each of the coins, and then the other scales.
struct TableJob {
  u32 rows = 1, spareRows;  // The last few weigh 0.
  Weight weight;
  const Fe *unfolded;  // If it is set, the weights are its fold by the last coins.
  u32 size, count, coins, ofLastCoins;
  const Number<1> *scales;
  Fe *out;

  HD u32 rowsOfBlock() const { return size < 4 ? THREADS : size <= 64 ? 32 : 8; }
};

__global__ void __launch_bounds__(THREADS) tableKernel(Jobs<TableJob> jobs, const Coins coins) {
  __shared__ Fe entries[THREADS], weights[THREADS];
  const TableJob &job = jobs.own();
  const u32 abreast = ceilDiv(job.size, THREADS), first = jobs.block() % abreast * THREADS, top = jobs.block() / abreast * job.rowsOfBlock();
  const u32 n = min(job.size - first, THREADS), rows = min(job.rows - top, job.rowsOfBlock());
  if (const u32 t = threadIdx.x, i = first + t, under = job.count * job.coins; t < n) {
    entries[t] = residueOf(job.scales[i < under ? i % job.count : i - under + job.count].resized<2>());
    if (i < under) entries[t] *= job.ofLastCoins ? Fe(coins.last[i / job.count % 4]) : Fe(coins.entries[i / job.count]);
  }
  if (const u32 t = THREADS - 1 - threadIdx.x, row = top + t; t < rows) {
    Acc sum;
    for (int i = 0; job.unfolded && i < 4; i++) sum.add(job.unfolded[4 * row + i], coins.last[i]);
    weights[t] = job.unfolded || row + job.spareRows >= job.rows ? sum.value() : job.weight[row];
  }
  __syncthreads();
  for (u32 i = threadIdx.x; i < rows * n; i += THREADS) job.out[(top + i / n) * job.size + first + i % n] = weights[i / n] * entries[i % n];
}

// The factors of up sums count among the weights, and join the last fold.
__global__ void scaleKernel(Fe *folds, u32 n, const Fe *factors, u32 span) {
  if (const u32 i = blockIdx.x * THREADS + threadIdx.x; i < n) folds[i] *= factors[i / span];
}

// ---- Weighing
//
// A column's weight is an inner one, which has these rounds' variables, times an outer one. The threads' grids lie as
// (point, line, inner cell), and are added up under their lines' outer weights, in a few groups. The host gets each
// point times the inner weight of each corner.
constexpr u32 LINES_AT_ONCE = 8;

struct WeighJob {
  u32 cells, lines, groups, period, blocks;  // The outer weights repeat, and their table goes a little past one period.
  u32 itemsBefore;
  Worked worked;
  const Fe *ofThreads, *before, *inner, *outer;
  Fe *grids;

  i64 work() const { return cells * (lines + 8 * groups) + itemsBefore; }
};

using Nine = std::array<Fe, 9>;

__global__ void __launch_bounds__(9 * 32, 2) weighKernel(Jobs<WeighJob> jobs, Nine atCoins, Totals totals, Mail mail) {
  const WeighJob &job = jobs.own();
  const u32 point = threadIdx.x / 32, lane = threadIdx.x % 32, items = job.groups * job.cells, width = job.worked.among(job.cells);
  TightSum sum[4];
  for (u32 item = jobs.block() * 32 + lane; item < items; item += 32 * job.blocks) {
    Acc x;
    if (job.before && isCorner(point)) {
      if (const u32 own = 4 * item + point - point / 3; own < job.itemsBefore) {
        UNROLL for (int i = 0; i < 9; i++) x.add(atCoins[i], global(job.before)[i * job.itemsBefore + own]);
      }
    } else {
      const Fe *from = global(job.ofThreads) + point * job.lines * width + job.worked.sourceOf(item % job.cells);
      const u32 end = job.lines;
      for (u32 line = item / job.cells * LINES_AT_ONCE; line < end; line += job.groups * LINES_AT_ONCE) {
        const Fe *outer = global(job.outer) + line % job.period;
        Fe some[LINES_AT_ONCE];
        UNROLL for (u32 k = 0; k < LINES_AT_ONCE; k++) some[k] = line + k < end ? from[(line + k) * width] : Fe(0);
        UNROLL for (u32 k = 0; k < LINES_AT_ONCE; k++) x.add(some[k], outer[k]);
      }
    }
    const Residue value = residue(global(job.grids)[point * items + item] = x.value());
    UNROLL for (int i = 0; i < 4; i++) sum[i].add(value, residueAt(global(job.inner) + item % job.cells * 4 + i));
  }
  Fe mine = reduced(sumByLane<1>({sum[0].sum, sum[1].sum, sum[2].sum, sum[3].sum}));
  for (int mask = 4; mask < 32; mask *= 2) mine += shuffleXor(mine, mask);
  if (lane < 4) totals.add(4 * point + lane, mine);
  totals.leave(mail);
}

// ---- The passes' kernels. Each may start beside the one before it, and ends after it.

template <class Pass, class Twin> __global__ void __launch_bounds__(THREADS, Pass::BLOCKS) passKernel(Jobs<PassJob> jobs, Coins coins) {
  extern __shared__ Fe shared[];
  const PassJob &job = jobs.own();
  cudaTriggerProgrammaticLaunchCompletion();
  if (std::is_same_v<Pass, Twin> || job.out[0]) ((Pass *)shared)->run(job, Place(job, jobs.block()), coins);
  else ((Twin *)shared)->run(job, Place(job, jobs.block()), coins);
  if (blockIdx.x == gridDim.x - 1) cudaGridDependencySynchronize();
}

using Kernel = std::pair<size_t, void (*)(Jobs<PassJob>, Coins)>;  // with its shared memory

template <class Pass, class Twin = Pass> Kernel kernelOf() {
  static_assert(sizeof(Twin) <= sizeof(Pass));
  CUDA(cudaFuncSetAttribute(passKernel<Pass, Twin>, cudaFuncAttributeMaxDynamicSharedMemorySize, sizeof(Pass)));
  return {sizeof(Pass), passKernel<Pass, Twin>};
}

struct AboutFactor {
  bool (*is)(const Part &);
  Number<1> (*scale)(Site, int);
  int (*steps)(int);
  int reads, bits, scales, raised;

  template <class F> AboutFactor(F) : is(F::is), scale(F::scale), steps(F::steps), reads(F::READS), bits(F::BITS), scales(F::SCALES), raised(F::RAISED) {}
};

struct AboutGate {
  AboutFactor of[2];
  bool square, twice, isLong;
  const Fe *(*aids)(Card &);
  std::vector<Kernel> kernels, ofBytes;
};

template <class A, class B, class G = Gate<A, B>> AboutGate gate() {
  AboutGate about{{A(), B()}, G::SQUARE, G::TWICE, G::LONG, aidsOf<B>, {kernelOf<FirstPass<G>>(), kernelOf<SecondPass<G>>(), kernelOf<ThirdPass<G>>(), kernelOf<SavedPass>()}};
  if constexpr (B::SCALES == 8) {
    about.ofBytes = {kernelOf<BytePass<G, 16>>(), kernelOf<BytePass<G, 64>>()};
  }
  return about;
}

template <Kind KIND> using Key = OfKey<Part::E, KIND>;
template <Kind KIND> using HighKey = OfKey<Part::E1, KIND>;

struct Gates {
  const std::vector<AboutGate> all = {
      gate<Key<STORE>, Size<STORE>>(), gate<Key<STORE>, StoreEdge>(), gate<HighKey<STORE>, LowKey<STORE>>(),
      gate<Key<EXP>, Size<EXP>>(), gate<HighKey<EXP>, LowKey<EXP>>(),
      gate<Key<GATE>, GateMantissa>(), gate<Key<GATE>, GateEdge>(), gate<HighKey<GATE>, LowKey<GATE>>(), gate<GateSize, GateRate>(),
      gate<Distance<2>, Level>(), gate<Distance<3>, Level>(), gate<HighLevel, LowLevel>(),
      gate<Distance<2>, GateValue>(), gate<Distance<3>, GateValue>(), gate<Stored, Stored>(),
      gate<Distance<1>, StoreValue>(), gate<Distance<1>, Level>(),
#ifdef FOUR_WORDS
      gate<Distance<4>, Level>(),
#endif
#ifdef HYBRID
      gate<LowKey<SQUARE>, SquareEdge>(), gate<LowSquare, Root<Part::MANTISSA>>(), gate<Root<Part::SIZE>, Root<Part::RATE>>(),
#endif
  };
  const Kernel firstTwo = kernelOf<ThirdPass<Gate<Key<STORE>, Size<STORE>>>, ThirdPass<Gate<Key<STORE>, StoreEdge>>>();
};

// ---- The host

struct Plan {
  Launch<TableJob> tables;
  std::map<Kernel, Launch<PassJob>, std::greater<>> passes[2];  // The small products come last, and even out the end.
  Launch<WeighJob> weighs;
};

using Scales = std::vector<Number<1>>;

struct Product {
  const AboutGate *gate;
  PassJob job;
  Weight weight;
  int rounds;
  i64 entries, inner, columns;
  i64 unweighed;  // A square's weights are the same for so many entries.
  Fe *results[2];
  WeighJob weigh;

  auto likeness() const { return std::tuple(-entries, rounds, columns, job.codes.row, job.codes.live); }

  // In entries, for cells of this size.
  Worked worked(u32 cell) const {
    const u32 period = std::max(cell, 128u), own = roundUp(job.codes.live, period) + period, row = job.codes.row;
    return own < row && row % period == 0 ? Worked{own, row, period} : Worked{cell, cell, cell};
  }

  bool isSmall() const { return entries < 1 << 23; }
  int firstToSave() const { return gate->ofBytes.empty() || rounds < 8 ? 2 : 3; }
  Kernel kernel(int pass) const { return firstToSave() == 3 && pass / 2 == 1 ? gate->ofBytes[pass - 2] : gate->kernels[std::min(pass, 3)]; }

  u32 runsOfThread(int pass) const {
    const u32 most[] = {768u >> gate->isLong, (u32)mostSteps(gate->isLong ? 1 : gate->of[1].scales), 56, 56, 14}, few[] = {64, 24, 24, 12, 9};
    return 2 * pass == rounds ? 4 : isSmall() ? few[pass] : most[pass];
  }

  void divide(int pass) {
    const u32 run = (pass < firstToSave() ? 4 : 1) << 2 * pass, rows = job.rows = entries / columns, runs = runsOfThread(pass);
    job.held = pass <= firstToSave() ? worked(run).in(run) : job.runs.own < job.runs.room ? job.runs.in(4) : Worked();
    job.pitch = pass <= firstToSave() ? columns / run : job.held.among(columns / run);
    job.runs = 2 * pass < rounds ? worked(4 << 2 * pass).in(run) : Worked(), job.count = job.runs.among(columns / run);
    job.width = roundUp(job.count, pass < 2 && !gate->square ? THREADS : 1);
    if (pass || gate->square) {
      for (job.steps = runs; (gate->square ? unweighed / columns : rows) % job.steps || (!pass && job.steps % ROWS_AT_ONCE);) job.steps--;
    } else {
      job.steps = roundUp(ceilDiv(rows, ceilDiv(rows, runs)), ROWS_AT_ONCE);
    }
    job.slices = ceilDiv(rows, job.steps);
  }

  void planTables(Card &c, int pass, Launch<TableJob> &launch) {
    const auto &[a, b] = gate->of;
    const int n = 1 << 2 * pass, last = job.codes.site.last;
    auto table = [&](TableJob t, int count, auto scale) {
      Scales scales(count);
      for (int i = 0; i < count; i++) scales[i] = scale(i);
      t.size = job.rowSize = t.count * t.coins + count - t.count, t.scales = c.constant(scales), t.out = c.scratch<Fe>(t.rows * t.size);
      return launch.add(t, ceilDiv(t.size, THREADS) * ceilDiv(t.rows, t.rowsOfBlock())), t.out;
    };
    auto powers = [&](TableJob t, int e, int count = 1) { return table(t, count, [&](int i) { return numberOf<1>(1, e + 32 * i); }); };
    auto forFold = [&](const AboutFactor &f, TableJob t = {}) {
      t.count = f.scales, t.coins = n;
      return table(t, f.scales + f.raised, [&](int i) { return i < f.scales ? f.scale(job.codes.site, i) : numberOf<1>(-1, f.bits - 1); });
    };

    const bool byPairs = !pass && (gate->square || (gate->isLong && !b.bits)), weighs = !gate->square && pass > (b.scales == 1 || !b.bits);
    if (2 * pass < rounds) {  // The outer weights give back the powers of two that the pass drops.
      const int dropped = 64 * weighs + (byPairs || pass > firstToSave() ? 0 : 32 * (a.steps(n) + (pass || gate->isLong) * b.steps(n)));
      const i64 from = gate->square ? columns * job.steps : inner, to = gate->square ? entries : columns;
      weigh.inner = powers({u32(inner / n), 0, weight.between(1, inner), weigh.inner}, 0);
      weigh.outer = powers({(weigh.period = to / from) + LINES_AT_ONCE, 0, weight.between(from, to)}, dropped);
    }
    for (int u = 0; u < 2 - gate->square; u++) {
      if (pass > firstToSave()) job.tables[u] = powers({.count = 1, .coins = 4, .ofLastCoins = true}, pass == firstToSave() + 1 ? 32 * gate->of[u].steps(n / 4) : 0);
      else if (u ? weighs && b.scales > 1 : pass || (gate->isLong && !byPairs)) job.tables[u] = forFold(gate->of[u]);
    }

    const TableJob rows{job.slices * job.steps, job.slices * job.steps - job.rows, weight.between(columns, entries)};
    if (gate->square && !pass) job.tables[0] = table({}, 1024, [](int i) { return withSign(i / 512, numberOf<1>(1, i % 512 - 268)); });
    if (gate->square || pass > 2) return;
    auto ofDifference = [&](int i) { return a.scale({.first = -4 * last}, i); };
    job.byRow = weighs ? powers(rows, 0, 4) : byPairs ? table(rows, 4 * last + 2, ofDifference) : forFold(pass || gate->isLong ? b : a, rows);
  }

  void planWeighing(Card &c, int pass) {
    weigh.itemsBefore = weigh.groups * weigh.cells;
    weigh.cells = inner / 4 >> 2 * pass, weigh.worked = job.runs.in(pass < firstToSave() ? 1 : 4), weigh.lines = job.slices * (columns / inner);
    weigh.groups = std::max<u32>(weigh.groups, ceilDiv(weigh.lines, 32));
    weigh.ofThreads = job.grids = c.scratch<Fe>(9 * weigh.lines * weigh.worked.among(weigh.cells));
    weigh.before = std::exchange(weigh.grids, c.scratch<Fe>(9 * weigh.groups * weigh.cells));
  }
};

std::array<Fe, 3> pointsAt(Fe r) { return {(Fe(1) - r) * (Fe(1) - r - r), r * (r + r - Fe(1)), r - r * r}; }

class Batch {
  Card &c;
  std::vector<std::vector<Step>> steps;  // by pass
  std::vector<Fe> r;
  Coins coins;
  Nine atCoins;
  Mail mail;
  Fe sums[9][4];

  // Two products with the same A are *twins*. The second saves no folds of it.
  Plan plan(int pass, const std::vector<std::vector<Product *>> &families) {
    Plan plan;
    std::vector<WeighJob> weighs;
    i64 work = 0;
    for (auto &family : families)
      for (Product *p : family) {
        if (2 * pass > p->rounds) break;
        PassJob &job = p->job;
        const bool last = 2 * pass == p->rounds, twin = p != family[0], together = pass == 2 && family.size() == 2 && family[0]->gate == &c.state<Gates>().all[0];
        p->divide(pass), p->planTables(c, pass, plan.tables);
        if (job.grids = nullptr; !last) p->planWeighing(c, pass), weighs.push_back(p->weigh), work += p->weigh.work();
        for (int u = 0; u < 2 - p->gate->square - p->gate->twice && pass >= p->firstToSave(); u++) {
          job.in[u] = twin && !u ? family[0]->job.in[0] : job.out[u];
          job.out[u] = last ? p->results[u] : twin && !u ? nullptr : (Fe *)c.scratchApart(sizeof(Fe) * job.rows * job.count);
        }
        plan.passes[p->isSmall()][together ? c.state<Gates>().firstTwo : p->kernel(pass)].add(job, ceilDiv(job.width * job.slices, THREADS), twin && (together || pass > 2));
      }
    for (WeighJob &job : weighs) job.blocks = std::min(ceilDiv(job.groups * job.cells, 32), ceilDiv(6 * c.sms * job.work(), work)), plan.weighs.add(job, job.blocks);
    return plan;
  }

  void startPass() {
    auto eq = [&](Fe *out, size_t first) {
      out[0] = Fe(1);
      for (size_t a = first, n = 1; a < r.size(); a++, n *= 2)
        for (size_t i = 0; i < n; i++) out[i] -= out[n + i] = out[i] * r[a];
    };
    if (r.size() <= 6) eq(coins.entries, 0);
    if (!r.empty()) {
      eq(coins.last, r.size() - 2);
      const auto x = pointsAt(r[r.size() - 2]), y = pointsAt(r.back());
      for (int i = 0; i < 9; i++) atCoins[i] = x[i % 3] * y[i / 3];
    }
    for (const Step &step : steps[r.size() / 2]) step();
    if (r.size() / 2 + 1 == steps.size()) r.clear();
  }

 public:
  // The products come with the buffers of their A.
  Batch(Card &c, int rounds, std::vector<std::pair<Product, const Buffer *>> &products) : c(c) {
    std::vector<std::vector<Product *>> families;
    std::map<const Buffer *, size_t> single;
    std::ranges::stable_sort(products, {}, [](auto &x) { return x.first.likeness(); });
    for (auto &[p, buffer] : products) {
      if (auto first = single.extract(buffer); first && families[first.mapped()][0]->likeness() == p.likeness() && families[first.mapped()][0]->gate != p.gate) {
        families[first.mapped()].push_back(&p), std::ranges::sort(families[first.mapped()], {}, &Product::gate);
      } else {
        single[buffer] = families.size(), families.push_back({&p});
      }
    }
    for (int pass = 0; 2 * pass <= rounds; pass++) {
      const auto [tables, passes, weighs] = plan(pass, families);
      auto &own = steps.emplace_back(1, tables.step(c, [&](auto jobs, int blocks) { tableKernel<<<blocks, THREADS, 0, c.stream>>>(jobs, coins); }));
      for (auto &[kernel, launch] : passes | std::views::join)
        own.push_back(launch.step(c, [&, kernel = kernel, beside = own.size() > 1](auto jobs, int blocks) {
          if (beside) c.launchEarly(kernel.second, blocks, THREADS, kernel.first, jobs, coins);
          else kernel.second<<<blocks, THREADS, kernel.first, c.stream>>>(jobs, coins);
        }));
      if (2 * pass == rounds) break;
      own.push_back(weighs.step(c, [&, totals = totalsFor(c, 36)](auto jobs, int blocks) {
        mail = c.mail();
        weighKernel<<<blocks, 9 * 32, 0, c.stream>>>(jobs, atCoins, {totals.limbs, totals.counter, mail.data, totals.n, blocks}, mail);
      }));
    }
  }

  std::vector<Fe> message() {
    if (r.empty()) startPass();
    Fe g[2][3] = {};  // by the weight's corner and the point
    if (r.size() % 2 == 0) {
      memcpy(sums, c.await(mail, c.id), sizeof sums);
      for (int i = 0; i < 6; i++) g[i / 3][i % 3] = sums[i % 3][i / 3] + sums[i % 3 + 3][i / 3 + 2];
    } else {
      const auto at = pointsAt(r.back());
      for (int i = 0; i < 18; i++) {
        const Fe *pair = &sums[i % 9][i / 9 * 2];
        g[i / 9][i % 9 / 3] += at[i % 3] * mulAdd(r.back(), pair[1] - pair[0], pair[0]);
      }
    }
    for (auto &x : g) x[2] = x[0] + x[0] + x[1] + x[1] - x[2], x[1] -= x[0] + x[2];  // from X^0 up
    return {g[0][0], g[0][1] + g[1][0] - g[0][0], g[0][2] + g[1][1] - g[0][1], g[1][2] - g[0][2]};
  }

  void bind(Fe coin) {
    if (r.push_back(coin); r.size() % 2 == 0) startPass();
  }
};

using Waiting = std::vector<std::pair<Product, const Buffer *>>;  // while their sum-check is loaded

// Of the products that begin together, one with the most rounds speaks for all.
struct Member : IntegerRounds {
  Waiting *waiting;
  int number, operandA;
  std::unique_ptr<Batch> batch;
  Card *c;
  AnyCodes codes;

  void willFold(int operand, Fe *out) override { (*waiting)[number].first.results[operand != operandA] = out; }
  void ready() override {
    if (waiting->empty() || std::ranges::any_of(*waiting, [&](auto &x) { return x.first.rounds > rounds; })) return;
    batch = std::make_unique<Batch>(*c, rounds, *waiting), waiting->clear();
  }
  std::vector<Fe> message() override { return batch ? batch->message() : std::vector<Fe>(); }
  void bind(Fe r) override {
    if (batch) batch->bind(r);
  }
  void fold(int operand, Fe *out) override {
    if (const u32 n = codes.n >> rounds; codes.span && operand == operandA) scaleKernel<<<ceilDiv(n, THREADS), THREADS, 0, c->stream>>>(out, n, codes.factors, codes.span >> rounds);
  }
};

// Finds a product's rounds, and parts its weights. "below" counts the entries under each dim.
bool shape(Card &c, Product &p, const Summand &s, const std::vector<View> &weights, const std::vector<i64> &below) {
  std::vector<i64> cuts = below;
  cuts.push_back(p.unweighed = p.entries);
  for (const View &view : weights) {
    std::vector<Weight::Dim> dims;
    for (size_t d = 0; d < below.size(); d++) {
      const i64 run = MORE && p.gate->square && view.stride(d) == 1 && s.dims[d].n == view.b->n ? c.attached<EqualRuns>(*view.b).run : 1;
      if (view.stride(d)) dims.push_back({u32(run * below[d]), u32(s.dims[d].n / run), u32(run * view.stride(d))}), p.unweighed = std::min(p.unweighed, run * below[d]);
    }
    if (dims.empty()) dims.push_back({1, 1});
    if (p.weight.count + dims.size() > Weight::MOST || dims.back().below == p.entries) return false;
    dims.back().operand = (const Fe *)view.p;
    for (auto dim : dims) p.weight.dims[p.weight.count++] = dim;
    std::erase_if(cuts, [&](i64 cut) { return dims.back().below < cut && cut < dims[0].below * dims[0].n; });
  }
  std::vector<int> taken(weights.size());
  for (int d = below.size() - 1; p.rounds < (p.gate->square ? FEWEST_ROUNDS : MOST_ROUNDS) && 2 << p.rounds < p.entries; p.rounds++) {
    while (below[d] * s.dims[d].n == 1 << p.rounds) d--;
    int degree = 0;
    for (size_t w = 0; w < weights.size(); w++) degree += !weights[w].stride(d) ? 0 : ++taken[w] > 6 ? 2 : 1;
    if (degree > 1 || below[d] * s.dims[d].n % (2 << p.rounds) || below[d] != 1ll << (s.dims[d].at - s.dims.back().at)) break;
  }
  p.inner = p.columns = 1 << (p.rounds &= -2);
  if (p.rounds < FEWEST_ROUNDS || p.gate->square) return p.rounds >= FEWEST_ROUNDS && p.unweighed % (ROWS_AT_ONCE * p.columns) == 0;
  std::erase_if(cuts, [&](i64 cut) { return cut < p.inner || (p.job.codes.live < p.job.codes.row && cut % p.job.codes.row); });
  p.inner = std::ranges::min(cuts);
  p.columns = std::ranges::min(cuts, {}, [&](i64 columns) { return columns + 256 * p.entries / columns; });  // A row counts as 256 columns.
  return !MORE || p.columns < 1 << 24;
}

}  // namespace

FIRST_ROUNDS(parts) {
  if (MORE != c.hybrid() || c.option("balance", "0") != "0" || c.option("plain-rounds", "0") != "0") return nullptr;
  std::vector<i64> below(summand.dims.size());
  std::vector<int> operands;
  std::vector<Part> parts;
  std::vector<View> weights;
  i64 entries = 1;
  for (int d = below.size(); d--;) below[d] = std::exchange(entries, entries * summand.dims[d].n);
  for (auto &x : summand.operands) {
    auto part = Part::of(c, x.view);
    if (x.view.b->bf16) part = Part{BF16}, part->codes.cells = (u16 *)x.view.p;
    if (part ? x.view.s != below || x.view.o || x.view.c || (!x.view.b->each && c.cards > 1)
             : x.view.b->kind != Buffer::Field || std::ranges::any_of(x.view.s, [](i64 s) { return s < 0; })) return nullptr;
    if (part) parts.insert(parts.end(), x.pow, *part), operands.push_back(&x - summand.operands.data());
    else weights.insert(weights.end(), x.pow, x.view);
  }
  if (parts.size() != 2 || entries >> 32) return nullptr;

  for (const AboutGate &gate : c.state<Gates>().all)
    for (int first : {0, 1}) {
      if (!gate.of[0].is(parts[first]) || !gate.of[1].is(parts[!first]) || operands.size() != 2 - gate.square - gate.twice) continue;
      AnyCodes codes = parts[first].codes, other = parts[!first].codes;
      if (gate.of[0].reads & LEVELS) codes.keys = other.keys, codes.cells = other.cells;
      REQUIRE(codes.cells == other.cells && (codes.levels == other.levels || !(gate.of[1].reads & LEVELS)));
      Product p{&gate, {.codes = codes, .aids = gate.aids(c)}};
      if (codes.span) {
        if (!std::ranges::count(below, codes.span)) return nullptr;
        for (i64 &stride : weights.emplace_back(fieldView(codes.factors, below)).s) stride /= codes.span;
      }
      if (p.entries = entries; codes.site.last >= (codes.site.words > 2 ? MOST_LEVELS : 256) || !shape(c, p, summand, weights, below) || codes.span % (1 << p.rounds)) return nullptr;
      auto member = std::make_unique<Member>();
      member->c = &c, member->codes = codes, member->waiting = &c.state<std::map<int, Waiting>>()[summand.dims.back().at];
      member->rounds = p.rounds, member->number = member->waiting->size(), member->operandA = operands[first];
      member->waiting->emplace_back(p, summand.operands[operands[first]].view.b);
      return member;
    }
  return nullptr;
}

}  // namespace exact
