// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "sumcheck" over G (spec/LONG.md, section 1).
//
// A summand stays on the card while it is large, and each trip there answers two of its rounds (g127_grids.cuh).
// Its last trip brings the operands themselves. All trips are planned while loading.
//
#define MOD_G
#include <cstring>
#include <utility>

#include "g127_grids.cuh"
#include "rounds.h"
#include "runtime.h"
#include "sumcheck.h"
#include "units.h"

namespace {

using Poly = std::vector<Bin>;              // from X^0 up
constexpr int HOME = 5, TABLE = 1 << HOME;  // a summand comes home with this many variables left

Bin evaluate(const Bin *f, int n, Bin x) {
  Bin y{0};
  while (n--) y = mulAdd(y, x, f[n]);
  return y;
}

// The runtime moves elements of both fields as Fe.
template <class To, class From> std::vector<To> as(const std::vector<From> &v) { return {(const To *)v.data(), (const To *)v.data() + v.size()}; }

// A summand as the host sees it. Its variables are numbered in the order of their rounds.
struct Term {
  struct Factor {
    u64 has;
    int pow;
    bool secret, later;
    int mask;    // the number of its xi, or -1
    Bin *table;  // after the last trip: over all the summand's unbound variables
  };
  std::vector<Factor> factors;
  std::vector<int> round;  // of each variable
  int local;               // the variables before the card's

  int bound, inGrid;
  bool alike;   // on all cards
  Bin missing;  // the product of the coins of the rounds that it lacks
  Bin grid[GRID];

  bool has(int a) const { return bound < round.size() && round[bound] == a; }
  int entries() const { return 1 << ((alike ? round.size() : local) - bound); }
  int degree(int variable) const {
    int d = 0;
    for (auto &f : factors) d += f.pow * (f.has >> variable & 1);
    return d;
  }

  // Adds round a's polynomial to h. The masks xi matter only in the last round.
  void addTo(Poly &h, int a, const Bin *xi) const {
    Bin sum[4 * MAX_OPERANDS + 2] = {}, product[4 * MAX_OPERANDS + 2];
    if (inGrid == 1) std::copy_n(grid, GRID, sum);
    for (int i = SIDE; inGrid == 2 && i < GRID; i++) sum[i % SIDE] += grid[i];
    for (int i = 0; !inGrid && i < entries(); i += 2) {
      int d = 0;
      product[0] = {1};
      for (auto &f : factors) {
        int rise = has(a) && f.has >> bound & 1;
        Bin factor[3] = {f.table[i], f.table[i] + f.table[i + rise]};
        if (xi && f.mask >= 0) rise = 2, factor[2] = xi[f.mask], factor[1] += factor[2];
        for (int n = f.pow; n--; d += rise)
          for (int e = d + rise; e >= 0; e--) {
            BinAcc next;
            for (int x = std::max(0, e - d); x <= std::min(rise, e); x++) next.add(product[e - x], factor[x]);
            product[e] = next.value();
          }
      }
      for (int e = 0; e <= d; e++) sum[e + !has(a)] += product[e];
    }
    for (size_t e = 0; e < h.size(); e++) h[e] = mulAdd(missing, sum[e], h[e]);
  }

  void bind(Bin r) {
    for (int j = 0; inGrid == 2 && j < GRID; j++) grid[j] = j < SIDE ? evaluate(grid + SIDE * j, SIDE, r) : Bin{0};
    for (auto &f : factors)
      for (int i = 0; !inGrid && i < entries(); i += 2)
        f.table[i / 2] = f.has >> bound & 1 ? mulAdd(r, f.table[i] + f.table[i + 1], f.table[i]) : f.table[i];
    inGrid -= inGrid > 0, bound++;
  }
};

const Json *leavesOf(const View &v) { return v.b ? v.b->leavesOf : nullptr; }

// Leads an array of leaves to the pages that they come from.
void wire(Card &c, const View &v, Array &a) {
  const Json &tree = *leavesOf(v);
  const i64 length = tree["rows"].num() * tree["width"].num(), size = tree["size"].num(), at = (const Bin *)v.p - (const Bin *)(c.arenas[c.id] + offsetOf(v.b));
  const View in = c.view(tree["in"]);
  const bool dead = v.b->units && at >= v.b->units->live() * v.b->units->size;
  a.in = dead ? (const Bin *)(c.arenas[c.id] + offsetOf(in.b)) + in.b->units->live() * in.b->units->size + at % v.b->units->size / length * size : (const Bin *)in.p + at / length * size;
  a.wires = c.at<u32>(tree["wires"]) + at % length, a.size = size;
  for (int d = 0; d < MAX_DIMS; d++)
    if (a.inStride[d] >= length) REQUIRE(a.inStride[d] % length == 0), a.pageStride[d] = std::exchange(a.inStride[d], 0) / length * size;
}

// A summand's operands on the card, as the trips so far leave them. Here the first dim is bound first.
struct Resident {
  Term *term;
  Dims dims;
  std::vector<View> views;
  std::vector<int> pows;
  int until = MAX_ROUNDS;  // A part of a summand on units (below) stops when it has covered so many variables.
  int folded = 0;   // variables that the operands have lost
  int covered = 0;  // variables that the host can bind without another trip
  bool home = false;

  bool dueAt(int a) const { return !home && a == (covered < term->local ? term->round[covered] : covered ? term->round[covered - 1] + 1 : 0); }
  bool readyAt(int a) const { return !home && (!covered || term->round[covered - 1] < a); }
  bool stops() const { return covered == until; }

  void fold(Job &job) {
    int variables = covered - folded, n = 1 << variables;
    for (int v = 0; v < 2; v++) job.rounds[v] = v < variables ? term->round[folded + v] : MAX_ROUNDS;
    if (!variables) return;
    job.sources = std::min<i64>(dims[0], n), job.lastOnes = (dims[0] - 1) % n + 1;
    dims[0] = ceilDiv(dims[0], n), folded = covered;
    for (size_t o = 0; o < views.size(); o++) job.arrays[o].foldStride = views[o].s[0], views[o].s[0] *= n;
    if (dims[0] > 1) return;
    dims.erase(dims.begin());
    for (View &v : views) v.s.erase(v.s.begin());
  }

  // The best dim for runs is long and lies side by side in memory. Without one (-1), a warp takes a single cell.
  int runDim(const Dims &cells) const {
    const View &largest = *std::ranges::max_element(views, {}, [&](const View &v) { return extent(dims, v); });
    std::pair<double, int> best(48, -1);
    for (size_t d = 0; d < dims.size() && !home; d++) {
      int degree = 0;
      for (size_t o = 0; o < views.size(); o++) degree += pows[o] * (views[o].s[0] && views[o].s[d]);
      double cost = (64. + roundUp(cells[d], 32) * (largest.s[d] == 1 ? 1 : 3)) / cells[d];
      if (degree <= 2) best = std::min(best, {cost, d});
    }
    return best.second;
  }

  Job visit(Card &c) {
    Job job{};
    fold(job);
    home = term->local - folded <= HOME && until == MAX_ROUNDS;
    covered += home ? 0 : dims[0] > 2 && term->degree(folded) < SIDE ? 2 : 1;
    job.dims = dims.size(), job.size = job.dims ? dims[0] : 1, job.corners = 1 << (covered - folded);

    Dims counts = dims;
    if (job.dims) counts[0] = ceilDiv(job.size, job.corners);
    const int along = job.along = runDim(counts);
    if (along >= 0) {
      // Enough runs to fill the card, and several times over if they stay long.
      i64 wave = gridBlocks(folded) * WARPS * c.sms, cells = volume(counts), runs = wave * std::clamp<i64>(cells / wave / 512, 1, WAVES);
      job.length = counts[along];
      counts[along] = std::clamp<i64>(runs / (cells / job.length), 1, ceilDiv(job.length, 32));
      job.step = 32 * counts[along];
    }
    REQUIRE(volume(counts) < 1ll << 31);
    job.runs = volume(counts), std::ranges::copy(counts, job.counts);

    auto rank = [&](int o) { return along < 0 || !views[o].s[along] ? 2 : !views[o].s[0]; };
    for (size_t o = 0; o < views.size(); o++) {
      View &v = views[o];
      Array &a = job.arrays[o];
      a.in = (const Bin *)v.p, a.late = rank(o) == 2, std::ranges::copy(v.s, a.inStride);
      if (leavesOf(v)) wire(c, v, a);
      for (int n = pows[o]; n--;) job.factors[job.allFactors++] = o, job.early += !a.late;
      if (!a.foldStride && !home) continue;
      i64 size = a.late ? 1 : dims[along];
      for (int d = 0; d < job.dims; d++)
        if (home || v.s[d]) v.s[d] = d == along ? 1 : std::exchange(size, home ? size << ceilLog2(dims[d]) : size * dims[d]);
      v.b = leavesOf(v) ? nullptr : v.b;
      v.p = a.out = home ? term->factors[o].table : c.scratch<Bin>(size);
      std::ranges::copy(v.s, a.outStride);
    }
    std::ranges::stable_sort(job.factors, job.factors + job.allFactors, {}, rank);
    return job;
  }
};

// out[i] is the product of some operands, added up over the picks from first[i] to first[i + 1].
struct Weighing {
  const Bin *in[MAX_OPERANDS];
  const i64 *at[MAX_OPERANDS];
  const u32 *first, *picks;
  int count;
  Bin *out;
};

__global__ void weighPicks(const Weighing job) {
  Bin sum{0};
  for (u32 k = job.first[blockIdx.x] + threadIdx.x; k < job.first[blockIdx.x + 1]; k += 32) {
    Bin product{1};
    for (int o = 0; o < job.count; o++) product *= job.in[o][job.at[o][job.picks[k]]];
    sum += product;
  }
  if (sum = warpSum(sum); threadIdx.x == 0) job.out[blockIdx.x] = sum;
}

// Folds by the last coins of a run's variables, into an entry for each pick.
struct Source {
  const Bin *in;
  i64 stride;
};

__global__ void foldPicks(const Source *from, u32 sources, Bin r, Bin s, Bin *out, u32 n) {
  const u32 i = blockIdx.x * 128 + threadIdx.x;
  if (i >= n) return;
  const auto [in, stride] = from[i];
  Bin x[4];
  for (int k = 0; k < 4; k++) x[k] = k < sources ? in[k * stride] : Bin{0};
  out[i] = stride ? x[0] + r * (x[0] + x[1]) + s * (x[0] + x[2] + r * (x[0] + x[1] + x[2] + x[3])) : x[0];
}

// A summand on buffers with dead runs (units.h). While it binds the variables within a run, one part takes the live
// picks and another stands for all dead ones. Then the whole goes on.
struct OnUnits {
  Resident whole;
  std::vector<Resident> parts;
  std::vector<std::pair<int, i64>> places;  // of each pick: its part, and its number there
  std::vector<int> number;                  // of each operand in the parts, or -1 if it differs only from pick to pick
};

struct Trip {
  int round, blocks = 0;
  bool folds = false, wired = false;
  const Job *jobs = nullptr;
  std::vector<std::function<void(const Coins &)>> before;
  std::vector<std::pair<Term *, int>> grids;  // whose they are, and their variables

  size_t totals() const { return grids.size() * GRID + 1; }
};

class Sumcheck {
  struct Staging : PinnedElements {};

  Card &c;
  const int k;
  std::vector<Term> terms;
  std::vector<bool> isMasked;  // of the secret operands
  int masked = 0, degree = 1;
  std::vector<Trip> trips;
  std::vector<Step> start;
  size_t allTotals = 0;
  Bin *totals, *tables, *grids;  // the last two are in host memory
  std::unique_ptr<Rounds> rounds;
  Coins coins;

  Resident read(const Summand &summand, Term &term) {
    Resident s{&term};
    int inSecrets = 0;
    REQUIRE(summand.operands.size() <= MAX_OPERANDS && summand.dims.size() <= MAX_DIMS);
    for (auto &x : summand.operands) inSecrets += x.secret * x.pow;
    for (auto &x : summand.operands) {
      REQUIRE(x.view.b->kind == Buffer::G127 && x.view.b->n < 1ll << 31);
      s.views.emplace_back(x.view).s.clear(), s.pows.push_back(x.pow);
      term.factors.push_back({0, x.pow, x.secret, x.later, x.secret && inSecrets > 1 ? masked++ : -1});
      if (x.secret) isMasked.push_back(inSecrets > 1);
    }
    for (int d = summand.dims.size(); d--;) {
      auto [n, at, bits] = summand.dims[d];
      REQUIRE(bits <= ceilLog2(n));  // no rooms over G
      if (n == 1) continue;
      // A dim lengthens the one before it if the strides allow.
      bool follows = !s.dims.empty() && s.dims.back() == 1ll << ceilLog2(s.dims.back());
      for (auto &x : summand.operands) follows = follows && !(hasUnits(x.view) && x.view.stride(d) == x.view.b->units->size);
      for (auto &x : summand.operands) follows = follows && !(leavesOf(x.view) && x.view.stride(d) >= (*leavesOf(x.view))["rows"].num() * (*leavesOf(x.view))["width"].num());
      for (size_t o = 0; o < s.views.size(); o++) follows = follows && summand.operands[o].view.stride(d) == s.views[o].s.back() * s.dims.back();
      (follows ? s.dims.back() : s.dims.emplace_back(1)) *= n;
      for (size_t o = 0; o < s.views.size(); o++) {
        if (!follows) s.views[o].s.push_back(summand.operands[o].view.stride(d));
        if (s.views[o].s.back()) term.factors[o].has |= ((1ull << ceilLog2(n)) - 1) << term.round.size();
      }
      for (int b = 0; b < ceilLog2(n); b++) term.round.push_back(at + b);
    }
    term.local = term.round.size();
    for (size_t o = 0; o < s.views.size(); o++)
      if (s.views[o].dependsOnCard()) term.factors[o].has |= u64(c.cards - 1) << term.local;
    if (std::ranges::any_of(s.views, &View::dependsOnCard))
      for (int a = k - ceilLog2(c.cards); a < k; a++) term.round.push_back(a);
    for (int v = 0, last = -1; v < term.round.size(); last = term.round[v++])
      REQUIRE(term.round[v] > last && term.round[v] < k && term.degree(v) > 0);
    return s;
  }

  void findDegree() {
    for (auto &t : terms) {
      int variables = t.round.size(), hasLast = variables && t.round.back() == k - 1, last = !hasLast;
      for (int v = 0; v < variables; v++) degree = std::max(degree, t.degree(v));
      for (auto &f : t.factors) last += f.pow * (f.mask >= 0 ? 2 : hasLast && f.has >> (variables - 1));
      degree = std::max(degree, last);
    }
  }

  OnUnits split(const Resident &s) {
    OnUnits on{s};
    if (std::ranges::none_of(s.views, hasUnits)) return on;
    const Picks picks(c, s.dims, s.views);
    for (const View &v : s.views)
      if (Step fill = fillOnes(c, leavesOf(v) ? c.buffer((*leavesOf(v))["in"]) : *v.b)) start.push_back(fill);
    REQUIRE(std::equal(picks.dims.begin(), picks.dims.end(), s.dims.begin()));  // The runs' dims are bound last.
    if (picks.count() == 1) {
      on.whole.views = picks.on(c, {0});
      for (View &v : on.whole.views) v.s.pop_back();
      return on;
    }
    int variables = 0;
    for (i64 n : picks.dims) variables += ceilLog2(n);
    std::vector<u32> some[2], order, first{0};
    for (u32 i = 0; i < picks.count(); i++) some[picks.dead[i]].push_back(i);
    for (u32 i : some[0]) order.push_back(i), first.push_back(order.size());
    order.insert(order.end(), some[1].begin(), some[1].end()), first.push_back(order.size());

    Weighing job{.first = c.constant(first), .picks = c.constant(order), .out = c.scratch<Bin>(first.size())};
    for (size_t o = 0, kept = 0; o < s.views.size(); o++) {
      const bool weighs = !hasUnits(s.views[o]) && picks.moves(o);
      on.number.push_back(weighs ? -1 : kept++);
      REQUIRE(!weighs || extent(picks.dims, picks.views[o]) == 1);
      for (int n = s.pows[o] * weighs; n--;) REQUIRE(job.count < MAX_OPERANDS), job.in[job.count] = (Bin *)picks.views[o].p, job.at[job.count++] = c.constant(picks.at[o]);
    }
    start.push_back([=, &c = c, n = first.size() - 1] { weighPicks<<<n, 32, 0, c.stream>>>(job); });

    on.places.resize(picks.count());
    for (int dead = 0; dead < 2; dead++) {
      if (some[dead].empty()) continue;
      for (i64 i = 0; u32 pick : some[dead]) on.places[pick] = {on.parts.size(), dead ? 0 : i++};
      if (dead) some[1].resize(1);
      Resident &part = on.parts.emplace_back(Resident{s.term, picks.dims});
      part.dims.push_back(some[dead].size()), part.until = variables;
      for (size_t o = 0; const View &v : picks.on(c, some[dead]))
        if (on.number[o++] >= 0) REQUIRE(!v.l), part.views.push_back(v), part.pows.push_back(s.pows[o - 1]);
      Dims strides(part.dims.size());
      strides.back() = 1;
      part.views.push_back(fieldView((Fe *)job.out + dead * some[0].size(), strides)), part.pows.push_back(1);
      REQUIRE(part.views.size() <= MAX_OPERANDS);
    }
    return on;
  }

  // When the parts have stopped.
  void rejoin(OnUnits &on, Trip &trip) {
    Resident &whole = on.whole;
    std::vector<Job> folds(on.parts.size());
    for (size_t i = 0; i < folds.size(); i++) on.parts[i].fold(folds[i]);
    whole.folded = whole.covered = on.parts[0].until;
    for (int left = whole.folded; left; whole.dims.erase(whole.dims.begin())) {
      left -= ceilLog2(whole.dims[0]);
      for (View &v : whole.views) v.s.erase(v.s.begin());
    }
    for (size_t o = 0; o < whole.views.size(); o++) {
      const int number = on.number[o];
      if (number < 0) continue;
      View &v = whole.views[o];
      std::vector<Source> sources;
      for (auto [part, i] : on.places) {
        const View &own = on.parts[part].views[number];
        sources.push_back({(Bin *)own.p + i * own.s.back(), folds[part].arrays[number].foldStride});
      }
      if (!hasUnits(v)) sources.resize(1);
      i64 size = 1;
      for (int d : memoryOrder(whole.dims, v)) v.s[d] = v.s[d] ? std::exchange(size, size * whole.dims[d]) : 0;
      REQUIRE(size == (i64)sources.size());
      Bin *out = c.scratch<Bin>(size);
      v = fieldView((Fe *)out, v.s);
      if (c.sizing) continue;
      trip.before.push_back([=, &c = c, in = c.constant(sources), fold = folds[0]](const Coins &coins) {
        foldPicks<<<ceilDiv(size, 128), 128, 0, c.stream>>>(in, std::max(fold.sources, 1u), coins.r[fold.rounds[0]], coins.r[fold.rounds[1]], out, size);
      });
    }
    on.parts.clear();
  }

  void planTrips(std::vector<OnUnits> &all) {
    for (int a = 0; a < k; a++) {
      if (std::ranges::none_of(all, [&](auto &on) { return (on.parts.empty() ? on.whole : on.parts[0]).dueAt(a); })) continue;
      Trip &trip = trips.emplace_back(Trip{a});
      std::vector<Job> jobs;
      for (OnUnits &on : all) {
        if (!on.parts.empty() && on.parts[0].readyAt(a) && on.parts[0].stops()) rejoin(on, trip);
        for (Resident &s : on.parts.empty() ? std::span(&on.whole, 1) : on.parts) {
          if (!s.readyAt(a)) continue;
          jobs.push_back(s.visit(c));
          trip.wired |= std::ranges::any_of(jobs.back().arrays, &Array::wires);
          trip.grids.emplace_back(s.term, s.covered - s.folded);
          trip.blocks = std::max<i64>(trip.blocks, ceilDiv(jobs.back().runs, WARPS)), trip.folds |= s.folded || s.home;
        }
      }
      trip.blocks = std::min(trip.blocks, WAVES * gridBlocks(trip.folds) * c.sms);
      if (!c.sizing) trip.jobs = c.constant(jobs);
      allTotals += trip.totals();
    }
    totals = c.scratch<Bin>(allTotals);
  }

  // Before the card's rounds, every card's one value of an operand becomes a table that all threads hold.
  void joinCards() {
    std::vector<Bin *> places;
    std::vector<Bin> mine;
    for (auto &t : terms)
      if (!std::exchange(t.alike, true))
        for (auto &f : t.factors) places.push_back(f.table), mine.push_back(f.table[0]);
    std::vector<Bin> all = as<Bin>(gatherOnHost(c, as<Fe>(mine)));
    for (size_t i = 0; i < all.size(); i++) places[i % mine.size()][i / mine.size()] = all[i];
  }

  void round(int a) {
    // Before the last round, a summand without this variable adds only a multiple of X, which isn't sent.
    Poly h(degree + 1), xi;
    for (int u = 0; a == k - 1 && u <= masked; u++) xi.push_back(u < masked ? inG(rounds->xi(u)) : Bin{0});
    for (auto &t : terms)
      if ((t.has(a) || a == k - 1) && !(t.alike && c.id)) t.addTo(h, a, a == k - 1 ? xi.data() : nullptr);
    const Bin r = coins.r[a] = inG(rounds->next(as<Fe>(h)));
    for (auto &t : terms) {
      if (t.has(a)) t.bind(r);
      else t.missing *= r;
    }
  }

  void finish() {
    Poly ends;
    Bin products{0};
    for (auto &t : terms) {
      Bin weight = t.missing;
      bool linear = true;
      for (auto &f : t.factors) {
        if (f.mask >= 0) ends.push_back(mulAdd(inG(rounds->xi(f.mask)), inG(rounds->bend()), f.table[0])), linear = false;
        if (f.mask >= 0 || !(f.secret || f.later)) weight *= power(f.secret ? ends.back() : f.table[0], f.pow);
      }
      if (linear) ends.push_back(weight);
      else products += weight;
    }
    rounds->finish(as<Fe>(ends), fromG(products));
  }

 public:
  Sumcheck(Card &c, const Json &j) : c(c), k(j["rounds"].num()), terms(j["summands"].size()), coins{} {
    REQUIRE(k >= 1 && k <= MAX_ROUNDS);
    std::vector<OnUnits> residents;
    for (auto &summand : j["summands"]) residents.push_back(split(read(Summand(c, summand), terms[residents.size()])));
    findDegree();
    rounds = std::make_unique<Rounds>(c, j, k, degree, isMasked);

    tables = grids = (Bin *)c.state<Staging>().atLeast(terms.size() * (MAX_OPERANDS * TABLE + 2 * GRID));
    for (auto &t : terms)
      for (auto &f : t.factors) f.table = std::exchange(grids, grids + TABLE);
    planTrips(residents);
  }

  void prove() {
    rounds->start();
    for (const Step &step : start) step();
    std::fill(tables, grids, Bin{0});
    for (auto &t : terms) t.bound = 0, t.missing = {1}, t.alike = t.local == t.round.size();
    CUDA(cudaMemsetAsync(totals, 0, allTotals * sizeof(Bin), c.stream));
    Bin *zeros = totals;
    auto trip = trips.begin();
    for (int a = 0; a < k; a++) {
      const bool travels = trip != trips.end() && trip->round == a;
      Mail mail{};
      if (travels) {
        auto kernel = trip->wired ? (trip->folds ? gridKernel<true, true> : gridKernel<false, true>) : trip->folds ? gridKernel<true, false> : gridKernel<false, false>;
        for (auto &step : trip->before) step(coins);
        mail = c.mail();
        kernel<<<dim3(trip->blocks, trip->grids.size()), 32 * WARPS, 0, c.stream>>>(trip->jobs, coins, zeros, grids, mail);
      }
      if (a == 0) rounds->open();
      if (travels) {
        c.await(mail, c.id);
        for (auto [term, variables] : trip->grids) std::fill_n(term->grid, GRID, Bin{0}), term->inGrid = variables;
        for (const Bin *grid = grids; auto [term, variables] : trip->grids)
          for (Bin &x : term->grid) x += *grid++;
        zeros += trip++->totals();
      }
      if (a == k - ceilLog2(c.cards)) joinCards();
      round(a);
    }
    finish();
  }
};

}  // namespace

INSTRUCTION(sumcheck) {
  return [sumcheck = std::make_shared<Sumcheck>(c, j)] { sumcheck->prove(); };
}
