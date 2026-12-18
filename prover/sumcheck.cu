// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "sumcheck" (spec/MACHINE.md, section 6).
//
// A summand stays on the card while it is large. Each trip to the card folds its operands by the coins since the last
// trip and brings back a grid (grids.cuh) for its next few rounds. Its last trip brings the operands themselves.
// All trips are planned while loading.
#include "sumcheck.h"

#include <immintrin.h>

#include <bit>
#include <cmath>
#include <cstring>
#include <deque>
#include <map>
#include <numeric>
#include <utility>

#include "forms.h"
#include "grids.cuh"
#include "product.h"
#include "rounds.h"
#include "sides.h"
#include "sum.h"
#include "views.h"

namespace {

using Poly = std::vector<Fe>;  // from X^0 up
constexpr int MAX_DEGREE = 2 * MAX_OPERANDS;

Fe evaluate(const Poly &f, Fe x) {
  Fe y = f.back();
  for (int e = f.size() - 1; e--;) y = mulAdd(y, x, f[e]);
  return y;
}

Fe oneOver(int n) {
  if (n < 0) return -oneOver(-n);
  int k = 0, rest = fieldSize() % n;
  while (k < n && (k * rest + 1) % n) k++;
  return narrow(fieldSize() / n * k + (k * rest + 1) / n);
}

// Entry i is the polynomial that is 1 at a grid's point i and 0 at the others.
const std::vector<Poly> &basis(int degree) {
  thread_local u128 primes[MAX_DEGREE + 1];
  thread_local std::vector<Poly> bases[MAX_DEGREE + 1];
  if (std::exchange(primes[degree], fieldSize()) != fieldSize()) bases[degree].clear();
  auto point = [](int i) { return i < 2 ? i : i - 1; };
  for (int i = bases[degree].size(); i <= degree; i++) {
    Poly &f = bases[degree].emplace_back(degree + 1);
    f[0] = {1};
    for (int root = 0; root <= degree; root++) {
      if (root == i || root == 2) continue;
      const Fe scale = i == 2 ? Fe{1} : oneOver(point(i) - point(root));
      for (int e = degree; e >= 0; e--) f[e] = scale * ((e ? f[e - 1] : Fe{}) - f[e] * Fe(point(root)));
    }
  }
  return bases[degree];
}

// The same at a coin. Most summands of a round ask for one of a few.
const Fe *basisAt(int degree, Fe r) {
  thread_local Fe coins[MAX_DEGREE + 1], values[MAX_DEGREE + 1][MAX_DEGREE + 1];
  if (std::exchange(coins[degree], r) != r)
    for (int x = 0; x <= degree; x++) values[degree][x] = evaluate(basis(degree)[x], r);
  return values[degree];
}

// A summand as the host sees it. Its variables are numbered in the order of their rounds.
struct Term {
  struct Factor {
    u64 has;
    int pow;
    bool secret;
    int mask;               // the number of its xi, or -1
    std::vector<Fe> table;  // after the last trip: over its variables among those at hand
  };
  std::vector<Factor> factors;
  std::vector<int> round;  // of each variable
  int local;               // the variables before the card's
  std::unique_ptr<IntegerRounds> integers;
  int side = -1;          // on which those run
  bool idle = false;      // All are, and it has no variables.
  bool empty = false;     // An operand is 0, so the others only have to be folded.
  bool inParts = false;   // Its secret is the sum of the cards' copies.
  std::vector<Step> forms;  // write lazy operands out
  // If each secret has one number throughout, the summand is a product of *parts*, one for its numbers and one for each run of dims.
  std::vector<Term *> parts;
  std::vector<std::vector<const Factor *>> madeOf;  // for each factor
  bool isPart = false;

  int bound;
  bool alike;  // on all cards
  Fe missing;  // the product of the coins of the rounds that it lacks
  std::vector<Fe> grid;
  bool merged;  // its grid is part of another summand's

  // Rounds of a dim's room past its live bits (spec/HIDING.md, section 6). The factors that have the dim are then multiples of 1 - X.
  std::map<int, u32> vacant;
  std::vector<Fe> shrunk;  // each factor's product of 1 - coin, until its table takes it
  Fe shrink, claim;        // the product over all factors; the last polynomial at its coin, without either product
  bool claimed;

  Poly vacantPolynomial(u32 which, const Rounds *masks) const {
    Poly h{masks ? Fe{1} : claim};
    for (size_t o = 0; o < factors.size(); o++)
      for (int n = factors[o].pow; n--;) {
        const Fe v = masks ? factors[o].table[0] : Fe{1}, xi = masks && factors[o].mask >= 0 ? masks->xi(factors[o].mask) : Fe{};
        const Fe factor[3] = {v, (which >> o & 1 ? -v : Fe{}) - xi, xi};
        Poly next(h.size() + 2);
        for (size_t e = 0; e < h.size(); e++)
          for (int x = 0; x < 3; x++) next[e + x] += h[e] * factor[x];
        while (next.size() > 1 && next.back() == Fe{}) next.pop_back();
        h = next;
      }
    return h;
  }

  // Before its first round.
  Fe total() const {
    const Poly g = polynomial(bound < local ? round[bound] : -1, nullptr);
    return bound < local ? g[0] + evaluate(g, {1}) : g[0];
  }

  void shrinkBy(u32 which, Fe r) {
    for (size_t o = 0; o < factors.size(); o++)
      if (which >> o & 1) shrunk[o] *= Fe{1} - r;
    shrink = {1};
    for (size_t o = 0; o < factors.size(); o++)
      for (int n = factors[o].pow; n--;) shrink *= shrunk[o];
  }

  void applyShrinking() {
    for (size_t o = 0; o < factors.size(); o++)
      for (Fe &x : factors[o].table) x *= shrunk[o];
    std::ranges::fill(shrunk, Fe{1}), shrink = {1};
  }

  bool has(int a) const { return bound < round.size() && round[bound] == a; }
  // The unbound variables, from bit 0 on. The card's come only after the others.
  u64 atHand() const { return (1ull << ((bound < local ? local : round.size()) - bound)) - 1; }
  bool onCards() const { return local < round.size(); }
  bool inIntegers() const { return integers && bound < integers->rounds; }
  int degree(int variable) const {
    int d = 0;
    for (auto &f : factors) d += f.pow * (f.has >> variable & 1);
    return d;
  }

  // Round a's polynomial, but for the missing variables. The masks matter only in the last round.
  Poly polynomial(int a, const Rounds *masks) const {
    return inIntegers() ? integers->message() : grid.empty() ? fromTables(a, masks) : fromGrid();
  }

  Poly fromGrid() const {
    int side = degree(bound) + 1, corners = 1, corner[1 << MAX_STEP] = {};
    for (int v = bound + 1, unit = side; unit < grid.size(); unit *= degree(v++) + 1, corners *= 2)
      for (int i = 0; i < corners; i++) corner[corners + i] = corner[i] + unit;
    Poly h(side);
    Fe values[MAX_DEGREE + 1];
    for (int x = 0; x < side; x++) {
      values[x] = grid[x];
      for (int i = 1; i < corners; i++) values[x] += grid[corner[i] + x];
    }
    const auto &all = basis(side - 1);
    for (int e = 0; e < side; e++) {
      Acc sum;
      for (int x = 0; x < side; x++) sum.add(values[x], all[x][e]);
      h[e] = sum.value();
    }
    return h;
  }

  Poly fromTables(int a, const Rounds *masks) const {
    const Factor *varying[MAX_DEGREE];
    int count = 0, d = 0;
    Fe scale{1};
    for (auto &f : factors)
      for (int n = f.pow; n--;)
        if (f.table.size() > 1 || (masks && f.mask >= 0)) varying[count++] = &f;
        else scale *= f.table[0];
    if (!count) return {scale};

    std::vector<Acc> sum(2 * count + 1);
    for (u64 place = 0; place <= atHand(); place += 2) {
      Fe product[2 * MAX_DEGREE + 1];
      d = 0, product[0] = {1};
      for (int n = 0; n < count; n++) {
        const Factor &f = *varying[n];
        const Fe *pair = &f.table[_pext_u64(place, f.has >> bound)];
        int rise = has(a) && f.has >> bound & 1;
        Fe factor[3] = {pair[0], pair[rise] - pair[0]};
        if (masks && f.mask >= 0) rise = 2, factor[2] = masks->xi(f.mask), factor[1] -= factor[2];
        if (n == count - 1) {
          for (int e = 0; e <= d; e++)
            for (int x = 0; x <= rise; x++) sum[e + x].add(product[e], factor[x]);
        } else if (n == 0) {
          std::copy_n(factor, 3, product);
        } else {
          for (int e = d + rise; e >= 0; e--) {
            Acc next;
            for (int x = std::max(0, e - d); x <= std::min(rise, e); x++) next.add(product[e - x], factor[x]);
            product[e] = next.value();
          }
        }
        d += rise;
      }
    }
    Poly h(d + 1);
    for (int e = 0; e <= d; e++) h[e] = sum[e].value() * scale;
    return h;
  }

  void bind(Fe r) {
    if (inIntegers()) {
      integers->bind(r);
    } else if (merged) {
    } else if (grid.empty()) {
      for (auto &f : factors) {
        auto &t = f.table;
        if (~f.has >> bound & 1) continue;
        for (size_t i = 0; i < t.size(); i += 2) t[i / 2] = mulAdd(r, t[i + 1] - t[i], t[i]);
        t.resize(t.size() / 2);
      }
    } else {
      int side = degree(bound) + 1;
      const Fe *weight = basisAt(side - 1, r);
      for (size_t i = 0; i * side < grid.size(); i++) {
        Acc sum;
        for (int x = 0; x < side; x++) sum.add(weight[x], grid[i * side + x]);
        grid[i] = sum.value();
      }
      grid.resize(grid.size() / side);
    }
    bound++;
  }
};

// ---- Planning

// Adds a dim above the others, or lengthens the top one if the strides allow it.
void addDim(Array &a, i64 stride, i64 n, int shift) {
  if (n == 1 || !stride) return;
  if (a.dims) {
    Array::Dim top = a.dim[a.dims - 1];
    if (top.shift + top.bits == shift && top.n == 1ll << top.bits && top.n * top.stride == stride && n * top.n < 1ll << 32)
      a.dims--, stride = top.stride, n *= top.n, shift = top.shift;
  }
  REQUIRE(a.dims < MAX_DIMS && n < 1ll << 32);
  a.dim[a.dims++] = {stride, u32(n), u16(shift), u16(ceilLog2(n))};
}

// One past the last place that isn't padding.
i64 extent(const Array &a) { return a.dims ? i64(a.dim[a.dims - 1].n) << a.dim[a.dims - 1].shift : 1; }

u64 variablesOf(const Array &a) {
  u64 has = 0;
  for (int d = 0; d < a.dims; d++) has |= ((1ull << a.dim[d].bits) - 1) << a.dim[d].shift;
  return has;
}

i64 strideOf(const Array &a, int variable) {
  i64 entry;
  a.locate(1ull << variable, entry);
  return entry;
}

// Whether each digit of four neighbouring entries fills a word.
bool inWords(const Array &a) {
  size_t steps = (size_t)a.p | a.digitStride | a.dim[0].n;
  for (int d = 1; d < a.dims; d++) steps |= a.dim[d].stride;
  return a.digits && !a.bf16 && a.dim[0].stride == 1 && steps % 4 == 0;
}

template <class Job> struct Launch {
  std::vector<Job> list;
  Jobs<Job> jobs;
  int blocks = 0;

  void add(Job job, i64 itsBlocks) {
    job.firstBlock = blocks, job.blocks = itsBlocks, blocks += itsBlocks;
    list.push_back(job);
  }
  int upload(Card &c, bool waits) {
    std::vector<uint4> pieces;
    std::vector<u16> places, ofBlock;
    std::vector<u32> starts{0};
    REQUIRE(list.size() < 1 << 16);
    for (const Job &job : list) {
      for (u16 i = 0; i < sizeof(Job) / 16; i++)
        if (const uint4 x = ((const uint4 *)&job)[i]; x.x | x.y | x.z | x.w) pieces.push_back(x), places.push_back(i);
      ofBlock.insert(ofBlock.end(), job.blocks, starts.size() - 1), starts.push_back(pieces.size());
    }
    if (blocks && !c.sizing) jobs = {c.jobs(pieces), c.constant(places), c.constant(starts), c.constant(ofBlock), waits};
    list = std::vector<Job>();
    return blocks;
  }
  template <class... Args> void run(Card &c, void (*kernel)(Jobs<Job>, Args...), int threads, Args... args) const {
    if (blocks) c.launchEarly(kernel, blocks, threads, 0, jobs, args...);
  }
};

struct Trip {
  struct Result {
    Term *term;
    int grid, points;           // among the totals; no points if it is merged
    std::vector<Array> tables;  // if it is the summand's last trip
  };
  int round;
  const Fe *tablesFrom, *tablesTo;
  std::vector<std::function<void()>> integerFolds;
  Launch<FoldJob> folds;
  Launch<CellJob> bySmall, byCell;
  Launch<PointJob> byPoint, byPair;
  Totals totals{};
  std::vector<Result> results;
};

struct Workspace {
  PinnedElements tables, grids;
  unsigned long long *zeros = nullptr;  // for the track and for each side: a counter, then the limbs of the totals
  size_t capacity = 0;
  int side = -1;  // of the summand that is being loaded

  Totals totals(int n) {
    Fe *out = grids.atLeast(n + 1);
    if (capacity < grids.capacity) {
      capacity = grids.capacity;
      const size_t bytes = (1 + Sides::COUNT) * 3 * capacity * sizeof *zeros;
      CUDA(cudaFree(zeros));
      CUDA(cudaMalloc(&zeros, bytes));
      CUDA(cudaMemset(zeros, 0, bytes));
      CUDA(cudaStreamSynchronize(0));
    }
    unsigned long long *own = zeros + (1 + side) * 3 * capacity;
    return {own + 1, (u32 *)own, out, n};
  }
};

// A summand's operands on the card, as the trips so far leave them.
struct Resident {
  Term *term;
  std::vector<Array> arrays;
  int folded = 0;   // variables that the arrays have lost
  int covered = 0;  // variables that the host can bind without another trip
  bool home = false;
  i64 places = 0;  // before any fold
  int due = 0;     // the round by which it must be home: the cards' first, or the last

  int left() const { return term->local - folded; }
  int boundBefore(int a) const { return std::lower_bound(term->round.begin(), term->round.end(), a) - term->round.begin(); }
  // A vacant round before its first needs its total, and so its first grid.
  int wanted() const { return term->isPart ? 0 : term->vacant.empty() || !term->local || term->empty ? MAX_ROUNDS : term->vacant.begin()->first; }
  int askedBefore(int a) const { return std::max<int>(boundBefore(a), wanted() < a); }
  int side(int variable) const { return term->degree(folded + variable) + 1; }

  // The fewest dims of which all the operands' are made.
  std::vector<Array::Dim> dims() const {
    std::vector<Array::Dim> all;
    for (u16 shift = 0; shift < left(); shift += all.back().bits) {
      i64 n = INT64_MAX;
      for (auto &a : arrays)
        for (auto &x : a.dim)
          if (shift < x.shift + x.bits) n = std::min<i64>(n, shift < x.shift ? 1ll << (x.shift - shift) : ceilDiv(x.n, 1ll << (shift - x.shift)));
      all.push_back({0, u32(n), shift, u16(ceilLog2(n))});
    }
    return all;
  }

  i64 cells(int variables) const {
    i64 places = 1ll << left();
    for (auto &a : arrays)
      if (variablesOf(a) >> (left() - 1)) places = std::min(places, extent(a));
    return ceilDiv(places, 1 << variables);
  }
};

// Our prices for a grid.
struct Price {
  static constexpr double TRIP = 22, HIDDEN_TRIP = 6, NEVER = 1e12;  // A trip is hidden if rounds in integers wait anyway.
  static constexpr double CELL_DELAYS[] = {0, 3, 7, 18};             // by degree; a trip pays the longest

  // The least degree that the cells of these variables have on some line, or 0 if there is no line.
  static int cellDegree(const Term &t, int first, int variables) {
    if (variables > 2 || t.degree(first) > 4 || t.degree(first + variables - 1) > 4) return 0;
    const u64 all = (1 << variables) - 1;
    int least = 4;
    for (int line = first + variables; line < t.local; line++) {
      int degree = 0;
      for (auto &f : t.factors)
        if (const u64 own = f.has >> first & all; own && f.has >> line & 1) degree += own == all ? f.pow : 4;
      if (degree) least = std::min(least, degree);
    }
    return least % 4;
  }

  double time = NEVER;
  bool byCell = false;

  Price(const Resident &s, int first, int variables, int mostDegree) {
    const Term &t = *s.term;
    if (variables > MAX_STEP) return;
    const double places = std::ldexp(s.places, -first), cells = std::ldexp(places, -variables);
    const int operands = std::ranges::count_if(t.factors, [&](auto &f) { return f.has % (1ull << t.local) >> first; });
    double points = 1;
    for (int v = 0; v < variables; v++) points *= t.degree(first + v) + 1;
    if (points > POINT_THREADS) return;
    time = cells * points * operands * (6 + 2 * variables) * 1e-6;
    if (const int degree = cellDegree(t, first, variables); degree && degree <= mostDegree) {
      const double own = (cells * (degree < 3 ? 30 * degree : 200) + std::min(cells, 4096.) * 200) * 1e-6 + (int(points) % 5 ? 0 : 25);
      byCell = own < time || cells > 1 << 18, time = byCell ? own : time;
    } else if (cells > 1 << 18) {
      time *= 3;  // It also reads memory badly.
    }
    time += places * 20e-6 + points * 0.03 + 0.2;
  }
};

class Planner {
  Card &c;
  int homeVariables;  // the most that the host binds from the operands themselves
  Fe *nextTable;
  Trip *trip;
  std::vector<std::pair<const Resident *, int>> gridded;  // on this trip
  struct Choice {
    CellJob job;
    i64 lines, below, inCell, inThread;  // "below" of the lines lie closer than a line's cells; the rest counts instructions
  };
  std::vector<std::vector<Choice>> choices;  // for each summand that goes by cells on this trip
  bool balance = c.option("balance", "0") != "0";

  void fold(Resident &s, int variables, bool home) {
    for (size_t o = 0; o < s.arrays.size(); o++) {
      Array &a = s.arrays[o], out{.p = a.p, .pow = a.pow};
      FoldJob job{.in = {.p = a.p, .digitStride = a.digitStride, .digits = a.digits, .bf16 = a.bf16}, .columns = 1, .home = home};
      bool inProduct = s.term->integers && (a.digits || (!s.folded && s.term->integers->folds(o)));
      REQUIRE(inProduct || std::popcount(variablesOf(a) % (1 << variables)) <= MAX_STEP);
      for (int v = 0; v < variables && !inProduct; v++)
        if (variablesOf(a) >> v & 1) job.round[job.variables++] = s.term->round[s.folded + v];
      bool moves = job.variables || inProduct || home;
      if (!moves) out.digits = a.digits, out.digitStride = a.digitStride, out.bf16 = a.bf16;
      // A later dim that is the fastest in memory stays so.
      int fastest = std::ranges::find_if(a.dim, [&](auto &x) { return !inProduct && x.stride == 1 && x.shift >= variables; }) - a.dim;
      i64 size = job.abreast = fastest < a.dims ? a.dim[fastest].n : 1, rows = 0;
      for (int d = 0; d < a.dims; d++) {
        Array::Dim x = a.dim[d];
        if (d == fastest) {
          addDim(out, 1, x.n, x.shift - variables);
          continue;
        }
        i64 n = ceilDiv(x.n, 1 << std::max(variables - x.shift, 0));
        addDim(out, moves ? size : x.stride, n, std::max(x.shift - variables, 0));
        size *= n;
        if (x.shift < variables) addDim(job.in, x.stride, x.n, std::popcount(variablesOf(job.in))), job.columns = n;
        else if (rows && job.rows[rows - 1].n * job.rows[rows - 1].stride == x.stride) job.rows[rows - 1].n *= x.n;
        else job.rows[rows++] = {x.stride, x.n};
      }
      if (rows) job.rows[rows - 1].n = 0;
      // Summands often share an operand.
      auto twin = std::ranges::find_if(trip->folds.list, [&](const FoldJob &x) {
        return x.home == home && x.variables == job.variables && x.threads == size << (x.variables - x.inThread) &&
               !memcmp(x.round, job.round, sizeof x.round) && !memcmp(&x, &job, offsetof(FoldJob, out));
      });
      if (inProduct) {
        out.p = home ? std::exchange(nextTable, nextTable + size) : c.scratch<Fe>(size);
        s.term->integers->willFold(o, (Fe *)out.p);
        trip->integerFolds.push_back([integers = s.term->integers.get(), o, p = out.p] { integers->fold(o, (Fe *)p); });
      } else if (moves && twin != trip->folds.list.end()) {
        out.p = twin->out;
      } else if (moves) {
        out.p = home ? std::exchange(nextTable, nextTable + size) : c.scratch<Fe>(size);
        REQUIRE(size < 1ll << 31);
        job.out = (Fe *)out.p;
        job.inThread = std::min({2, job.variables, int(a.dim[0].bits)});
        job.threads = size << (job.variables - job.inThread);
        const Array::Dim low = job.in.dim[0];
        job.flat = job.variables == 2 && job.inThread == 2 && job.in.dims == 1 && job.abreast == 1 && low.stride == 1 && low.n % 4 == 0 && rows <= 1 && (!rows || job.rows[0].stride == low.n);
        trip->folds.add(job, std::min<i64>(ceilDiv(job.threads, FOLD_THREADS), 8 * c.sms));
      }
      a = out;
    }
    s.folded += variables;
  }

  // Where a summand's next grid goes among the totals. Those with the same rounds so far and degrees add up on the card.
  int placeGrid(const Resident &s, int variables) const {
    for (auto [other, grid] : gridded) {
      const int *rounds = s.term->round.data();
      bool same = other->folded == s.folded && other->covered == s.folded + variables && other->term->onCards() == s.term->onCards() &&
                  std::equal(rounds, rounds + other->covered, other->term->round.data());
      same = same && s.term->vacant.empty() && other->term->vacant.empty() && !s.term->isPart && !other->term->isPart;
      for (int v = 0; v < variables; v++) same = same && other->side(v) == s.side(v);
      if (same && !balance) return grid;
    }
    return trip->totals.n;
  }

  // Lists the dims that can be the threads' line, if there are any.
  bool gridByCell(const Resident &s, int variables) {
    std::vector<Choice> found;
    const int side[2] = {s.side(0), variables == 2 ? s.side(1) : 1};
    std::vector<Array::Dim> dims = s.dims();
    Array::Dim edge = dims[dims[0].bits < variables];
    for (auto &x : dims) {
      int inCell = std::clamp<int>(variables - x.shift, 0, x.bits);
      x.n = ceilDiv(x.n, 1 << inCell), x.shift += inCell, x.bits -= inCell;
    }
    const Array &largest = *std::ranges::max_element(s.arrays, {}, [](auto &a) { return std::pair(std::popcount(variablesOf(a)), a.digits); });
    std::ranges::stable_sort(dims, {}, [&](auto &x) { return (u64)strideOf(largest, x.shift) - 1; });  // neighbours read neighbours
    for (auto &line : dims) {
      CellJob job{.line = line, .edgeMask = (1ull << (edge.shift + edge.bits)) - 1, .edge = u64(edge.n) << edge.shift,
                  .variables = variables, .side = {side[0], side[1]}, .out = placeGrid(s, variables)};
      auto take = [&](bool onLine, bool varies) {
        for (Array a : s.arrays) {
          a.varies = variablesOf(a) % (1 << variables);
          if ((variablesOf(a) >> (line.shift + line.bits - 1) & 1) == onLine && bool(a.varies) == varies)
            for (int copies = varies ? a.pow : 1; copies--;) job.in[job.operands++] = a;
        }
        return job.operands;
      };
      const int degree = job.degree = take(true, true);
      job.onLine = take(true, false);
      int late = take(false, true) - job.onLine;
      take(false, false);
      if (!degree || degree > 3 || std::any_of(job.in, job.in + degree, [&](auto &a) { return a.varies + 1 < 1 << variables; })) continue;

      i64 lines = 1, below = 1;
      for (auto &x : dims) lines *= &x == &line ? 1 : x.n, below *= &x < &line ? x.n : 1, job.start[job.dims++] = x;
      job.along = &line - dims.data();
#ifdef LONG
      job.squares = variables == 2 && degree == 3 && job.onLine == 3 && s.arrays[0].p == job.in[0].p && !s.term->factors[0].secret && !job.in[0].digits &&
                    !job.in[1].digits && job.in[0].pow == 1 && job.in[1].pow == 2 && variablesOf(job.in[0]) == variablesOf(job.in[1]);
#endif
      for (int o = 0; o <= degree; o++) job.lineStride[o] = strideOf(job.in[o], line.shift);
      for (int o = 0; o < degree; o++)
        for (int v = 0; v < variables; v++) job.cornerStride[o][v] = strideOf(job.in[o], v);
      int inCell = (degree == 1 ? 500 : degree == 2 ? 900 : 3500) + 300 * (job.onLine - degree);
      for (int o = 0; o < degree; o++) job.inWords[o] = variables == 2 && inWords(job.in[o]), inCell += (job.inWords[o] ? 70 : 250) * job.in[o].digits;
#ifdef LONG
      const Array &weight = job.in[2];
      job.small = !DRAWN_PRIME && degree == 2 && job.inWords[0] && job.in[0].digits <= 3 && !job.in[1].digits && edge.n % 4 == 0 && edge.bits >= 2 &&
                  (job.onLine == 2 || (job.onLine == 3 && !weight.digits && weight.pow == 1)) && lines * line.n >= (c.toy() ? 16 : 1 << 18);
#endif
      found.push_back({job, lines, below, job.small ? 450 : inCell, 3000 + 1500 * late});
    }
    if (!found.empty()) choices.push_back(found);
    return !found.empty();
  }

  // All threads get about the same work, and as much as one wave of blocks needs.
  // Past a limit there are more waves, which even out what the count misses.
  void shareBlocks() {
    const i64 wave = CELL_BLOCKS * c.sms - std::min(trip->byPoint.blocks, c.sms) / 2;
    auto stepFor = [](const Choice &x, i64 time) { return ceilDiv(x.job.line.n, std::max<i64>((time - x.inThread) / x.inCell, 1)); };
    auto blocksFor = [&](const Choice &x, i64 time) { return ceilDiv(x.lines * stepFor(x, time), CELL_THREADS); };
    auto work = [&](const Choice &x, i64 time) {
      const i64 step = stepFor(x, time), own = x.inThread + ceilDiv(x.job.line.n, step) * (x.inCell + 300 * (x.below * step < 8));
      return blocksFor(x, time) * (step > 1 ? std::max(own, time) : own);
    };
    auto best = [&](auto &all, i64 time) { return &*std::ranges::min_element(all, {}, [&](auto &x) { return work(x, time); }); };
    i64 time = 5000;
    for (; time < 48000; time += time / 16) {
      i64 total = 0;
      for (auto &all : choices) total += work(*best(all, time), time);
      if (total <= wave * time) break;
    }
    std::ranges::stable_sort(choices, {}, [&](auto &all) { return -best(all, time)->job.degree; });
    for (auto &all : std::exchange(choices, {})) {
      const Choice &x = *best(all, time);
      CellJob job = x.job;
      job.step = job.start[job.along].n = stepFor(x, time), job.threads = x.lines * job.step;
      for (i64 &stride : job.lineStride) stride *= job.step;
      REQUIRE(x.lines * job.step < 1 << 30);
      (job.small ? trip->bySmall : trip->byCell).add(job, blocksFor(x, time));
    }
  }

  void gridByPoint(const Resident &s, PointJob job) {
    for (auto &a : s.arrays)
      if (a.dims) job.in[job.operands] = a, job.in[job.operands++].varies = variablesOf(a);
    for (auto &a : s.arrays)
      if (!a.dims) job.in[job.operands + job.constants++] = a;
    job.cells = s.cells(job.variables), job.out = placeGrid(s, job.variables);
    auto plain = [&](const Array &a) { return a.dims == 1 && a.pow == 1 && a.dim[0].stride == 1 && !a.dim[0].shift && a.dim[0].n == 2 * job.cells; };
    if (job.variables == 1 && job.operands > 4 && job.cells >= 256 && std::ranges::all_of(s.arrays, plain))
      return trip->byPair.add(job, std::min<i64>(ceilDiv(job.cells, 8 * CELL_THREADS), 3 * c.sms));
    trip->byPoint.add(job, std::min<i64>(ceilDiv(job.cells, POINT_THREADS / job.points), 4 * c.sms));
  }

  void upload() {
    trip->totals = totalsFor(c, trip->totals.n);
    trip->folds.upload(c, true);
    int &blocks = trip->totals.blocks;
    shareBlocks(), blocks = trip->bySmall.upload(c, true);
    blocks += trip->byCell.upload(c, !blocks);
    blocks += trip->byPoint.upload(c, !blocks);
    blocks += trip->byPair.upload(c, !blocks);
  }

  // From a trip to the next. All summands keep in step, and cells have at most this degree.
  struct Leg {
    int next, degree;
    double time = Price::NEVER;  // to the end
  };

  // The best leg from each round on.
  std::vector<Leg> route(const std::vector<Resident> &all, int k) const {
    std::vector<Leg> legs(k + 1);
    legs[k].time = 0;
    for (int round = k; round--;) {
      bool hidden = false;
      for (auto &s : all)
        for (int stop : s.term->integers ? s.term->integers->stops : std::vector<int>()) hidden |= s.term->round[stop] == round;
      for (int degree = 0; degree < 4; degree++)
        for (int next = round + 1; next <= k; next++) {
          double time = hidden ? Price::HIDDEN_TRIP : Price::TRIP + Price::CELL_DELAYS[degree];
          for (auto &s : all) {
            const int first = s.boundBefore(round), end = s.askedBefore(next), left = s.term->local - first;
            if (first < s.covered) time += end > s.covered ? Price::NEVER : 0;
            else if (!first && round > s.wanted() && left > homeVariables) time += end > 1 || next > s.due ? Price::NEVER : 0;
            else if (left <= homeVariables || round >= s.due) time += (next == k) * std::ldexp(0.08 * s.arrays.size(), left);
            else if (next > s.due) time += Price::NEVER;
            else if (first < end) time += Price(s, first, end - first, degree).time;
          }
          if (time >= Price::NEVER) break;
          if (time + legs[next].time < legs[round].time) legs[round] = {next, degree, time + legs[next].time};
        }
    }
    REQUIRE(legs[0].time < Price::NEVER);
    return legs;
  }

  void visit(Resident &s, Leg leg) {
    const int first = s.boundBefore(trip->round);
    if (s.home || first < s.covered) return;
    PointJob job{.variables = s.askedBefore(leg.next) - first, .points = 1};
    s.home = s.term->local - first <= homeVariables || trip->round >= s.due;
    if (!s.home && !job.variables) return;
    fold(s, first - s.folded, s.home);
    if (s.home) return trip->results.push_back({s.term, 0, 0, s.arrays});

    for (int v = 0; v < job.variables; v++) job.points *= job.side[v] = s.side(v);
    if (!Price(s, first, job.variables, leg.degree).byCell || !gridByCell(s, job.variables)) gridByPoint(s, job);
    const int grid = placeGrid(s, job.variables), points = grid < trip->totals.n ? 0 : job.points;
    trip->results.push_back({s.term, grid, points});
    trip->totals.n += points;
    s.covered = s.folded + job.variables;
    gridded.emplace_back(&s, grid);
  }

 public:
  std::vector<Trip> trips;

  Planner(Card &c, std::vector<Resident> all, int k) : c(c) {
    homeVariables = DRAWN_PRIME ? std::max(0, 6 - ceilLog2(all.size())) : std::max(4, 7 - ceilLog2(all.size()));
    nextTable = c.state<Workspace>().tables.atLeast(all.size() * MAX_OPERANDS << std::max(homeVariables, 1));
    for (auto &s : all) REQUIRE(!s.term->integers || s.term->round[0] < s.wanted());
    for (auto &s : all) s.places = s.left() ? s.cells(0) : 1, s.due = k - (s.term->isPart ? ceilLog2(c.cards) : std::max<int>(1, s.term->round.size() - s.term->local));
    const std::vector<Leg> legs = route(all, k);
    for (int round = 0; round < k; round = legs[round].next) {
      trip = &trips.emplace_back(Trip{round, nextTable});
      gridded.clear();
      std::ranges::stable_sort(all, {}, [&](auto &s) { return s.boundBefore(round) - s.term->local; });  // the largest first
      for (auto &s : all) visit(s, legs[round]);
      trip->tablesTo = nextTable, upload();
      if (trip->results.empty()) trips.pop_back();
    }
  }
};

// ---- Running

void depart(Card &c, const Trip &trip, const std::vector<Fe> &r, Mail mail) {
  for (auto &fold : trip.integerFolds) fold();
  Coins coins;
  std::copy(r.begin(), r.end(), coins.r);
  u32 *foldPosts = trip.totals.blocks ? nullptr : trip.totals.counter;
  trip.folds.run(c, foldKernel, FOLD_THREADS, coins, foldPosts, mail);
#ifdef LONG
  trip.bySmall.run(c, cellKernel<true>, CELL_THREADS, trip.totals, mail);
#endif
  trip.byCell.run(c, cellKernel<false>, CELL_THREADS, trip.totals, mail);
  trip.byPoint.run(c, pointKernel, POINT_THREADS, trip.totals, mail);
  trip.byPair.run(c, pairKernel, CELL_THREADS, trip.totals, mail);
  if (!trip.totals.blocks && !trip.folds.blocks) postKernel<<<1, 1, 0, c.stream>>>(mail);
}

// Works out where everything goes while the trip is still under way.
void arrive(Card &c, const Trip &trip, Mail mail) {
  std::vector<std::pair<Fe *, const Fe *>> moves;
  for (auto &[term, grid, points, tables] : trip.results) {
    term->grid.resize(points), term->merged = !points && tables.empty();
    for (int i = 0; i < points; i++) moves.emplace_back(&term->grid[i], trip.totals.out + grid + i);
    for (size_t o = 0; o < tables.size(); o++) {
      auto &f = term->factors[o];
      const u64 own = term->bound < term->local ? f.has >> term->bound & term->atHand() : 0;
      f.table.assign(1 << std::popcount(own), Fe{});
      for (i64 i = 0, entry; i < f.table.size(); i++)
        if (tables[o].locate(_pdep_u64(i, own), entry)) moves.emplace_back(&f.table[i], (const Fe *)tables[o].p + entry);
    }
  }
  c.await(mail, c.id);
  for (size_t i = 0; i < moves.size(); i += 2) __builtin_prefetch(moves[i].second);
  for (auto [to, from] : moves) *to = *from;
}

// Before the card's rounds, every card's one value of an operand becomes a table that all threads hold.
void joinCards(Card &c, std::vector<Term> &terms) {
  std::vector<std::vector<Fe> *> tables;
  std::vector<Fe> mine;
  for (auto &t : terms)
    if (!std::exchange(t.alike, !t.inParts))
      for (auto &f : t.factors)
        if (f.has >> t.local) tables.push_back(&f.table), mine.push_back(f.table[0]);
  std::vector<Fe> all = gatherOnHost(c, mine);
  for (auto table : tables) table->clear();
  for (size_t i = 0; i < all.size(); i++) tables[i % tables.size()]->push_back(all[i]);
}

Resident read(Card &c, const Summand &summand, int k, Term &term, std::vector<bool> &masked) {
  Resident s{&term};
  int secrets = 0;
  bool onCards = false;
  REQUIRE(summand.operands.size() <= MAX_OPERANDS && summand.dims.size() <= MAX_DIMS);
  for (auto &x : summand.operands) {
    int digits = x.view.b->kind == Buffer::Int ? x.view.b->digits : x.view.form != nullptr;
    REQUIRE(digits < 16);
    s.arrays.push_back({.p = x.view.p, .digitStride = digits ? x.view.b->n : 0, .digits = (i8)digits, .bf16 = x.view.b->bf16, .pow = x.pow});
    secrets += x.secret * x.pow, onCards |= x.view.dependsOnCard(), term.inParts |= c.attached<InParts>(*x.view.b).is;
  }
  for (int d = summand.dims.size(); d--;) {
    auto [n, at, bits] = summand.dims[d];
    for (int b = ceilLog2(n); b < bits; b++)
      for (size_t o = 0; o < s.arrays.size(); o++) term.vacant[at + b] |= u32(summand.operands[o].view.stride(d) != 0) << o;
    for (size_t o = 0; o < s.arrays.size(); o++) addDim(s.arrays[o], summand.operands[o].view.stride(d), n, term.round.size());
    for (int b = 0; b < ceilLog2(n); b++) term.round.push_back(at + b);
  }
  term.local = term.round.size();
  for (int a = k - ceilLog2(c.cards); onCards && a < k; a++) term.round.push_back(a);
  for (size_t o = 0; o < s.arrays.size(); o++) {
    auto &x = summand.operands[o];
    u64 has = variablesOf(s.arrays[o]) | u64(x.view.dependsOnCard() ? c.cards - 1 : 0) << term.local;
    int mask = x.secret && secrets > 1 ? std::count(masked.begin(), masked.end(), true) : -1;
    term.factors.push_back({has, x.pow, x.secret, mask});
    if (x.secret) masked.push_back(mask >= 0);
  }
  for (int v = 0, last = -1; v < term.round.size(); last = term.round[v++])
    REQUIRE(term.round[v] > last && term.round[v] < k && (term.degree(v) > 0 || c.batch >= 0));
  return s;
}

struct Parts {
  std::deque<Term> all;
  std::map<std::vector<i64>, Term *> known;
  Throughout numbers;

  // Declines if a secret varies, or a weight ties long dims together.
  bool take(Card &c, const Summand &whole, int k, Term &term, std::vector<Resident> &residents) {
    const int n = whole.dims.size();
    std::vector<int> top(n);  // the first dim of its run
    std::iota(top.begin(), top.end(), 0);
    for (auto &x : whole.operands) {
      if (x.secret ? !x.view.b->each || !Offers<bool, const View &>::first(c, x.view) : x.view.b->kind != Buffer::Field || x.view.form || x.view.l) return false;
      for (int d = n, low = 0; d-- && !x.secret;)
        if (x.view.stride(d)) low = std::max(low, d), std::for_each(&top[d], &top[low] + 1, [&](int &t) { t = std::min(t, d); });
    }
    if (std::ranges::none_of(whole.operands, &Summand::Operand::secret)) return false;
    std::vector<i64> sizes(n, 1);
    for (int d = 0; d < n; d++)
      if ((sizes[top[d] = top[top[d]]] *= whole.dims[d].n) > 1 << 19 || whole.dims[d].bits) return false;

    term.madeOf.resize(whole.operands.size());
    for (int first = -1, end = 0; first < n; first = end) {
      while (first >= 0 && end < n && top[end] == first) end++;
      Summand part = whole;
      std::vector<i64> key;
      std::vector<std::pair<int, int>> uses;
      auto add = [&](const void *p, std::vector<i64> s, int pow, const View &from = {}) {
        key.insert(key.end(), {(i64)from.b, from.o, from.c, pow}), key.insert(key.end(), s.begin(), s.end()), part.operands.push_back({fieldView((const Fe *)p, s), false, pow});
      };
      part.dims.assign(whole.dims.begin() + std::max(first, 0), whole.dims.begin() + end), part.operands.clear();
      for (int o = 0; auto &x : whole.operands) {
        std::vector<i64> s(n);
        for (int d = 0; d < n; d++) s[d] = x.secret ? 0 : x.view.stride(d);
        const int has = std::ranges::find_if(s, std::identity()) - s.begin();
        if ((has < n ? top[has] : -1) == first) {
          if (x.secret) numbers.emplace_back(x.view, c.scratch<Fe>(1));
          uses.emplace_back(o, part.operands.size()), add(x.secret ? numbers.back().second : x.view.p, {s.begin() + std::max(first, 0), s.begin() + end}, x.pow, x.view);
        }
        o++;
      }
      for (int d = first; d >= 0 && d < end; d++) {  // A secret is 0 past the dim's end.
        int pow = 0;
        for (int o = 0; auto &x : whole.operands)
          if (o++; x.secret && x.view.stride(d)) pow += x.pow, uses.emplace_back(o - 1, part.operands.size());
        std::vector<i64> s(end - first);
        if (const i64 size = whole.dims[d].n; (s[d - first] = pow > 0)) add(c.constant(std::vector<Fe>(size, Fe{1})), s, size & (size - 1) ? pow : 1);
        key.insert(key.end(), {whole.dims[d].n, whole.dims[d].at});
      }
      Term *&own = known[key];
      if (std::vector<bool> none; !own) own = &all.emplace_back(), own->isPart = true, residents.push_back(read(c, part, k, *own, none));
      term.parts.push_back(own);
      for (auto [o, factor] : uses) term.madeOf[o].push_back(&own->factors[factor]);
    }
    return true;
  }

  // A part's claim is its total, and then its last polynomial at the coin. Its weight comes from all summands that have it.
  void add(const std::vector<Term> &terms, int a, Poly &h, Acc *total) {
    for (Term &p : all) p.claim = a ? p.claim : p.total(), p.missing = {};
    for (auto &t : terms) {
      Fe weight = t.missing;
      Term *due = nullptr;
      for (Term *p : t.parts) p->has(a) ? void(due = p) : void(weight *= p->claim);
      if (due) due->missing += weight;
    }
    for (Term &p : all) {
      if (!p.has(a)) continue;
      p.shrunk = p.polynomial(a, nullptr), h.resize(std::max(h.size(), p.shrunk.size()));
      for (size_t e = 0; e < p.shrunk.size(); e++) total[e].add(p.missing, p.shrunk[e]);
    }
  }

  void bind(int a, Fe r) {
    for (Term &p : all)
      if (p.has(a)) p.claim = evaluate(p.shrunk, r), p.bind(r);
  }

  static void join(Term &t) {
    for (size_t o = 0; o < t.madeOf.size(); o++) {
      t.factors[o].table = {Fe{1}}, t.merged = false;
      for (auto *f : t.madeOf[o]) t.factors[o].table[0] *= f->table[0];
    }
  }
};

int degreeOf(const std::vector<Term> &terms, int k, bool lastApart, bool bare) {
  int degree = 1;
  for (auto &t : terms) {
    int variables = t.round.size(), hasLast = variables && t.round.back() == k - 1, last = !hasLast;
    for (int v = 0; v < variables - hasLast; v++) degree = std::max(degree, t.degree(v));
    for (auto &f : t.factors) last += f.pow * (f.mask >= 0 && !bare ? 2 : hasLast && f.has >> (variables - 1));
    if (!lastApart) degree = std::max(degree, last);
  }
  return degree;
}

// What each summand added to the equation before, and what its secret operands add after.
void reportBalance(Card &c, const Rounds &rounds, const std::vector<Term> &terms, std::vector<Fe> before) {
  before = totalOnHost(c, before);
  Fe allBefore{}, allAfter{};
  for (size_t i = 0, secret = 0; i < terms.size(); i++) {
    std::string name = "summand " + std::to_string(i);
    if (terms[i].round.empty()) before[i] = terms[i].polynomial(0, nullptr)[0];
    rounds.report("before " + name, before[i]);
    allBefore += before[i];
    for (size_t o = 0; o < terms[i].factors.size(); o++)
      if (terms[i].factors[o].secret) {
        Fe after = rounds.coef[secret++] * terms[i].factors[o].table[0];
        rounds.report("after " + name + " operand " + std::to_string(o), after);
        allAfter += after;
      }
  }
  rounds.report("before all summands", allBefore);
  rounds.report("after all summands", allAfter);
}

void prove(Card &c, int k, Rounds &rounds, std::vector<Term> &terms, Parts &parts, const std::vector<Trip> &trips) {
  for (auto &t : parts.all) t.bound = 0;
  for (auto &t : terms) t.bound = 0, t.merged = t.empty || t.parts.size(), t.missing = {1}, t.alike = !t.onCards() && !t.inParts;
  for (auto &t : terms) t.shrunk.assign(t.factors.size(), Fe{1}), t.shrink = {1}, t.claimed = false;
  std::vector<Poly> sent(terms.size());
  for (auto &t : terms)
    for (auto &step : t.forms) step();
  std::vector<Fe> before(terms.size()), ends;
  Sides &sides = c.state<Sides>();
  auto onItsSide = [&](Term &t, auto step) { t.side >= 0 && t.inIntegers() ? sides.run(c, t.side, step) : step(); };
  auto trip = trips.begin();
  auto tripAt = [&](int a) { return trip != trips.end() && trip->round == a; };
  Mail mail;
  int joinAt = -1, longest = 0, lull = 0;  // The last is the round that waits for the last heavy pass.
  for (auto &t : terms) longest = std::max<int>(longest, t.local * t.parts.empty());
  for (auto &t : terms) {
    if (t.side >= 0) joinAt = std::max(joinAt, t.round[t.integers->rounds]);
    if (t.integers && t.local + 4 > longest) lull = std::max(lull, t.round[std::min(4, t.integers->rounds)]);
  }

  rounds.start();
  if (joinAt >= 0) sides.fork(c);
  if (tripAt(0)) depart(c, *trip, rounds.r, mail = c.mail());
  for (int a = 0; a < k; a++) {
    for (auto &t : terms)
      if (t.inIntegers() && t.round[0] == a) onItsSide(t, [&] { t.integers->start(); });
    if (a == joinAt) sides.join(c);
    if (a == lull) useSpareTime(c);
    rounds.open();
    if (tripAt(a)) arrive(c, *trip++, mail);
    if (a == k - ceilLog2(c.cards)) std::ranges::for_each(terms, Parts::join), joinCards(c, terms);
    for (auto &t : terms)
      if (a == k - 1 && !t.vacant.empty()) t.applyShrinking();
    Poly h;
    Acc total[2 * MAX_DEGREE + 2];
    parts.add(terms, a, h, total);
    for (size_t i = 0; i < terms.size(); i++) {
      // Before the last round, a summand without this variable adds only a multiple of X, which isn't sent.
      Term &t = terms[i];
      if (t.idle) continue;
      if (const auto vacant = t.vacant.find(a); vacant != t.vacant.end()) {
        if ((t.alike && i % c.cards != c.id) || (t.empty && a < k - 1)) continue;
        if (!t.claimed && a < k - 1) t.claim = t.total(), t.claimed = true;
        const Poly g = t.vacantPolynomial(vacant->second, a == k - 1 ? &rounds : nullptr);
        h.resize(std::max(h.size(), g.size()));
        for (size_t e = 0; e < g.size(); e++) total[e].add(t.missing * t.shrink, g[e]);
        continue;
      }
      if (t.merged || (!t.has(a) && a < k - 1)) continue;
      // The cards' threads share out the summands that are alike, but all must fetch their own mail.
      const bool mine = !t.alike || i % c.cards == c.id;
      Poly g;
      if (mine || t.inIntegers()) onItsSide(t, [&] { g = t.polynomial(a, a == k - 1 && !rounds.bare ? &rounds : nullptr); });
      if (!mine) continue;
      if (!t.has(a)) g.insert(g.begin(), Fe{});
      if (rounds.balance && t.bound == 0) before[i] = g[0] + evaluate(g, {1});
      h.resize(std::max(h.size(), g.size()));
      if (!t.vacant.empty()) sent[i] = g;
      for (size_t e = 0; e < g.size(); e++) total[e].add(t.vacant.empty() ? t.missing : t.missing * t.shrink, g[e]);
    }
    for (size_t e = 0; e < h.size(); e++) h[e] = total[e].value();
    Fe r = rounds.next(std::move(h));
    for (Fe last{}, product{}; auto &t : terms) {
      if (const auto vacant = t.vacant.find(a); vacant != t.vacant.end()) t.shrinkBy(vacant->second, r);
      else if (!t.has(a)) t.missing = std::exchange(last, t.missing) == t.missing ? product : product = t.missing * r;  // Neighbours are often alike.
      else if (t.inIntegers()) onItsSide(t, [&] { t.bind(r); });
    }
    for (size_t i = 0; i < terms.size(); i++)
      if (!sent[i].empty()) terms[i].claim = evaluate(sent[i], r), terms[i].claimed = true, sent[i].clear();
    if (tripAt(a + 1)) depart(c, *trip, rounds.r, mail = c.mail());
    for (auto &t : terms)
      if (t.has(a)) t.bind(r);
    parts.bind(a, r);
  }
  Fe products{}, bend = rounds.bend();
  for (auto &t : terms)
    if (!t.vacant.empty()) t.applyShrinking();
  for (auto &t : terms) {
    Fe weight = t.missing;
    const size_t earlier = ends.size();
    for (auto &f : t.factors) {
      if (f.mask >= 0) ends.push_back(mulAdd(rounds.xi(f.mask), bend, f.table[0]));
      for (int n = f.pow; n-- && (!f.secret || f.mask >= 0);) weight *= f.secret ? ends.back() : f.table[0];
    }
    if (ends.size() > earlier) products += weight;
    else ends.push_back(weight);
  }
  rounds.finish(ends, products);
  if (rounds.balance) reportBalance(c, rounds, terms, before);
}

}  // namespace

Totals totalsFor(Card &c, int n) { return c.state<Workspace>().totals(n); }

#ifdef MOD_Q
std::unique_ptr<IntegerRounds> integerRounds(Card &c, const Summand &s) { return Offers<std::unique_ptr<IntegerRounds>, const Summand &>::first(c, s); }
#endif

INSTRUCTION(sumcheck) {
  int k = j["rounds"].num();
  REQUIRE(k >= 1 && k <= MAX_ROUNDS);
  auto terms = std::make_shared<std::vector<Term>>(j["summands"].size());
  std::vector<Resident> residents;
  std::vector<bool> masked;
  auto parts = std::make_shared<Parts>();
  const bool parted = DRAWN_PRIME && c.cards > 1 && c.option("balance", "0") == "0" && c.option("plain-rounds", "0") == "0";
  int mailboxes = 48;  // Each summand in integers holds one of the ring's.
  for (size_t number = 0; auto &json : j["summands"]) {
    Summand summand(c, json);
    Term &term = (*terms)[number++];
    const bool weightless = std::ranges::any_of(summand.operands, [](auto &x) { return !x.live && !x.secret; });
    if (weightless && summand.dims.empty() && std::ranges::none_of(summand.operands, [](auto &x) { return x.live; })) {  // of a kind that the model lacks
      read(c, summand, k, term, masked), term.empty = term.idle = true;
      for (auto &f : term.factors) f.table = {Fe{}};
      continue;
    }
    if (parted && parts->take(c, summand, k, term, residents)) {
      read(c, summand, k, term, masked);
      continue;
    }
    const bool inIntegers = mailboxes;
    const int side = c.state<Workspace>().side = mailboxes % Sides::SLOW;
    if (inIntegers) term.integers = integerRounds(c, summand);
    for (auto &x : summand.operands)
      if (x.view.form && !term.integers) term.forms.push_back(writeOut(c, x.view));
    if (inIntegers && !term.forms.empty()) term.integers = integerRounds(c, summand);
    REQUIRE(term.integers || !summand.slopes);
    c.state<Workspace>().side = -1;
    Resident &s = residents.emplace_back(read(c, summand, k, term, masked));
    if (term.integers && !DRAWN_PRIME) mailboxes--;
    if (term.integers) s.covered = term.integers->rounds, term.side = term.integers->stops.empty() ? -1 : side;
    REQUIRE(!s.covered || s.covered < term.local);
  }
  if (parts->all.size()) (*terms)[0].forms.push_back(Offers<Step, const Throughout &>::first(c, parts->numbers));
  auto rounds = std::make_shared<Rounds>(c, j, k, std::max<int>(degreeOf(*terms, k, j.has("last"), !j.has("masks")), j["degree"].num(1)), masked);
  REQUIRE(!rounds->bare || std::ranges::all_of(*terms, [](auto &t) { return t.vacant.empty() && !t.empty; }));
  std::vector<Trip> trips = Planner(c, residents, k).trips;
  for (Term &term : *terms)
    if (term.integers) term.integers->ready();
  return [=, &c, trips = std::move(trips)] { prove(c, k, *rounds, *terms, *parts, trips); };
}
