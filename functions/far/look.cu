// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The call far_look, and the first rounds of the link's large sum-checks (pairs_of.cuh).
//
#include <array>

#include "forms.h"
#include "pairs_of.cuh"
#include "total.h"
#include "product.h"

namespace far {
namespace {

// ---- Readings

struct Look {
  enum Part { HIGH, LOW, RANK, MANTISSA, TOP, SCALE } part;  // in pairs
  const u32 *looks;
  u32 width, live, length, floor;
  const Fe *high, *low, *rank, *factors[2];

  Look(Card &c, const Json &args, const Json &bufs, const Json &codes) {
    static const std::string_view names[] = {"high", "low", "rank", "mantissa", "top", "scale"};
    auto at = [&](const char *role) { return bufs.has(role) ? c.at<Fe>(bufs[role]) : nullptr; };
    part = Part(std::ranges::find(names, args["part"].text) - names), looks = c.at<u32>(codes);
    width = c.config()[args["side"].text == "k" ? "sources" : "heads"].num(), live = liveVectors(c, codes, width);
    floor = args["side"].text == "k" ? 18 : 12;
    high = at("high"), low = at("low"), rank = at("rank"), factors[0] = at("fine"), factors[1] = at("coarse");
    length = factors[0] ? c.buffer(bufs["fine"]).n : 1;
  }
  static std::optional<Look> of(Card &c, const View &v) {
    if (!v.form || !v.form->has("side")) return {};
    return Look(c, *v.form, *v.form, (*v.form)["codes"]);
  }

  HD bool isDouble() const { return factors[0]; }
  HD u32 size() const { return part == MANTISSA ? 256 : part == RANK || part == SCALE ? 32 : part == TOP ? 8 : 16; }
  HD Reading reading(const Fe *table) const { return {part == HIGH || part == TOP ? 4u : part == RANK || part == SCALE ? 8u : 0u, size(), table}; }
  DEVICE Fe entry(u32 i) const {
    if (part == LOW) return low[i];
    if (part == TOP) return Fe((i + 9) * (i + 9));
    if (part == SCALE) return Fe(1ull << 2 * (max(i, floor) - floor));
    if (const u32 n = i / size(), a = i % size() - (n ? 8 : 1); part == RANK) return a < RANKS && i % size() <= RANKS ? rank[a] : Fe(0);
    const Fe x = part == HIGH ? high[i % 8] : high[i / 16 % 8] * low[i % 16];
    return i >= size() / 2 ? -x : x;
  }
};

__global__ void tableKernel(const Look look, Fe *out) { out[threadIdx.x] = look.entry(threadIdx.x); }

Step prepareTable(Card &c, const Look &look, Reading &reading) {
  Fe *table = c.scratch<Fe>(256);
  reading = look.reading(table);
  return [=, &c, n = reading.size * (1 + look.isDouble())] { tableKernel<<<1, n, 0, c.stream>>>(look, table); };
}

__global__ void lookKernel(const Look look, const Reading reading, void *out, int digits, u64 n) {
  const u64 i = blockIdx.x * 256ull + threadIdx.x, token = i / 128 / look.width, vector = min(u32(i / 128 % look.width), look.live);
  if (i >= n) return;
  const Fe *x = reading.table + reading.index(look.looks[(token / 8 * look.width + vector) * TILE + i % 128 / 2 * 8 + token % 8] >> i % 2 * 16);
  if (!digits) ((Fe *)out)[i] = look.isDouble() ? x[0] * look.factors[0][token % look.length] + x[reading.size] * look.factors[1][token % look.length] : x[0];
  for (u64 d = 0, left = x->lo; d < digits; d++, left = (left + 128) >> 8) ((u8 *)out)[d * n + i] = left;
}

Step lookInto(Card &c, const Look &look, void *out, i64 n, int digits = 0) {
  Reading reading;
  const Step table = prepareTable(c, look, reading);
  return [=, &c] { table(), lookKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(look, reading, out, digits, n); };
}

// ---- The host's side of the rounds

// The product of some operands, at every so many entries.
struct Weight {
  static constexpr int MOST = 24;
  u32 count = 0;
  struct Dim {
    u32 below, n, stride;
    const Fe *operand;  // at its last dim
  } dims[MOST];

  DEVICE Fe operator[](u32 i) const {
    Fe x(1);
    for (u32 d = 0, entry = 0; d < count; d++) {
      entry += i / dims[d].below % dims[d].n * dims[d].stride;
      if (dims[d].operand) x *= dims[d].operand[entry], entry = 0;
    }
    return x;
  }
};

// The weights of tokens, and then those of halves of vectors. The first idle vector stands for all.
__global__ void partsKernel(const Looks job, const Weight ofToken, const Weight ofHalf, u32 live, Fe *out) {
  const u32 i = blockIdx.x * THREADS + threadIdx.x, half = i - job.tokens;
  if (i < job.tokens) out[i] = ofToken[i];
  if (half >= 2 * job.worked) return;
  Fe w = ofHalf[half];
  for (u32 v = half + 2; half / 2 == live && v < 2 * job.width; v += 2) w += ofHalf[v];
  out[i] = w;
}

__global__ void rowWeightsKernel(const Looks job, const Fe *parts) {
  const u32 row = blockIdx.x * THREADS + threadIdx.x, token = row / 8 / job.worked * 8 + row % 8, vector = row / 8 % job.worked;
  if (token >= job.tokens) return;
  for (u32 half = 0; half <= job.byHalf; half++) job.weights[3 * row + half] = parts[token] * parts[job.tokens + 2 * vector + half];
  for (int i = 0; i < 2 && job.factors[0]; i++) job.weights[3 * row + 1 + i] = job.weights[3 * row] * job.factors[i][token % job.length];
}

__global__ void innerKernel(const Weight weight, Totals totals) { totals.add(9 * 32 + threadIdx.x, weight[threadIdx.x]); }

// Three passes. Either each has two variables, and grids by cell; or nothing weighs the variables, and the passes
// have three, two and one, with one whole grid.
class SixRounds : public IntegerRounds {
  std::vector<Fe> r, grids, inner;  // The grids lie as (cell, y, x).
  Mail mail;

  static std::array<Fe, 3> curve(const Fe *at) { return {at[0], at[1] - at[0] - at[2], at[2]}; }
  static Fe valueAt(std::array<Fe, 3> f, Fe x) { return mulAdd(mulAdd(f[2], x, f[1]), x, f[0]); }

  void takeMail() {
    const Fe *in = c.await(mail, c.id);
    if (whole) return grids.assign(in, in + (r.empty() ? 27 : r.size() == 3 ? 9 : 3));
    const int cells = 32 >> r.size();
    const std::vector<Fe> corners = std::exchange(grids, std::vector<Fe>(9 * cells));
    for (int point = 0, next = 0; point < 9; point++) {
      const bool known = r.size() && isCorner(point);
      for (int i = 0; i < cells; i++) grids[9 * i + point] = known ? corners[4 * i + point / 3 * 2 + point % 3] : in[next * cells + i];
      next += !known;
    }
    if (r.empty()) inner.assign(in + 9 * 32, in + 9 * 32 + 128);
  }

 protected:
  Card &c;
  Totals totals;
  Weight innerWeight;
  u32 weighed = 0;  // a bit for each variable that it has
  bool whole = false;

  int passAt(int round) const { return whole ? (round == 0 ? 0 : round == 3 ? 1 : round == 5 ? 2 : -1) : round % 2 ? -1 : round / 2; }

  template <class T> T eq(int first) const {
    T out{};
    out.at[0] = Fe(1);
    for (int n = 1, a = first; a < r.size(); n *= 2, a++)
      for (int i = 0; i < n; i++) out.at[i] -= out.at[n + i] = out.at[i] * r[a];
    return out;
  }
  Four lastCoins() const { return eq<Four>(r.size() - (whole ? 1 : 2)); }
  Coins allCoins() const { return eq<Coins>(0); }
  virtual void launch(int pass, Totals totals, Mail mail) = 0;

 public:
  SixRounds(Card &c) : c(c), totals(totalsFor(c, 9 * 32 + 128)) { rounds = 6, stops = {0, 2, 4}; }

  void setInner(const Weight &weight, u32 variables) { innerWeight = weight, weighed = variables; }
  void start() override {
    if (r.clear(); !whole) innerKernel<<<1, 128, 0, c.stream>>>(innerWeight, totals);
    startPass();
  }
  void startPass() {
    mail = c.mail(), totals.out = mail.data;
    launch(passAt(r.size()), totals, mail);
  }

  std::vector<Fe> message() override {
    const bool first = passAt(r.size()) >= 0;
    if (first) takeMail();
    if (whole) {
      std::vector<Fe> h(3);
      for (size_t i = 0; i < grids.size() / 3; i++)
        for (int e = 0; i % 3 < 2 && i / 3 < 2 && e < 3; e++) h[e] += curve(&grids[3 * i])[e];
      return h;
    }
    Acc sum[4];
    for (size_t i = 0; i < inner.size() / 2; i++) {
      const auto f = curve(&grids[first ? i / 2 * 9 + i % 2 * 3 : 3 * i]);
      for (int e = 0; e < 3; e++) sum[e].add(f[e], inner[2 * i]), sum[e + 1].add(f[e], inner[2 * i + 1] - inner[2 * i]);
    }
    std::vector<Fe> h;
    for (int e = 0; e < 3 + (weighed >> r.size() & 1); e++) h.push_back(sum[e].value());
    return h;
  }

  // Folds the grids and the inner values by the round's coin.
  void bind(Fe coin) override {
    for (size_t i = 0; i < grids.size() / 3; i++) grids[i] = valueAt(curve(&grids[3 * i]), coin);
    for (size_t i = 0; i < inner.size() / 2; i++) inner[i] = mulAdd(coin, inner[2 * i + 1] - inner[2 * i], inner[2 * i]);
    grids.resize(grids.size() / 3), inner.resize(inner.size() / 2), r.push_back(coin);
    if (passAt(r.size()) >= 0 && r.size() < rounds) startPass();
  }
};

template <class... Args> auto withRoom(void (*kernel)(Args...), int bytes) {
  return CUDA(cudaFuncSetAttribute(kernel, cudaFuncAttributeMaxDynamicSharedMemorySize, bytes)), kernel;
}
constexpr int GRID_ROOM = 9 * THREADS * sizeof(Fe);

struct OfFields : SixRounds {
  Fields job;
  Fe *saved[2][2];
  u32 allLines;
  int operands[2];

  using SixRounds::SixRounds;
  bool folds(int operand) const override { return operand == operands[0] || operand == operands[1]; }
  void launch(int pass, Totals totals, Mail mail) override {
    Fields x = job;
    totals.blocks = c.sms;
    if (pass) x.out[0] = saved[pass - 1][0], x.out[1] = saved[pass - 1][1];
    if (pass == 2) x.in[0] = saved[0][0], x.in[1] = saved[0][1], x.room = x.own;
    if (pass == 0) withRoom(firstOfFields, GRID_ROOM)<<<totals.blocks, THREADS, GRID_ROOM, c.stream>>>(x, totals, mail);
    if (pass == 1) withRoom(laterOfFields<8>, GRID_ROOM)<<<totals.blocks, THREADS, GRID_ROOM, c.stream>>>(x, lastCoins(), totals, mail);
    if (pass == 2) withRoom(laterOfFields<2>, GRID_ROOM)<<<totals.blocks, THREADS, GRID_ROOM, c.stream>>>(x, lastCoins(), totals, mail);
  }
  void fold(int operand, Fe *out) override {
    lastFold<<<ceilDiv(2 * allLines, THREADS), THREADS, 0, c.stream>>>(saved[1][operand == operands[1]], out, allLines, job.own, job.room, false, 4, lastCoins());
  }
};

struct OfLooks : SixRounds {
  Looks job;
  Weight ofToken, ofHalf;
  Fe *parts;
  Step tables[2];
  u32 live, floor;
  int operandA;
  Look::Part part;  // a's

  using SixRounds::SixRounds;
  void setWhole() { whole = true, stops = {0, 3, 5}; }

  template <class A, class B, int N, int VARIABLES, bool SAVES, bool BY_CELL = true> void later(Totals totals, Mail mail) {
    constexpr int BYTES = std::max<int>(A::room(N) + B::room(N), 9 * THREADS) * sizeof(Fe);
    scaleTables<<<ceilDiv((1 + A::DOUBLE) * A::elements(N) + B::elements(N), THREADS), THREADS, 0, c.stream>>>(job, N, 1 + A::DOUBLE, A::STEP > 1, B::STEP > 1, allCoins());
    withRoom(laterOfLooks<A, B, N, VARIABLES, SAVES, BY_CELL>, BYTES)<<<c.sms, THREADS, BYTES, c.stream>>>(job, totals, mail);
  }
  void launch(int pass, Totals totals, Mail mail) override {
    totals.blocks = c.sms;
    if (pass == 0) {
      tables[0](), tables[1]();
      partsKernel<<<ceilDiv(job.tokens + 2 * job.worked, THREADS), THREADS, 0, c.stream>>>(job, ofToken, ofHalf, live, parts);
      rowWeightsKernel<<<ceilDiv(job.tokens * job.worked, THREADS), THREADS, 0, c.stream>>>(job, parts);
      if (whole) withRoom(firstOfSquares, 2 * GRID_ROOM)<<<c.sms, THREADS, 2 * GRID_ROOM, c.stream>>>(job, floor, totals, mail);
      else withRoom(job.factors[0] ? firstOfLooks<true> : firstOfLooks<false>, GRID_ROOM)<<<c.sms, FEW_THREADS, GRID_ROOM, c.stream>>>(job, totals, mail);
    } else if (whole) {
      if (pass == 1) later<Held<4, 8, true, 8>, Held<8, 32, false, 8>, 8, 2, false, false>(totals, mail);
      else later<Held<4, 8, true, 4>, Held<8, 32, false, 8>, 32, 1, true, false>(totals, mail);
    } else if (part == Look::HIGH) {
      if (pass == 1) later<Held<4, 16, true, 8>, Held<0, 16, true, 8>, 4, 2, false>(totals, mail);
      else later<Held<4, 16, true, 2>, Held<0, 16, true, 4>, 16, 2, true>(totals, mail);
    } else if (job.factors[0]) {
      if (pass == 1) later<Held<8, 32, false, 8, true>, Held<0, 256, false, 8>, 4, 2, false>(totals, mail);
      else later<Held<8, 32, false, 4, true>, Held<0, 256, false, 2>, 16, 2, true>(totals, mail);
    } else {
      if (pass == 1) later<Held<8, 32, false, 8>, Held<0, 256, false, 8>, 4, 2, false>(totals, mail);
      else later<Held<8, 32, false, 8>, Held<0, 256, false, 2>, 16, 2, true>(totals, mail);
    }
  }
  void fold(int operand, Fe *out) override {
    const u32 lines = job.tokens * job.width;
    lastFold<<<ceilDiv(2 * lines, THREADS), THREADS, 0, c.stream>>>(job.out[operand != operandA], out, lines, job.worked, job.width, true, whole ? 2 : 4, lastCoins());
  }
};

// Whether the first six variables make up runs of 64 entries. "below" gets the entries under each dim.
bool hasLines(const Summand &s, std::vector<i64> &below, i64 &entries) {
  below.resize(s.dims.size()), entries = 1;
  for (int d = below.size(); d--;) {
    if (entries < 64 && (!std::has_single_bit(u64(s.dims[d].n)) || entries != 1ll << (s.dims[d].at - s.dims.back().at))) return false;
    below[d] = std::exchange(entries, entries * s.dims[d].n);
  }
  return (std::ranges::count(below, 64) || std::ranges::count(below, 128)) && entries % 128 == 0 && entries < 1ll << 32;
}

bool isWhole(const Card &c, const View &v, const std::vector<i64> &below, const Summand &s) {
  for (size_t d = 0; d < below.size(); d++)
    if (v.stride(d) != below[d] && s.dims[d].n > 1) return false;
  return !v.o && !v.c && (v.b->each || c.cards == 1);
}

}  // namespace

FIRST_ROUNDS(looks) {
  std::vector<i64> below;
  i64 entries;
  if (isTotal(c) || c.option("balance", "0") != "0" || c.option("plain-rounds", "0") != "0" || !hasLines(summand, below, entries)) return nullptr;
  std::vector<std::pair<Look, int>> looks;
  Weight inner, ofToken, ofHalf;
  u32 weighed = 0;
  bool byHalf = false;
  std::vector<const Summand::Operand *> others;
  for (auto &x : summand.operands) {
    if (auto look = Look::of(c, x.view)) {
      if (x.pow != 1 || !isWhole(c, x.view, below, summand)) return nullptr;
      looks.emplace_back(*look, &x - summand.operands.data());
      continue;
    }
    others.push_back(&x);
  }
  if (looks.size() != 2 || looks[0].first.looks != looks[1].first.looks) return nullptr;
  if (looks[0].first.part % 2) std::swap(looks[0], looks[1]);
  const auto &[a, b] = std::pair(looks[0].first, looks[1].first);
  const u32 row = 128 * a.width;
  for (auto x : others) {
    std::vector<Weight::Dim> dims;
    for (size_t d = 0; d < below.size(); d++)
      if (x->view.stride(d) && summand.dims[d].n > 1) dims.push_back({u32(below[d]), u32(summand.dims[d].n), u32(x->view.stride(d))});
    if (dims.empty()) dims.push_back({row, 1});
    const u32 least = dims.back().below, most = dims[0].below * dims[0].n, unit = most <= 128 ? 1 : least < row ? 64 : row;
    if (x->view.form || x->view.b->kind != Buffer::Field || least % unit || (unit == 64 && most > row)) return nullptr;
    byHalf |= unit == 64 && least == 64, dims.back().operand = (const Fe *)x->view.p;
    for (int n = x->pow; n--;)
      for (auto dim : dims) {
        Weight &weight = unit == 1 ? inner : unit == 64 ? ofHalf : ofToken;
        const u32 own = unit == 1 ? (dim.n - 1) * dim.below : 0;
        if (weighed & own || weight.count == Weight::MOST) return nullptr;
        weighed |= own, dim.below /= unit, weight.dims[weight.count++] = dim;
      }
  }
  if (b.part != a.part + 1 || entries % (8 * row) || (byHalf && a.size() > 16) || (a.part == Look::TOP && weighed)) return nullptr;

  auto own = std::make_unique<OfLooks>(c);
  Looks &job = own->job = {a.looks, u32(entries / 128 / a.width), a.width, std::min(a.live + 1, a.width), a.length, byHalf};
  const i64 rows = (i64)job.tokens * job.worked;
  own->tables[0] = prepareTable(c, a, job.a), own->tables[1] = prepareTable(c, b, job.b);
  job.factors[0] = a.factors[0], job.factors[1] = a.factors[1], job.weights = c.scratch<Fe>(3 * rows), job.tables = c.scratch<Fe>(16 * (64 + 256));
  own->parts = c.scratch<Fe>(job.tokens + 2 * job.worked), own->ofToken = ofToken, own->ofHalf = ofHalf, own->floor = a.floor, own->part = a.part;
  if (a.part == Look::TOP) own->setWhole();
  job.out[0] = c.scratch<Fe>(8 * rows), job.out[1] = c.scratch<Fe>(8 * rows);
  own->live = a.live, own->operandA = looks[0].second, own->setInner(inner, weighed);
  return own;
}

FIRST_ROUNDS(histograms) {
  std::vector<i64> below;
  i64 entries;
  if (c.option("balance", "0") != "0" || c.option("plain-rounds", "0") != "0" || summand.operands.size() != 2 || !hasLines(summand, below, entries)) return nullptr;
  for (auto &x : summand.operands)
    if (!c.attached<Idle>(*x.view.b).sources || x.pow != 1 || !isWhole(c, x.view, below, summand)) return nullptr;
  Idle &a = c.attached<Idle>(*summand.operands[0].view.b), &b = c.attached<Idle>(*summand.operands[1].view.b);
  if (a.live != b.live || a.sources != b.sources || a.entries != b.entries) return nullptr;
  a.skipped = b.skipped = true;
  auto own = std::make_unique<OfFields>(c);
  own->allLines = entries / 128, own->operands[0] = 0, own->operands[1] = 1;
  Fields &job = own->job = {{(const Fe *)summand.operands[0].view.p, (const Fe *)summand.operands[1].view.p}};
  job.own = a.live * (a.entries / 128), job.room = a.sources * (a.entries / 128), job.lines = own->allLines / job.room * job.own;
  for (int i = 0; i < 4; i++) own->saved[i / 2][i % 2] = (Fe *)c.scratchApart(sizeof(Fe) * (job.lines * (i < 2 ? 32 : 8) + 1));
  return own;
}

CALL(far_look) {
  const Json &bufs = j["bufs"];
  if (isTotal(c)) return totalLook(c, j["args"], bufs, bufs["looks"], c.at<Fe>(bufs["out"]), c.buffer(bufs["out"]).n);
  return lookInto(c, {c, j["args"], bufs, bufs["looks"]}, c.at<Fe>(bufs["out"]), c.buffer(bufs["out"]).n);
}

WRITE_OUT(look) {
  if (isTotal(c) && v.form->has("side")) {
    Fe *room = c.scratch<Fe>(v.b->n);
    const Json &form = *std::exchange(v.form, nullptr);
    return v.p = room + v.o + v.c * c.id, totalLook(c, form, form, form["codes"], room, v.b->n);
  }
  const auto look = Look::of(c, v);
  if (!look) return {};
  const int digits = v.b->kind == Buffer::Int ? v.b->digits : 0;
  u8 *room = c.scratch<u8>(v.b->n * (digits ? digits : sizeof(Fe)));
  v.p = room + (v.o + v.c * c.id) * v.b->entryBytes(), v.form = nullptr;
  return lookInto(c, *look, room, v.b->n, digits);
}

}  // namespace far
