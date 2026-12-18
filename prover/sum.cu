// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions sum and zero (MACHINE.md section 3). sum.cuh explains the words used here.
#include "sum.cuh"

#ifdef CHAIN
#include <set>

#endif
#include "runtime.h"
#include "sum.h"
#ifdef CHAIN
#include "chain/units.h"
#endif

using namespace tasks;

namespace {

void simplify(Sum &s) {
  std::vector<View *> views{&s.out};
  for (View &v : s.in) views.push_back(&v);
  for (size_t d = 0; d < s.dims.size(); d++)
    if (std::ranges::none_of(views, [&](View *v) { return has(*v, d); })) s.scale *= fromSigned(std::exchange(s.dims[d], 1));
  ::simplify(s.dims, views);
}

// The kept dims alone.
Dims keptDims(const Sum &s) {
  Dims dims = s.dims;
  for (size_t d = 0; d < dims.size(); d++)
    if (!has(s.out, d)) dims[d] = 1;
  return dims;
}

// Strides that lay the kept dims side by side, in the order of the output.
Dims denseStrides(const Sum &s) {
  Dims strides(s.dims.size());
  i64 n = 1;
  for (int d : memoryOrder(s.dims, s.out))
    if (has(s.out, d)) strides[d] = std::exchange(n, n * s.dims[d]);
  return strides;
}

// Divides a simplified sum among threads.
struct Layout {
  Card &c;
  Sum s;
  SumJob job{};
  View largest;
  Walk walk;
  std::vector<int> kept, summed;  // in the order of the largest view's memory
  std::vector<View> pair;         // the operands of a run
  int tile = -1, run = -1, T = 1, operands = 0;
  i64 splits = 1;

  Layout(Card &c, const Sum &sum, Mode mode) : c(c), s(sum), largest(s.out), walk{s.dims} {
    job.mode = mode;
    for (const View &v : s.in)
      if (extent(s.dims, v) > extent(s.dims, largest)) largest = v;
    for (int d : memoryOrder(s.dims, largest)) (has(s.out, d) ? kept : summed).push_back(d);
    walk.order = kept;
    walk.order.insert(walk.order.end(), summed.begin(), summed.end());
  }

  i64 size(const std::vector<int> &dims) const {
    i64 n = 1;
    for (int d : dims) n *= walk.dims[d];
    return n;
  }
  int readers(int d) const {
    return std::ranges::count_if(s.in, [&](const View &v) { return has(v, d); });
  }
  // Whether the dim can carry a tile or a run: neither lists nor ints have it.
  bool strided(int d) const {
    auto hinders = [&](const View &v) { return v.b->kind == Buffer::Int ? has(v, d) : listHas(v, d); };
    return !hinders(s.out) && std::ranges::none_of(s.in, hinders);
  }
  bool mayTile(int d) const { return job.mode <= Add && volume(s.dims) >= 1 << 18 && strided(d); }
  bool isOuter(const View &v) const {
    return std::ranges::none_of(summed, [&](int d) { return has(v, d); });
  }

  void setTile(int d, int members) {
    tile = d, T = members;
    job.tileSize = s.dims[d];
    job.tileGap = walk.dims[d] = ceilDiv(s.dims[d], T);
  }

  Operand operand(const View &v) { return {Numbers::of(v), v.stride(tile) * job.tileGap, job.paths.add(walk, v)}; }
  void addOperand(const View &v) {
    REQUIRE(operands < MAX_OPERANDS);
    job.in[operands++] = operand(v);
  }
  Group addGroup(bool outer) {
    auto addAll = [&](bool tiled) {
      for (const View &v : s.in)
        if (!has(v, run) && isOuter(v) == outer && has(v, tile) == tiled) addOperand(v);
      return operands;
    };
    return {operands, addAll(false), addAll(true)};
  }

  template <class Job> Step launch(i64 blocks) {
    job.splits = splits, job.splitBlocks = blocks;
    job.outputs = size(kept), job.starts = size(summed);
    if (job.mode == Add && T == 1 && job.outputs <= 1 << 16) job.mode = Scatter;  // so that several can share a launch
    job.tile = job.paths.add(walk, tile), job.run = job.paths.add(walk, job.longRuns ? run : -1);
    job.scale = s.scale, job.scaled = s.in.empty() || s.scale != Fe{1};
    job.out = operand(s.out);
    for (const View &v : pair) addOperand(v);
    job.inner = addGroup(false), job.outer = addGroup(true);
    return tasks::launch(c, Job{job}, blocks * splits);
  }

  Step product() {
    // Tile the dim that takes the fewest products for each output, and spare the fastest one if it is short.
    constexpr int MEMBERS = 4;
    int best = -1;
    auto cost = [&](int d) { return (3. + readers(d) + (d == kept[0] && s.dims[d] < 32)) * roundUp(s.dims[d], MEMBERS) / s.dims[d]; };
    for (int d : kept)
      if (mayTile(d) && (best < 0 || cost(d) <= cost(best))) best = d;
    if (best >= 0) setTile(best, MEMBERS);
    i64 blocks = ceilDiv(size(kept), BLOCK);
    return T > 1 ? launch<Product<MEMBERS>>(blocks) : launch<Product<1>>(blocks);
  }

  void chooseRunAndTile() {
    for (int d : summed)
      if (strided(d) && readers(d) <= 2 && (run < 0 || s.dims[d] >= s.dims[run])) run = d;
    if (run < 0) return;
    for (const View &v : s.in)
      if (has(v, run)) pair.push_back(v);
    if (Fe one{1}; pair.size() == 1) pair.push_back(fieldView(c.constant(&one, 1), {}));
    if (extent(s.dims, pair[0]) < extent(s.dims, pair[1])) std::swap(pair[0], pair[1]);

    auto longestLacking = [&](const View &v) {
      int best = -1;
      for (int d : kept)
        if (mayTile(d) && !has(v, d) && (best < 0 || s.dims[d] >= s.dims[best])) best = d;
      return best;
    };
    // A tile shares the reads of the larger operand, or else the cost of starting a short run.
    int d = longestLacking(pair[0]);
    if (d < 0 && s.dims[run] <= 8) {
      std::swap(pair[0], pair[1]);
      d = longestLacking(pair[0]);
    }
    if (d >= 0) setTile(d, ceilDiv(s.dims[d], ceilDiv(s.dims[d], 4)));
  }

  // Decides how many threads share an output: lanes of one block first, then blocks.
  void shareOutputs() {
    i64 outputs = size(kept), terms = size(summed);
    i64 adjacent = 1;  // outputs that lie side by side in the largest operand
    for (int d : memoryOrder(s.dims, largest)) {
      if (d == summed[0]) break;
      adjacent *= walk.dims[d];
    }
    i64 fewest = ceilDiv(terms < 32 ? 2 : terms < 96 ? 4 : 8, adjacent);  // lanes that make reads long enough
    i64 threads = std::clamp<i64>(outputs * terms / 32, c.sms * 512, c.sms * 8192);
    i64 sharers = std::min(terms, std::max(fewest, threads / outputs));
    job.laneBits = std::min(ceilLog2(sharers), ceilLog2(BLOCK) - std::min(ceilLog2(adjacent), 2));
    i64 lanes = 1 << job.laneBits;
    if (terms > lanes * (run < 0 ? 8 : 32)) splits = ceilDiv(sharers, lanes);  // with a second launch
    job.lowBits = std::min(ceilLog2(adjacent), ceilLog2(BLOCK) - job.laneBits);

    if (run >= 0) {
      // Runs interleave: there are m, and the i-th takes i, i + m, i + 2m, ...
      i64 n = s.dims[run], others = terms / n;
      i64 m = std::max(ceilDiv(lanes * splits, others), ceilDiv(n, 1 << 24));
      walk.dims[run] = m = std::min(n, run == summed[0] ? roundUp(m, fewest) : m);
      job.runLength = n / m, job.longRuns = n % m;
      for (int k = 0; k < 2; k++) job.runStrides[k] = pair[k].stride(run) * m;
      if (splits > 1) splits = ceilDiv(m * others, lanes * std::max<i64>(1, m * others / (lanes * splits)));
    }

    job.distinct = 1;
    for (int d : kept)
      if (has(largest, d)) job.distinct *= walk.dims[d];
    if (job.distinct * lanes < 8 * BLOCK) job.distinct = outputs;
    job.repeats = outputs / job.distinct;
  }

  Step sum() {
    chooseRunAndTile();
    shareOutputs();
    Step second;
    if (splits > 1) {
      // Blocks that share an output leave their totals in scratch memory for a second sum.
      job.splitStride = extent(s.dims, s.out);
      View parts = fieldView(c.scratch<Fe>(splits * job.splitStride), denseStrides(s));
      Sum rest{keptDims(s), s.out, {parts}};
      rest.dims.push_back(splits), rest.in[0].s.push_back(job.splitStride);
      simplify(rest);
      second = Layout(c, rest, std::exchange(job.mode, Set)).step();
      s.out = parts;
    }
    Step (Layout::*launches[])(i64) = {&Layout::launch<Total<1, false>>, &Layout::launch<Total<1, true>>, &Layout::launch<Total<2, true>>,
                                       &Layout::launch<Total<3, true>>, &Layout::launch<Total<4, true>>};
    return sequence({(this->*launches[run < 0 ? 0 : T])(ceilDiv(job.distinct, BLOCK >> job.laneBits) * job.repeats), second});
  }

  Step step() { return summed.empty() ? product() : sum(); }
};

View advanced(View v, int dim, i64 by) {
  v.p = (char *)v.p + by * v.stride(dim) * v.b->entryBytes();
  if (v.l) v.l = std::make_shared<View>(advanced(*v.l, dim, by));
  return v;
}

// Halves a sum until it has few enough indices for a walk.
Step prepareHalves(Card &c, Sum s, Mode mode) {
  if (volume(s.dims) <= 1ll << 31) return Layout(c, s, mode).step();
  int d = std::ranges::max_element(s.dims) - s.dims.begin();
  Sum rest = s;
  rest.dims[d] -= s.dims[d] /= 2;
  rest.out = advanced(s.out, d, s.dims[d]);
  for (View &v : rest.in) v = advanced(v, d, s.dims[d]);
  const Step first = prepareHalves(c, s, mode);
  return sequence({first, prepareHalves(c, rest, mode == Set && !has(s.out, d) ? Add : mode)}, commutes(first));
}

// For a shared output: each card sums into scratch memory, and then takes all cards' results.
Step prepareTotal(Card &c, const Sum &s) {
  i64 n = extent(s.dims, s.out);
  Dims strides = denseStrides(s);
  auto prepareOwn = [&](Fe *own) { return prepareSum(c, {s.dims, fieldView(own, strides), s.in, s.scale, false, s.sparse}); };
  Sum rest{keptDims(s), s.out, {}, Fe{1}, s.add};

  if (!s.out.dependsOnCard()) {
    bool direct = !s.add && !s.out.l && s.out.s == strides;
    Fe *own = c.scratch<Fe>(n), *total = direct ? (Fe *)s.out.p : c.scratch<Fe>(n);
    rest.in = {fieldView(total, strides)};
    return sequence({prepareOwn(own), inOrder([=, &c] { c.sumOverCards(total, own, n); }), direct ? Step() : prepareGeneralSum(c, rest)});
  }

  if (const i64 all = s.out.b->n; s.out.l && s.add && all && all <= n / 8) {  // Many terms for few entries: each card adds up its own first.
    Fe *own = c.scratch<Fe>(all), *total = c.scratch<Fe>(all), *first = (Fe *)s.out.p - s.out.o - s.out.c * c.id;
    Sum local = s;
    local.out.p = own + ((Fe *)s.out.p - first);
    return sequence({prepareGeneralSum(c, {{all}, fieldView(own, {1}), {}, Fe{}}), prepareSum(c, local),
                     inOrder([=, &c] { c.sumOverCards(total, own, all); }), prepareGeneralSum(c, {{all}, fieldView(first, {1}), {fieldView(total, {1})}, Fe{1}, true})});
  }

  // The cards name different entries. Each gets the others' results and lists, and the card becomes a dim.
  i64 room = s.out.l ? n + ceilDiv(n, 4) : n;
  Fe *own = c.scratch<Fe>(room), *all = c.scratch<Fe>(c.cards * room);
  Step copyList = s.out.l ? prepareCopy(c, rest.dims, listView((u32 *)(own + n), strides), *s.out.l) : Step();
  Step gather = prepareCopy(c, {room}, fieldView(all + c.id * room, {1}), fieldView(own, {1}), true);
  rest.in = {fieldView(all, strides)};
  rest.dims.push_back(c.cards), rest.in[0].s.push_back(room), rest.out.s.push_back(s.out.c);
  rest.out.p = (Fe *)s.out.p - s.out.c * c.id;
  if (s.out.l) {
    rest.out.l = std::make_shared<View>(listView((u32 *)(all + n), strides));
    rest.out.l->s.push_back(4 * room);
  }
  return sequence({prepareOwn(own), copyList, gather, prepareGeneralSum(c, rest)});
}

Step prepareAny(Card &c, Sum s) {
  simplify(s);
  bool differs = s.out.dependsOnCard() || std::ranges::any_of(s.in, &View::dependsOnCard);
  return differs && !s.out.b->each && c.cards > 1 ? prepareTotal(c, s) : prepareSum(c, s);
}

#ifdef CHAIN
// A sum on buffers with dead runs (units.h). A dead integer adds nothing, and dead elements of G are alike.
Step prepareLive(Card &c, const Sum &s) {
  std::vector<View> views = s.in;
  views.push_back(s.out);
  const Picks picks(c, s.dims, views);
  std::vector<u32> live, alike;
  bool dropped = false;
  for (u32 i = 0; i < picks.count(); i++) {
    bool nothing = false;
    for (size_t v = 0; v < s.in.size(); v++) nothing |= s.in[v].b->kind == Buffer::Int && picks.isDead(v, i);
    if (picks.isDead(s.in.size(), i)) continue;
    if (nothing) dropped = true;
    else (picks.dead[i] && !picks.moves(s.in.size()) ? alike : live).push_back(i);
  }
  auto on = [&](const std::vector<u32> &some) {
    Sum part{picks.dims, {}, picks.on(c, some), s.scale, s.add, s.sparse};
    part.dims.push_back(some.size()), part.out = part.in.back(), part.in.pop_back();
    return part;
  };
  std::vector<Step> steps;
  for (const View &v : s.in) steps.push_back(fillOnes(c, *v.b));
  bool add = s.add, commute = true;
  const bool meet = picks.moves(s.in.size()) && std::ssize(std::set(picks.at.back().begin(), picks.at.back().end())) < picks.count();
  if ((dropped || live.empty() || meet) && !add && !hasUnits(s.out)) steps.push_back(prepareGeneralSum(c, {keptDims(s), s.out, {}, Fe{}})), add = true;
  auto take = [&](Sum part) { part.add = add, commute &= commutes(steps.emplace_back(prepareAny(c, part))), add |= !picks.moves(s.in.size()); };
  for (const auto &piece : picks.pieces(live)) take(on(piece));
  if (alike.empty()) return sequence(steps, commute);

  // Operands that differ only from pick to pick are added up first.
  auto onPicksOnly = [&](const View &v) { return !hasUnits(v) && !v.l && extent(picks.dims, v) == 1; };
  bool simple = true;
  for (size_t v = 0; v < s.in.size(); v++) simple &= hasUnits(s.in[v]) || !picks.moves(v) || onPicksOnly(picks.views[v]);
  if (!simple) {
    for (const auto &piece : picks.pieces(alike)) take(on(piece));
    return sequence(steps, commute);
  }
  Sum rest = on({alike[0]}), all = on(alike), weight{Dims(all.dims.size(), 1), fieldView(c.scratch<Fe>(1), {})};
  for (size_t v = s.in.size(); v--;)
    if (onPicksOnly(picks.views[v])) weight.in.push_back(all.in[v]), rest.in.erase(rest.in.begin() + v);
  weight.dims.back() = alike.size(), rest.in.push_back(weight.out);
  steps.push_back(prepareSum(c, weight)), take(rest);
  return sequence(steps, commute);
}

#endif
}  // namespace

Step prepareGeneralSum(Card &c, Sum s) {
  simplify(s);
  if (!mayMeet(s)) return prepareHalves(c, s, s.add ? Add : Set);
  Sum zero{keptDims(s), s.out, {}, Fe{}};
  simplify(zero);
  return sequence({s.add ? Step() : prepareHalves(c, zero, Set), prepareHalves(c, s, Scatter)});
}

Step prepareSum(Card &c, Sum s) {
  simplify(s);
#ifdef MOD_G
  Step step = Offers<Step, const Sum &>::first(c, s);
  return step ? step : prepareGeneralSum(c, s);
#else
  Step zeros = skipPadding(c, s);
  simplify(s);
  Step step = Offers<Step, const Sum &>::first(c, s);
  if (!step) step = prepareFold(c, s);
  for (View &v : s.in)
    if (!step && v.form) {
      Step first = writeOut(c, v);
      step = sequence({first, prepareSum(c, s)});
    }
  for (View &v : s.in)
    if (!step && v.b->bf16.is && !v.l && volume(s.dims) >= std::max<i64>(1 << 20, 16 * extent(s.dims, v))) {  // decoded once
      Sum decode{Dims(s.dims.size(), 1), fieldView(c.scratch<Fe>(extent(s.dims, v)), Dims(s.dims.size())), {v}};
      for (int d = s.dims.size(); d--;)
        if (v.stride(d)) decode.out.s[d] = volume(decode.dims), decode.dims[d] = s.dims[d];
      v = decode.out, step = sequence({prepareGeneralSum(c, decode), prepareSum(c, s)});
    }
  if (!step) step = prepareGeneralSum(c, s);
  return zeros ? sequence({zeros, step}) : step;
#endif
}

// A linear sum-check adds up the cards' messages, so its one secret needn't be added up first.
static bool staysInParts(const Sum &s) {
  const Block &out = (const Block &)*s.out.b;
  if (out.each || s.add || s.out.l || s.out.c || s.in.size() != 1 || !s.in[0].b->each || volume(s.dims) != out.n || out.writers != 1) return false;
  if (given("trace") || given("dump") || given("last-sums") || given("balance") || !out.lastUse || out.lastUse->op != "sumcheck") return false;
  const Json &summands = out.lastUse->json["summands"];
  auto isOther = [&](const Json &x) { return x["secret"].flag() != (x["b"].text == out.name) || x["pow"].num(1) != 1 || program.names.at(x["b"].text)->each || x["c"].num(); };
  return summands.size() == 1 && std::ranges::none_of(summands[0]["in"], isOther) && std::ranges::count_if(summands[0]["in"], [](auto &x) { return x["secret"].flag(); }) == 1 &&
         std::none_of((const Line *)currentLine + 1, out.lastUse, [&](const Line &line) { return std::ranges::count(line.uses, &out); });
}

INSTRUCTION(sum) {
  Sum s{j["dims"].nums(), c.view(j["out"]), {}, j["scale"].fe(1), j["add"].flag(), j["sparse"].flag()};
  for (const Json &v : j["in"]) s.in.push_back(c.view(v));
  REQUIRE(s.out.b->kind == Buffer::Field || s.out.b->kind == Buffer::G127);
#ifdef MOD_G
  REQUIRE(!(s.scale.hi >> 63) && j["scale"].real() <= 0x1p127);
#endif
  if (DRAWN_PRIME) s.scale = fromSigned(j["scale"].num(1));
  if (!volume(s.dims)) return {};
  i64 &run = c.attached<EqualRuns>(*s.out.b).run = 1;
  for (int d = s.dims.size(); d-- && !s.add && !s.out.l && volume(s.dims) == s.out.b->n && ((const Block *)s.out.b)->writers == 1; run *= s.dims[d])
    if (s.out.stride(d) != run || std::ranges::any_of(s.in, [&](const View &v) { return v.l || v.stride(d); })) break;
#ifdef CHAIN
  if (hasUnits(s.out) || std::ranges::any_of(s.in, hasUnits)) return prepareLive(c, s);
#endif
  if (!staysInParts(s)) return prepareAny(c, s);
  c.attached<InParts>(*s.out.b).is = true;
  return prepareSum(c, s);
}

INSTRUCTION(zero) {
  Fe *out = c.at<Fe>(j["out"]);
  i64 n = ceilDiv(c.buffer(j["out"]).bytes, sizeof(Fe));
  if (n && n <= 1 << 20) return prepareGeneralSum(c, {{n}, fieldView(out, {1}), {}, Fe{}});
  return [=, &c] { CUDA(cudaMemsetAsync(out, 0, n * sizeof(Fe), c.stream)); };
}
