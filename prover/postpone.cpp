// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// --check with --defer. The verifier's checks are affine in the opened columns. So the cards run them with zeros in
// place of the missing columns, and a batch later the host adds the columns' part, by the few sums that they reach.
#include <cstring>
#include <numeric>
#include <set>
#include <utility>

#include "opening.h"
#include "runtime.h"

namespace {

// What the columns add to the entries of buffers, by card and entry.
using Changes = std::map<std::tuple<const Buffer *, int, i64>, Fe>;
using Task = std::function<void(Changes &)>;
std::vector<Task> tasks;  // of this batch, on the first card's thread

struct Reached : std::set<const Buffer *> {};

Fe &change(Changes &changes, const View &v, int card, i64 entry) { return changes[{v.b, v.b->each * card, v.o + v.c * card + entry}]; }

// Where a view's entry number i lies, counted from its first.
i64 entryOf(const View &v, const std::vector<i64> &dims, i64 i) {
  i64 entry = 0;
  for (size_t d = 0; d < dims.size(); i /= dims[d++]) entry += i % dims[d] * v.stride(d);
  return entry;
}

bool hasList(const View &v) { return v.l != nullptr; }
i64 countOf(const std::vector<i64> &dims) { return std::accumulate(dims.begin(), dims.end(), 1l, std::multiplies()); }

// A view's entries, card after card.
std::vector<Fe> bring(Card &c, const View &v, const std::vector<i64> &dims) {
  i64 ends[2] = {0, 1};
  for (size_t d = 0; d < dims.size(); d++) ends[v.stride(d) > 0] += v.stride(d) * (dims[d] - 1);
  const Fe *all = (const Fe *)c.fetch((Fe *)v.p + ends[0], (ends[1] - ends[0]) * sizeof(Fe), true) - ends[0];
  std::vector<Fe> entries;
  for (int k = 0; k < c.cards; k++, all += ends[1] - ends[0])
    for (i64 i = 0; i < countOf(dims); i++) entries.push_back(all[entryOf(v, dims, i)]);
  return entries;
}

void later(const Card &c, Task task) {
  if (c.id == 0) tasks.push_back(std::move(task));
}

Step postponeOpen(Card &c, const Json &j, Step step) {
  return [=, &c, &j, out = c.view(j["out"]), t = j["t"].num(), rows = j["rows"].num()] {
    const char *place = proofSoFar().end();
    step();
    if (!c.deferring) return;
    CUDA(cudaMemsetAsync(out.p, 0, rows * t * sizeof(Fe), c.stream));
    later(c, [=, &c, opening = Opening(c, j)](Changes &changes) {
      for (int k = 0; k < c.cards; k++)
        for (i64 i = 0; i < rows * t; i++) memcpy(&change(changes, out, k, i), place + opening.valueAt(i % t, i / t, k), sizeof(Fe));
    });
  };
}

Step postponeCheck(Card &c, const Json &j, Step step) {
  View in = c.view(j["in"]);
  in.s = {1};
  return [=, &c, n = j["n"].num()] {
    if (!c.deferring) return step();
    later(c, [=, &c, rest = bring(c, in, {n})](Changes &changes) {
      for (i64 i = 0; i < c.cards * n; i++)
        if (rest[i] + change(changes, in, i / n, i % n) != Fe{}) *c.fault = CHECK_FAILS;
    });
  };
}

// Also for a copy. The step comes after the line's own, and saves the other operands.
Step postponeSum(Card &c, const Json &j, Reached &reached) {
  const View out = c.view(j["out"]);
  std::vector<View> changed, others;
  bool byCard = out.dependsOnCard();
  for (const Json &in : j["in"].type == Json::Array ? j["in"].items : std::vector{j["in"]}) {
    const View v = c.view(in);
    (reached.count(v.b) ? changed : others).push_back(v), byCard |= v.dependsOnCard();
  }
  if (changed.empty() && j["add"].flag()) return {};
  if (changed.empty()) others.clear();
  REQUIRE(changed.size() <= 1 && !out.l && std::ranges::none_of(changed, hasList) && std::ranges::none_of(others, hasList));
  reached.insert(out.b);

  return [=, &c, dims = j["dims"].nums(), scale = j["scale"].fe(1), add = j["add"].flag()] {
    if (!c.deferring) return;
    const i64 n = countOf(dims);
    std::vector<Fe> weights((byCard ? c.cards : 1) * n, scale);
    for (const View &v : others) std::ranges::transform(weights, bring(c, v, dims), weights.begin(), std::multiplies());
    later(c, [=](Changes &changes) {
      auto at = [&](const View &v, size_t i) -> Fe & { return change(changes, v, i / n, entryOf(v, dims, i % n)); };
      for (size_t i = 0; i < weights.size() && !add; i++) at(out, i) = Fe{};
      for (const View &v : changed)
        for (size_t i = 0; i < weights.size(); i++) at(out, i) += weights[i] * at(v, i);
    });
  };
}

}  // namespace

Step postpone(Card &c, const Line &line, Step &step) {
  const Json &j = line.json;
  auto &deferred = c.state<std::set<std::string_view>>();
  Reached &reached = c.state<Reached>();
  if (line.op == "early") deferred.insert(j["keep"].text);
  if (line.op == "reopen" && deferred.count(j["keep"].text)) {
    reached.insert(&c.buffer(j["out"])), step = postponeOpen(c, j, step);
  } else if (int uses = std::ranges::count_if(line.uses, [&](Block *b) { return reached.count(b); })) {
    if (line.op == "sumcheck" || line.op.ends_with("lanes")) {
      REQUIRE(uses == 1 && reached.count(&c.buffer(j["phi"])));  // these only add to phi
    } else if (line.op == "check") {
      step = postponeCheck(c, j, step);
    } else {
      REQUIRE(j["who"].text == "v" && (line.op == "sum" || line.op == "copy"));
      return postponeSum(c, j, reached);
    }
  }
  return {};
}

Step takePostponed() {
  return [own = std::make_shared<std::vector<Task>>(std::exchange(tasks, {}))] {
    Changes changes;
    for (const Task &task : *own) task(changes);
  };
}
