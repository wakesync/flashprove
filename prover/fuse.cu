// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Most instructions are small. So each run of steps that only
// launch kernels is sorted into levels of independent tasks, and the small tasks of a level share one launch.
// Several levels make a stage, whose larger tasks run beside one another.
#include <set>
#include <span>
#include <utility>

#include "runtime.h"
#include "sides.h"
#include "views.h"

using namespace tasks;

namespace {

constexpr int MOST_BLOCKS = 4096;  // of a small task
constexpr int MOST_STEPS = 4096;   // of a run, in which every two are compared

// Instructions that only launch kernels. Those of the first kind may go to the sides, but for steps that are inOrder().
const std::set<std::string> FREE = {"zero", "const", "words", "lay", "sum", "copy", "index", "eq", "bitweights", "powers", "coins", "coinbits", "draw", "random",
                                    "values", "formula", "lanefolds", "binary", "subsets", "bitsum", "gram", "bytes", "unroll", "weigh", "windows", "raise", "ring",
                                    "spell", "advice", "digitsum", "tobits", "divide", "digitfold", "limbsums", "call exact_words", "call exact_fold", "power", "recast", "trees"};
const std::set<std::string> ORDERED = {"spread"};

// Bytes of the card's memory that a line uses.
struct Use {
  size_t start, end;
  bool written, added = false;
};

std::vector<Use> usesOf(const Card &c, Line &line, bool commutes) {
  currentLine = &line;
  const Block &scratch = line.ownScratch();
  std::vector<Use> uses{{scratch.offset, scratch.offset + scratch.bytes, true}};
  for (const Block &b : line.apart) uses.push_back({b.offset, b.offset + b.bytes, true});
  if (line.op != "sum" && line.op != "copy") {
    const bool adds = line.op == "subsets" || line.op == "bitsum" || line.op == "ring" || line.op == "raise" || line.op == "digitfold";
    const char *shared = adds ? "out" : line.op == "gram" && line.json.has("L") ? "L" : nullptr;  // Each gram has its own part of L.
    for (Block *b : line.uses) {
      const bool written = std::ranges::count(line.writes, b);
      uses.push_back({offsetOf(b), offsetOf(b) + b->bytes, written, shared && b == &c.buffer(line.json[shared])});
    }
    return uses;
  }
  Dims dims = line.json["dims"].nums();
  std::set<const Buffer *> others(line.uses.begin(), line.uses.end());
  auto add = [&](const View &v, bool written) {
    for (const View *seen = &v; seen; seen = seen->l.get()) others.erase(seen->b);
    i64 ends[2] = {v.o, v.o + 1};
    ends[v.c > 0] += v.c * (c.cards - 1);
    for (size_t d = 0; d < dims.size(); d++) ends[v.stride(d) > 0] += v.stride(d) * (dims[d] - 1);
    if (v.l || v.b->units || (v.b->kind != Buffer::Field && v.b->kind != Buffer::G127)) uses.push_back({offsetOf(v.b), offsetOf(v.b) + v.b->bytes, written});
    else uses.push_back({offsetOf(v.b) + ends[0] * sizeof(Fe), offsetOf(v.b) + ends[1] * sizeof(Fe), written});
    for (const View *list = v.l.get(); list; list = list->l.get()) uses.push_back({offsetOf(list->b), offsetOf(list->b) + list->b->bytes, false});
  };
  const size_t out = uses.size();
  add(c.view(line.json["out"]), true);
  uses[out].added = commutes && line.json["add"].flag();
  const Json &in = line.json["in"];
  for (const Json &v : line.op == "copy" ? std::span(&in, 1) : in.items) {
    add(c.view(v), c.buffer(v).bytes && v["form"].has("planes"));  // A pair's fold writes its room.
    for (const char *key : {"codes", "cells", "planes"})
      if (v["form"].has(key)) add(c.view(v["form"][key]), false);
  }
  for (const Buffer *b : others) uses.push_back({offsetOf(b), offsetOf(b) + b->bytes, false});
  return uses;
}

bool clash(const std::vector<Use> &these, const std::vector<Use> &those) {
  for (const Use &a : these)
    for (const Use &b : those)
      if ((a.written || b.written) && !(a.added && b.added) && a.start < b.end && b.start < a.end) return true;
  return false;
}

struct Level {
  Line *line;
  std::map<Task::Bundler, std::vector<const Task *>> small;
  Steps ordered;

  void addTo(Card &c, Steps &steps) {
    for (auto &[bundle, own] : small)
      for (std::span left = own; size_t n = std::min<size_t>(left.size(), IN_BUNDLE); left = left.subspan(n)) steps.emplace_back(line, bundle(c, left.first(n)));
    steps.insert(steps.end(), ordered.begin(), ordered.end());
  }
};

struct Stage {
  static constexpr size_t LONG = 128 << 20, START = 32 << 20;  // bytes of a long task, and as many as any task takes to start
  struct Free {
    Line *line;
    Step step;
    size_t bytes;
    int side;
  };
  std::map<int, Level> levels;
  std::vector<Free> free;
  int fork = 0;  // the first level that none of those needs

  void addTo(Card &c, Steps &steps) {
    Steps beside;
    for (auto &[number, level] : levels) level.addTo(c, number < fork ? steps : beside);
    std::ranges::stable_sort(free, std::greater(), &Free::bytes);
    if (beside.empty() && !free.empty()) beside.emplace_back(free.back().line, free.back().step), free.pop_back();
    if (free.empty()) return (void)steps.insert(steps.end(), beside.begin(), beside.end());

    size_t loads[Sides::COUNT] = {};
    for (Free &task : free) {
      task.side = (task.bytes < LONG ? std::min_element(loads + Sides::SLOW, std::end(loads)) : std::min_element(loads, loads + Sides::SLOW)) - loads;
      loads[task.side] += START + task.bytes;
    }
    steps.emplace_back(free[0].line, [&c, &sides = c.state<Sides>(), free = free, beside] {
      sides.fork(c);
      for (auto &task : free) currentLine = task.line, sides.run(c, task.side, task.step);
      for (auto &[line, step] : beside) currentLine = line, step();
      sides.join(c);
    });
  }
};

void fuseRun(Card &c, std::span<const Steps::value_type> run, Steps &fused) {
  using Time = std::pair<int, int>;  // a stage and a level
  std::map<int, Stage> stages;
  std::deque<Step> parts;
  std::vector<std::vector<Use>> uses;
  std::vector<Time> ends;  // after a line's last task
  Time lastOrdered;
  for (auto &[line, step] : run) {
    const Sequence &tasks = *parts.emplace_back(sequence({step})).target<Sequence>();
    size_t bytes = 0;
    for (const Use &use : uses.emplace_back(usesOf(c, *line, !tasks.empty() && tasks.back().commutes))) bytes += use.end - use.start;
    Time time;
    for (size_t k = ends.size(); k--;)
      if (ends[k] > time && clash(uses[k], uses.back())) time = ends[k];
    for (const Task &task : tasks) {
      if (task.kind != Kind::Alone && task.blocks <= MOST_BLOCKS) {
        Level &level = stages[time.first].levels[time.second++];
        level.line = line, level.small[task.bundler].push_back(&task);
      } else if (task.ordered || ORDERED.count(line->op)) {
        time = lastOrdered = std::max(time, lastOrdered);
        stages[time.first].levels[time.second++].ordered.emplace_back(line, task.alone);
      } else {
        Stage &stage = stages[time.first++];
        stage.free.push_back({line, task.alone, bytes}), stage.fork = std::max(stage.fork, std::exchange(time.second, 0));
      }
    }
    ends.push_back(time);
  }
  for (auto &[number, stage] : stages) stage.addTo(c, fused);
}

}  // namespace

bool onlyLaunches(const Line &line) { return (FREE.count(line.op) || ORDERED.count(line.op)); }

Steps fuse(Card &c, const Steps &steps) {
  Steps fused;
  for (auto start = steps.begin(); start != steps.end();) {
    auto end = std::find_if_not(start, std::ranges::next(start, MOST_STEPS, steps.end()), [](auto &step) { return onlyLaunches(*step.first); });
    if (end == start) fused.push_back(*end++);
    else fuseRun(c, {start, end}, fused);
    start = end;
  }
  return fused;
}
