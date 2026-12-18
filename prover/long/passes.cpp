// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// --ahead and --under: lines that run beside others.
#include <numeric>
#include <ranges>
#include <set>

#include "runtime.h"

static bool contains(const auto &all, const auto &x) { return std::find(std::begin(all), std::end(all), x) != std::end(all); }

// The first lines that need neither coins nor keys go to the front, on a track of their own.
void setOpeningAside(std::vector<Line> &lines) {
  static const std::string_view plain[] = {"layout", "const", "zero", "sum", "copy", "index", "values", "formula"};
  const auto end = std::ranges::find_if(lines, [](const Line &x) { return x.op == "sums" || x.op == "aside" || x.op == "call " + options["ahead"]; });
  std::set<Block *> held, written;  // by lines that stay
  for (auto late = std::ranges::find(lines, "handover", &Line::op); late != lines.end(); late++) held.insert(late->uses.begin(), late->uses.end());
  if (held.empty()) return;
  auto meets = [](auto &blocks, auto &set) { return std::ranges::any_of(blocks, [&](Block *b) { return set.count(b); }); };
  auto track = [](const char *op, const char *json) { return Line{Json::parse(json), 0, op}; };
  std::vector<Line> all, first{track("aside", R"({"track":3,"spare":32})")}, rest;
  for (Line &x : std::span(lines.begin(), end)) {
    const bool free = (x.op.starts_with("call ") || contains(plain, x.op)) && !meets(x.uses, written) && !meets(x.writes, held);
    if (x.op == "call fetch" || (x.op == "const" && x.writes[0]->writers == 1)) all.push_back(std::move(x));
    else if (free) first.push_back(std::move(x));
    else held.insert(x.uses.begin(), x.uses.end()), written.insert(x.writes.begin(), x.writes.end()), rest.push_back(std::move(x));
  }
  first.push_back(track("aside", R"({"track":0})"));
  rest.insert(rest.begin(), track("join", R"({"track":3})"));
  program.opening = all.size(), program.opened = all.size() + first.size();
  for (auto part : {std::span(first), std::span(rest), std::span(end, lines.end())}) std::ranges::move(part, std::back_inserter(all));
  lines = std::move(all);
}

// A tick's end has many waits. So the next pass's lines up to one call start at the last root before the lanes, or the one before,
// and those up to another after the lanes. Other calls wait for them, since calls may share a heap.
void setPassesAside(std::vector<Line> &lines, const std::string &calls) {
  const size_t comma = calls.find(','), sooner = calls.starts_with('^');
  const std::string ends[] = {"call " + calls.substr(sooner, comma - sooner), "call " + calls.substr(comma + 1)};
  std::vector<std::pair<int, Line>> placed;  // before which line
  std::vector<int> place(lines.size());
  std::iota(place.begin(), place.end(), 0);
  auto track = [&](int at, const char *op, const char *json) { placed.emplace_back(at, Line{Json::parse(json), 0, op}); };
  for (int i = 0, roots[2] = {}, early = 0, calm = 0, check = 0, n = lines.size(); i < n; i++) {
    if (lines[i].op == "sums") early = calm = 0;
    if (lines[i].op == "join" && !calm) calm = i;  // Much memory is free from here on.
    if (lines[i].op == "commit") roots[1] = std::exchange(roots[0], i), early = early ? early : i;
    if (lines[i].op == "sumcheck") check = i;
    if (lines[i].op != "lanes") continue;
    auto next = [&](int from, std::string_view op) {
      while (from < n && lines[from].op != op && lines[from].op != "sums") from++;
      return from;
    };
    const int root = std::max(roots[sooner], early), first = next(i, "call await"), middle = next(first, ends[0]) + 1, end = next(middle - 1, ends[1]) + 1;
    if (end > n || lines[end - 1].op == "sums") continue;
    std::set<Block *> used, written;
    for (const Line &x : std::span(lines).subspan(first, end - first)) used.insert(x.uses.begin(), x.uses.end()), written.insert(x.writes.begin(), x.writes.end());
    auto meets = [](auto &blocks, auto &set) { return std::ranges::any_of(blocks, [&](Block *b) { return set.count(b); }); };
    if (std::any_of(&lines[root], &lines[first], [&](const Line &x) { return x.op != "call fetch" && (meets(x.writes, used) || meets(x.uses, written)); })) continue;
    const int join = std::find_if(&lines[root], &lines[first], [](const Line &x) { return x.op.starts_with("call ") && x.op != "call fetch"; }) - &lines[0];
    if (join < i) continue;
    auto move = [&](int k, int at) { placed.emplace_back(at, std::move(lines[k])), place[k] = -1; };
    for (int k = early; k < first; k++)
      if (lines[k].op == "call fetch") move(k, meets(lines[k].writes, used) ? early : check < k && k < i && !lines[k].writes[0]->each ? std::clamp(calm, early, k) : k);
    for (auto [at, from, to] : {std::array{root, first, middle}, {i + 1, middle, end}}) {
      track(at, "aside", R"({"track":3,"spare":32})");
      while (from < to) move(from++, at);
      track(at, "aside", R"({"track":0})");
    }
    track(join, "join", R"({"track":3})");
  }
  for (size_t k = 0; k < lines.size(); k++)
    if (place[k] >= 0) placed.emplace_back(k, std::move(lines[k]));
  std::ranges::stable_sort(placed, {}, &std::pair<int, Line>::first);
  lines.clear();
  std::ranges::move(placed | std::views::values, std::back_inserter(lines));
}
