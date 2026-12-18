// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Finds the buffers with units (units.h), and picks their live runs.
#include "units.h"

#include <numeric>
#include <ranges>
#include <set>

#include "g127.h"
#include "runtime.h"

// A buffer stays whole unless all lines that use it know of units.
void findUnits() {
  static const std::set<std::string> careful{"sum", "zero", "copy", "power", "subsets", "trees", "sumcheck", "gather", "bitcommit", "bitfold", "bitopen"};
  std::set<std::string_view> whole;
  std::function<void(const Json &)> keep = [&](const Json &j) {
    if (j.type == Json::String) whole.insert(j.text);
    std::ranges::for_each(j.items, keep);
  };
  for (const Line &line : program.lines)
    if (!careful.count(line.op) && !line.op.starts_with("call ")) keep(line.json);
  for (const Line &line : program.lines)
    for (const Json &piece : line.json["pieces"])
      if (program.names.at(piece.text)->unit % 2048) keep(piece);  // not whole pages of a message

  const Json &live = (*program.config)["live"];
  for (Block &b : program.buffers) {
    if (!b.unit || !live.has(b.unitKey) || whole.count(b.name) || given("all-units") || (given("replay") && !given("live"))) continue;
    REQUIRE(b.each && b.n % b.unit == 0 && ((b.kind == Buffer::Int && !b.bf16) || b.kind == Buffer::G127));
    Units units{b.unit, b.n / b.unit, std::vector<u32>(b.n / b.unit + 1)};
    const i64 first = b.numbers[2], n = b.numbers[3] ? b.numbers[3] : units.runs, stride = b.numbers[4];
    const Dims listed = live[b.unitKey].nums();
    for (i64 run = 0; run < units.runs; run++) units.before[run + 1] = units.before[run] + std::ranges::count(listed, first + run / n * stride + run % n);
    if (units.live() == units.runs) continue;
    b.n = (units.live() + (b.kind == Buffer::G127)) * b.unit, b.bytes = b.n * b.digits * b.entryBytes();
    b.units = std::make_shared<Units>(units);
  }
}

static __global__ void onesKernel(Bin *out, i64 n) {
  for (i64 i = blockIdx.x * 256l + threadIdx.x; i < n; i += gridDim.x * 256l) out[i] = Bin{1};
}

Step fillOnes(Card &c, const Buffer &b) {
  if (b.kind != Buffer::G127 || !b.units) return {};
  return [&c, n = b.units->size, out = (Bin *)(c.arenas[c.id] + offsetOf(&b)) + b.units->live() * b.units->size] {
    onesKernel<<<std::min<i64>(ceilDiv(n, 256), 8 * c.sms), 256, 0, c.stream>>>(out, n);
  };
}

Picks::Picks(Card &c, Dims all, std::vector<View> given) : views(given), at(given.size()) {
  auto cut = [&](int d, i64 n) {  // The dim keeps n indices, and a new one before it takes the rest.
    all.insert(all.begin() + d, all[d] / n), all[d + 1] = n;
    for (View &view : views)
      for (View *v = &view; v; v = v->l.get()) {
        if (v->l) v->l = std::make_shared<View>(*v->l);
        v->s.resize(all.size() - 1), v->s.insert(v->s.begin() + d, v->s[d] * n);
      }
  };
  for (const View &v : views)
    for (int d = 0; hasUnits(v) && d < all.size(); d++)
      if (const i64 size = v.b->units->size, s = v.stride(d); s > 0 && s < size && s * all[d] > size && size % s == 0 && all[d] % (size / s) == 0) cut(d, size / s);
  std::vector<int> between, within;
  for (int d = 0; d < all.size(); d++) {
    auto leaves = [&](const View &v) { return hasUnits(v) && v.stride(d) && v.stride(d) % v.b->units->size == 0; };
    (all[d] > 1 && std::ranges::any_of(views, leaves) ? between : within).push_back(d);
  }
  for (int d : within) dims.push_back(all[d]);
  std::ranges::stable_sort(between, std::greater(), [&](int d) { return std::ranges::find_if(views, hasUnits)->stride(d); });

  i64 count = 1;
  for (int d : between) count *= all[d];
  REQUIRE(count <= 1 << 20);
  dead.assign(count, true);
  for (size_t k = 0; k < views.size(); k++) {
    View &v = views[k];
    const Units *units = v.b->units.get();
    for (i64 i = 0; i < count; i++) {
      i64 entry = 0, rest = i;
      for (int d : between | std::views::reverse) entry += rest % all[d] * v.stride(d), rest /= all[d];
      if (units) dead[i] = dead[i] && !units->isLive((v.o + entry) / units->size);
      at[k].push_back(units ? units->place(v.o + entry) : entry);
    }
    i64 last = units ? v.o % units->size : 0;
    for (View *level = &v; level; level = level->l.get()) {
      if (level->l) level->l = std::make_shared<View>(*level->l);
      Dims kept;
      for (int d : within) kept.push_back(level->stride(d));
      for (int d : between) REQUIRE(level == &v || !level->stride(d));
      level->s = kept;
    }
    if (!units) continue;
    for (size_t d = 0; d < dims.size(); d++) last += v.s[d] * (dims[d] - 1);
    REQUIRE(!v.l && !v.c && last < units->size && std::ranges::none_of(v.s, [](i64 s) { return s < 0; }));
    v.p = c.arenas[c.id] + offsetOf(v.b), v.o = 0;
  }
}

std::vector<u32> Picks::liveIn(int v) const {
  std::vector<u32> live;
  for (u32 i = 0; i < count(); i++)
    if (!isDead(v, i)) live.push_back(i);
  return live;
}

std::vector<std::vector<u32>> Picks::pieces(const std::vector<u32> &picks) const {
  std::vector<std::vector<u32>> all;
  for (u32 i : picks) {
    auto fits = [&](const Dims &x) {
      const auto &last = all.back();
      return last.size() > 1 ? x[i] - x[last.back()] == x[last[1]] - x[last[0]] : x[i] >= x[last[0]];
    };
    (all.empty() || !std::ranges::all_of(at, fits) ? all.emplace_back() : all.back()).push_back(i);
  }
  return all;
}

std::vector<View> Picks::on(Card &c, const std::vector<u32> &picks) const {
  std::vector<View> all = views;
  for (size_t k = 0; k < all.size() && !picks.empty(); k++) {
    View &v = all[k];
    Dims steps;
    for (u32 i : picks) steps.push_back(at[k][i]);
    const i64 least = std::ranges::min(steps), step = steps.size() > 1 ? steps[1] - steps[0] : 0;
    bool even = step >= 0;
    for (size_t i = 0; i < steps.size(); i++) steps[i] -= least, even &= steps[i] == step * (i64)i;
    v.o += least, v.p = (char *)v.p + least * v.b->entryBytes();
    v.s.push_back(even ? step : 0);
    if (even) continue;
    i64 common = 0;
    for (i64 x : steps) common = std::gcd(common, x);
    std::vector<u32> list;
    for (i64 x : steps) list.push_back(x / common);
    REQUIRE(!v.l);
    Dims strides(dims.size() + 1);
    strides.back() = 1;
    v.ls = common, v.l = std::make_shared<View>(listView(c.constant(list), strides));
  }
  return all;
}

// Where a tree's leaves name each entry many times, they come from the cache.
void findLeaves() {
  if (given("trace") || given("dump") || given("last-sums") || given("all-leaves")) return;
  std::map<std::string_view, std::vector<Line *>> users;
  for (Line &line : program.lines)
    if (const Json &j = line.json; line.op == "trees" && !j["top"].flag() && j["lines"].num() == j["rows"].num() && j["lines"].num() * j["width"].num() >= 4 * j["size"].num())
      users[j["out"][0]["b"].text];
  std::function<void(Line &, const Json &)> find = [&](Line &line, const Json &j) {
    if (auto it = users.find(j.text); j.type == Json::String && it != users.end() && !std::ranges::count(it->second, &line)) it->second.push_back(&line);
    for (const Json &item : j.items) find(line, item);
  };
  for (Line &line : program.lines) find(line, line.json);
  for (auto &[name, lines] : users) {
    if (lines.size() != 2 || lines[1]->op != "sumcheck" || lines[1]->json.has("prime")) continue;
    Block &b = *program.names.at(name);
    if (b.units && !program.names.at(lines[0]->json["in"]["b"].text)->units) continue;
    b.leavesOf = new Json(lines[0]->json), b.bytes = 0;
    Json &reads = const_cast<Json &>(lines[1]->json).items.emplace_back(Json{Json::Array, "leaves"});
    reads.items = {lines[0]->json["in"]["b"], lines[0]->json["wires"]["b"]};
  }
}
