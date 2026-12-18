// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Notes, while a program loads, which buffers lack their repeats (padding.h).
#include "padding.h"

#include <mutex>
#include <utility>

#include "runtime.h"

namespace {

constexpr i64 ZERO = -1;

// An entry of the config's list "alike". A row has one label for each of its equal parts.
struct Layout {
  std::vector<i64> labels;
  i64 rows = 1;
  bool constant = false;
  i64 beat = 1;  // places that repeat together
};

struct Repeats {
  const Layout *layout = nullptr;
  bool looked = false;
  u32 missing = 0;   // a bit for each track
  int promises = 0;  // of the current instruction
};

std::map<const Buffer *, Layout> readLayouts(const Card &c) {
  std::unordered_map<std::string_view, const Json *> entries, tables;
  std::map<const Buffer *, Layout> all;
  for (const Json &entry : (*program.config)["alike"])
    for (const Json &name : entry["buffers"]) entries[name.text] = &entry;
  auto stem = [](std::string_view name) { return name.substr(0, name.rfind('.')); };  // the same if it is made again
  for (const Line &line : program.lines)
    if (line.op == "gram") tables[line.json["planes"]["b"].text] = &line.json;
  std::map<std::pair<std::string_view, i64>, const Json *> bySize;  // The head's turns share a stem.
  for (const Block &b : program.buffers)
    if (tables.count(b.name)) bySize[{stem(b.name), b.n}] = tables[b.name];
  for (const Block &b : program.buffers) {
    const std::string_view name = std::string_view(b.name).substr(b.name.starts_with("spare ") ? 6 : 0);  // of a call that runs twice
    auto entry = entries.find(stem(name));
    if (entry == entries.end() || !(*entry->second)["labels"].size()) continue;
    const Json &labels = (*entry->second)["labels"], *table = entry->second->has("live") ? bySize[{stem(name), b.n}] : tables[name];
    i64 rows = b.kind == Buffer::Planes ? 0 : b.n / (*entry->second)["row"].num();
    if (table) rows = (*table)["J2"].num() == 1 && labels.size() > 1 ? 1 : (*table)["J1"].num() * (*table)["A"].num();
    if (rows) all[&b] = {labels.nums(), rows, (*entry->second)["constant"].flag()};
    if (table && entry->second->has("live")) {  // All places after a row's live entries are alike, however the row is cut.
      const i64 places = (*table)["J2"].num(), live = ceilDiv((*entry->second)["live"].num() * places, (*entry->second)["row"].num());
      all[&b] = {std::vector<i64>(places, labels.items.back().num()), (*table)["J1"].num() * (*table)["A"].num(), false};
      const i64 beat = all[&b].beat = ceilDiv(places, (*entry->second)["items"].num(places));
      for (i64 i = 0; i < places; i++) all[&b].labels[i] = i < live ? i : all[&b].labels[i] - 2 * (i % beat);
    }
  }
  for (const Line &line : program.lines)
    if (line.op == "call fetch") all.erase(line.writes[0]);  // weights may have the name of their output
  std::map<std::string, i64> places;  // of the tables that are hollow, and of their committed bits
  for (auto &[b, layout] : all)
    if (const std::string name(stem(b->name)); entries.count(name) && (*entries[name])["hollow"].flag()) {
      if (b->kind == Buffer::Int) hollow(c, *b, {{(i64)b->bytes, 4, ZEROS}});
      if (b->kind == Buffer::Planes) places[name] = places[name + "/codes"] = layout.rows * layout.labels.size() / layout.beat;
    }
  for (const Block &b : program.buffers)
    if (auto own = places.find(std::string(stem(b.name))); own != places.end() && b.kind == Buffer::Planes) hollow(c, b, {{4 * b.n, 4 * b.n / own->second}});
  for (auto [name, table] : tables) {
    const std::string_view source = name.starts_with("copy of ") ? stem(name).substr(8) : name.substr(0, name.find("/copy/second."));
    if (const Block &b = *program.names.at(name); table && b.writers == 1 && places.count(std::string(source))) hollow(c, b, {{4 * b.n, 4 * (*table)["R"].num()}});
  }
  for (const Json &entry : (*program.config)["hollow"])
    for (const Block &b : program.buffers)
      if (std::ranges::count(entry["buffers"], stem(b.name), &Json::text)) hollow(c, b, {{(i64)b.bytes, entry["period"].num()}});
  return all;
}

Repeats &repeatsOf(Card &c, const Buffer &b) {
  auto [entry, isNew] = c.state<std::map<const Json *, decltype(readLayouts(c))>>().try_emplace(program.config);
  if (isNew && c.option("padding") == "skip") entry->second = readLayouts(c);
  const auto &layouts = entry->second;
  Repeats &r = c.slot<Repeats>(&b);
  if (!std::exchange(r.looked, true) && layouts.count(&b)) r.layout = &layouts.at(&b);
  return r;
}

Sources cut(const Layout *layout, i64 items) {
  if (!layout || !items || items % layout->rows || items >> 32) return {};
  const auto &labels = layout->labels;
  const i64 n = items / layout->rows, parts = labels.size();
  if (n % parts && parts % n) return {};
  const i64 inPart = ceilDiv(n, parts), inItem = ceilDiv(parts, n);
  std::map<std::vector<i64>, u32> first;
  Sources sources;
  for (auto label = labels.begin(); label != labels.end(); label += inItem) {
    u32 start = first.try_emplace({label, label + inItem}, sources.size()).first->second;
    for (u32 i = 0; i < inPart; i++) sources.push_back(start + i);
  }
  return first.size() * inPart < n ? sources : Sources();
}

// Whether no item spans several parts.
bool isFine(const Repeats &r, const Sources &sources) { return r.layout && sources.size() >= r.layout->labels.size(); }

// A block takes one row of one digit.
__global__ void repeatPieces(uint4 *buffer, u32 pitch, const uint2 *moves, u32 count) {
  uint4 *row = buffer + (i64)blockIdx.x * pitch;
  for (u32 i = threadIdx.x; i < count; i += blockDim.x) row[moves[i].x] = __ldg(row + moves[i].y);
}

uint4 *piecesOf(const Card &c, const Buffer &b) { return (uint4 *)(c.arenas[c.id] + offsetOf(&b)); }
i64 piecesInDigit(const Buffer &b) { return b.n * b.entryBytes() / sizeof(uint4); }

Step prepareRepeats(Card &c, const Buffer &b, const Layout &layout) {
  const Sources sources = cut(&layout, piecesInDigit(b));
  std::vector<uint2> moves;
  for (u32 i = 0; i < sources.size(); i++)
    if (sources[i] != i) moves.push_back({i, sources[i]});
  REQUIRE(moves.size());
  const u32 pitch = sources.size(), count = moves.size(), rows = layout.rows * b.digits;
  return [=, &c, buffer = piecesOf(c, b), list = c.constant(moves)] {
    repeatPieces<<<rows, count > 128 ? 256 : 64, 0, c.stream>>>(buffer, pitch, list, count);
  };
}

// The first row of each digit of a constant buffer.
struct FirstRows {
  uint4 *buffer, *saved;
  u32 rows, pitch, digits;
  Distinct pieces;
};

__global__ void restoreRows(FirstRows x) {
  const u32 count = x.pieces.among(x.pitch), i = blockIdx.x * blockDim.x + threadIdx.x, row = i / count, piece = x.pieces.inRow(i % count);
  if (row < x.rows) x.buffer[((i64)blockIdx.y * x.rows + row) * x.pitch + piece] = x.saved[blockIdx.y * x.pitch + piece];
}

// A call whose outputs are the same for all texts runs only in the first batch, unless its proof was dropped.
Step runOnce(Card &c, const Line &line, std::vector<Step> steps) {
  std::vector<FirstRows> outputs;
  for (const Block *b : line.writes) {
    Repeats &r = repeatsOf(c, *b);
    const Sources sources = cut(r.layout, piecesInDigit(*b));
    FirstRows &x = outputs.emplace_back(piecesOf(c, *b), nullptr, r.layout->rows, piecesInDigit(*b) / r.layout->rows, b->digits, Distinct(c, sources));
    REQUIRE((i64)x.rows * x.pitch * sizeof(uint4) == b->n * b->entryBytes());
    if (!c.sizing) CUDA(cudaMalloc(&x.saved, x.digits * x.pitch * sizeof(uint4)));
    r.missing = sources.empty() ? 0 : ~0u;
  }
  return [=, &c, ran = std::make_shared<int>(-1)] {
    const bool first = *ran < 0 || *ran == lastDropped;
    if (first) *ran = c.batch;
    for (const Step &step : steps)
      if (first) step();
    for (const FirstRows &x : outputs) {
      const size_t bytes = x.pitch * sizeof(uint4);
      for (u32 d = 0; first && d < x.digits; d++)
        CUDA(cudaMemcpyAsync(x.saved + d * x.pitch, x.buffer + (i64)d * x.rows * x.pitch, bytes, cudaMemcpyDeviceToDevice, c.stream));
      restoreRows<<<dim3(ceilDiv(x.rows * x.pieces.among(x.pitch), 256), x.digits), 256, 0, c.stream>>>(x);
    }
  };
}

// What is written to hollow buffers stays.
Step atFirst(Card &c, Step step) {
  return [=, &c, ran = std::make_shared<int>(-1)] {
    if (*ran < lastWoken || *ran == lastDropped) *ran = c.batch, step();
  };
}

int mentions(const Json &j, std::string_view name) {
  int count = j.type == Json::String && j.text == name;
  for (const Json &item : j) count += mentions(item, name);
  return count;
}

}  // namespace

Sources sourcesOf(Card &c, i64 items, const Buffers &buffers, const Buffers &inputs) {
  auto of = [&](const Buffer *b) -> Repeats & { return repeatsOf(c, *b); };
  if (c.batch >= 0 || items / rowsOf(c, *buffers[0]) > 1 << 16) return {};
  const Sources sources = cut(of(buffers[0]).layout, items);
  if (sources.empty() || std::ranges::any_of(buffers, [&](const Buffer *b) { return cut(of(b).layout, items) != sources; })) return {};
  for (const Buffer *b : buffers) of(b).promises += isFine(of(b), sources) || std::ranges::count(currentLine->writes, b);
  for (const Buffer *b : inputs) {
    const Sources its = cut(rowsOf(c, *b) == rowsOf(c, *buffers[0]) ? of(b).layout : nullptr, items);
    bool written = its.size() == sources.size() && isFine(of(b), its);
    for (u32 i = 0; written && i < its.size(); i++) written = its[i] == i || sources[i] != i;
    of(b).promises += written;
  }
  return sources;
}

Sources alike(Card &c, i64 items, const Buffer &b) { return cut(repeatsOf(c, b).layout, items); }

u32 zeroItem(Card &c, const Buffer &b, const Sources &sources) {
  if (sources.empty()) return 1;
  const auto &labels = repeatsOf(c, b).layout->labels;
  const u32 n = sources.size(), inItem = ceilDiv(labels.size(), n);
  u32 item = 0;
  for (; item < n; item++)
    if (auto first = labels.begin() + item * labels.size() / n; std::count(first, first + inItem, ZERO) == inItem) break;
  return item;
}

i64 rowsOf(Card &c, const Buffer &b) { return repeatsOf(c, b).layout ? repeatsOf(c, b).layout->rows : 1; }

void inheritRepeats(Card &c, const Json &form, const Json &table) {
  Repeats &r = repeatsOf(c, c.buffer(form));
  const Layout *layout = repeatsOf(c, c.buffer(table)).layout;
  const int grain = c.buffer(form).kind == Buffer::Planes ? 4 : 32;
  if (c.batch >= 0 || r.layout || !layout || c.buffer(form).n % (grain * layout->rows * layout->labels.size())) return;
  Layout &own = c.attached<Layout>(form) = *layout;
  std::ranges::replace(own.labels, ZERO, ZERO - 1);  // a form may have a constant
  r.layout = &own;
}

Windows nonzeroWindows(Card &c, const Buffer &b) {
  if (const Live &live = c.slot<Live>(&b); live.known) {
    const i64 width = live.columns.room;
    return {{live.columns.own, width}, {live.rows.own * width, live.rows.room * width}, {live.end(), b.n}};
  }
  const Layout *layout = repeatsOf(c, b).layout;
  Windows windows;
  for (i64 room = 1, parts = layout ? layout->labels.size() : 0; room <= parts; room++) {
    i64 own = 0, entries = b.n / layout->rows / parts;
    if (parts % room) continue;
    for (i64 i = 0; i < parts; i++)
      if (layout->labels[i] != ZERO) own = std::max(own, i % room + 1);
    if (own < room) windows.emplace_back(own * entries, room * entries);
  }
  return windows;
}

void readsOnly(Card &c, const Buffer &b, const Windows &windows) {
  Repeats &r = repeatsOf(c, b);
  if (!r.missing) return;
  const i64 parts = r.layout->rows * r.layout->labels.size(), entries = b.n / parts;
  const Sources sources = cut(r.layout, parts);
  for (u32 i = 0; i < sources.size(); i++) {
    auto excludes = [&](auto window) { return window.second % entries == 0 && i * entries % window.second >= window.first; };
    if (sources[i] != i && std::ranges::none_of(windows, excludes)) return;
  }
  r.promises++;
}

Distinct::Distinct(Card &c, const Sources &of) {
  if (of.empty()) return;
  std::vector<u32> own, numbers;
  for (u32 i = 0; i < of.size(); i++) {
    numbers.push_back(of[i] == i ? own.size() : numbers[of[i]]);
    if (of[i] == i) own.push_back(i);
  }
  items = c.constant(own), ranks = c.constant(numbers), sources = c.constant(of), count = own.size(), all = of.size();
}

std::vector<Step> fillRepeats(Card &c, const Line &line, Step *step) {
  auto isConstant = [&](const Block *b) { return repeatsOf(c, *b).layout && repeatsOf(c, *b).layout->constant; };
  const bool once = step && *step && line.op.starts_with("call ") && line.writes.size() && std::ranges::all_of(line.writes, isConstant);
  std::vector<Step> steps;
  for (Block *b : line.uses) {
    if (b->kind != Buffer::Int && b->kind != Buffer::Planes) continue;
    Repeats &r = repeatsOf(c, *b);
    if (!r.layout) continue;
    if (std::exchange(r.promises, 0) >= mentions(line.json, b->name)) {
      if (std::ranges::count(line.writes, b)) r.missing = ~0u;
    } else if (r.missing >> c.track & 1) {
      if (!once) r.missing = c.track ? r.missing ^ 1 << c.track : 0;
      static std::mutex noting;
      if (std::lock_guard lock(noting); !once) b->filled.emplace(line.scratch.first, line.aside ? line.aside->scratch.still.begin()->second : line.scratch.first);
      steps.push_back(prepareRepeats(c, *b, *r.layout));
      if (b->hollow) steps.back() = atFirst(c, steps.back());
    }
  }
  if (step && *step && line.op.starts_with("call ") && line.op != "call await" && line.writes.size() && std::ranges::all_of(line.writes, &Block::hollow)) *step = atFirst(c, *step);
  if (once) steps.push_back(*step), *step = runOnce(c, line, std::exchange(steps, {}));
  return steps;
}
