// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The writer's loop (README.md): it seats texts, fills a step's rows, and reads the tokens that were picked.
#include <fstream>
#include <iostream>
#include <mutex>
#include <numeric>
#include <thread>

#include "care.h"
#include "files.h"
#include "held.h"
#include "seats.h"

namespace {

struct Text {
  size_t number, prompt, most;  // The last two count tokens.
  Digest seed;
  u32 temperature;
  std::vector<u32> tokens, pages;
  size_t fed = 0;  // tokens that the cache has
};

// All cards' threads share these.
std::mutex mutex;
std::deque<Text> waiting;
std::set<u32> ends;
const File *out;
std::atomic<size_t> unfinished, written;
std::atomic<bool> closed;  // No further requests will come.

void take(const std::string &line, i64 longest, i64 vocabulary) {
  static size_t count;
  const Json j = Json::parse(line);
  const std::string seed = j["seed"].str();
  Text t(count++, j["prompt"].size(), j["prompt"].size() + j["limit"].num(), Digest{}, j["temperature"].num());
  for (auto part : {"prompt", "begun"})
    for (i64 token : j[part].nums()) REQUIRE(token >= 0 && token < vocabulary), t.tokens.push_back(token);
  REQUIRE(seed.size() == 64 && t.temperature <= 320 && t.prompt && t.tokens.size() < t.most && t.most <= longest + 1);
  for (int i = 0; i < 32; i++) ((u8 *)&t.seed)[i] = std::stoi(seed.substr(2 * i, 2), nullptr, 16);
  std::lock_guard lock(mutex);
  waiting.push_back(std::move(t)), unfinished++;
}

void readRequests(Card &c) {
  const std::string text = given("ends") ? File(options["ends"]).all() : "[]";
  for (i64 token : Json::parse(text).nums()) ends.insert(token);
  out = options["proof"] == "-" ? new File("/dev/stdout", O_WRONLY | O_APPEND) : new File(options["proof"], O_WRONLY | O_CREAT | O_EXCL);
  auto read = [longest = c.config()["longest"].num(), vocabulary = c.state<Seats>().vocabulary](auto &&file) {
    for (std::string line; getline(file, line);) take(line, longest, vocabulary);
    closed = true;
  };
  if (given("requests")) read(std::ifstream(options["requests"]));
  else std::ios::sync_with_stdio(false), std::thread([=] { read(std::cin); }).detach();  // So a wait for input holds no lock that a failure needs.
}

void tell(const Text &t, const std::string &key) {
  std::string line = "{\"number\": " + std::to_string(t.number) + ", \"" + key + "\": [";
  for (size_t i = t.prompt; i < t.tokens.size(); i++) line += (i > t.prompt ? ", " : "") + std::to_string(t.tokens[i]);
  static std::mutex writing;
  const Waiting waits;
  std::lock_guard lock(writing);
  line += "]}\n", out->write(line.data(), line.size()), unfinished--;
}

struct Table {
  static constexpr int PAGE = Seated::PAGE;
  static constexpr size_t SHORT = 1024;
  Card &c;
  Seats &seats = c.state<Seats>();
  Pool &pool = c.state<Pool>();
  // For long requests the first card's table deals the rows of all, since each card has some heads of all texts.
  const size_t parts = c.config()["by_heads"].flag() ? c.cards : 1, part = c.id % parts, tile = c.config()["by_heads"].flag() ? Seated::TILE : 1 << 30;
  const size_t rows = parts * c.config()["positions"].num(), pagesASeat = ceilDiv(c.config()["longest"].num(), PAGE);
  const size_t chunk = std::stoi(c.option("chunk", "1000000"));
  static inline Table *tables[MAX_CARDS];
  std::vector<std::pair<int, Text>> seated;  // with their seats, in the order of their coming
  std::vector<u32> freeSeats, freePages, pages, tokens, positions, seatOf, picked;
  std::vector<Stint> stints;
  std::vector<Wish> wishes, ownWishes;

  size_t used;  // rows
  u32 *ownPicks;

  template <class T> T *room(size_t n) { return (T *)pool.take(n * sizeof(T)); }

  explicit Table(Card &c) : c(c) {
    auto total = [](const Seats::Wanted &all) { return std::accumulate(all.begin(), all.end(), size_t(1), [](size_t sum, auto &x) { return sum + x.first; }); };
    seats.now = {room<Stint>(rows), room<u32>(rows), room<u32>(rows), nullptr, 0, 0, (int)pagesASeat};
    seats.wishes = room<Wish>(rows), seats.picked = room<u32>(rows);
    // Unless told otherwise, as many seats as fit at half the greatest length or at 512 tokens, or 256 for long requests. A quarter of the rows is left to prompts.
    const size_t page = PAGE * total(seats.caches), spare = 256 * (seats.caches.size() + seats.states.size()), left = pool.left() - std::min(pool.left(), spare);
    const size_t count = std::min(rows - rows / 4, given("seats") ? std::stoul(options["seats"]) : parts > 1 ? 256 : left / (total(seats.states) + page * std::min(pagesASeat, SHORT / PAGE) / 2));
    seats.now.pages = room<u32>(count * pagesASeat);
    for (auto [bytes, p] : seats.states) *p = pool.take(bytes * count);
    freeSeats.resize(count), freePages.resize(std::min({(pool.left() - std::min(pool.left(), spare)) / page, count * pagesASeat, std::stoul(c.option("pages", "999999999"))})), pages.resize(count * pagesASeat);
    if (freePages.size() < pagesASeat) fail("there is no room for a text; raise --parked");
    for (auto [bytes, p] : seats.caches) *p = pool.take(bytes * PAGE * freePages.size());
    tables[c.id] = this, c.hostBarrier();
    for (size_t k = 1; k < parts && !part; k++) freePages.resize(std::min(freePages.size(), tables[k]->freePages.size()));
    for (auto *all : {&freeSeats, &freePages}) std::iota(all->begin(), all->end(), 0);
    if (!c.id) SAY("%zu seats and %zu positions a card\n", count, PAGE * freePages.size());
  }

  void leave(size_t i) {
    auto &[seat, t] = seated[i];
    freeSeats.push_back(seat), freePages.insert(freePages.end(), t.pages.begin(), t.pages.end());
    seated.erase(seated.begin() + i);
  }

  // The latest text makes room, and starts again when there is some. It keeps its tokens.
  void sendBack() {
    Text t = seated.back().second;
    leave(seated.size() - 1), t.pages.clear(), t.fed = 0;
    std::lock_guard lock(mutex);
    waiting.push_front(std::move(t));
  }

  bool admit() {
    std::lock_guard lock(mutex);
    if (waiting.empty() || freeSeats.empty()) return false;
    auto pagesFor = [&](const Text &t) { return (parts > 1 || t.prompt > SHORT ? t.most : t.tokens.size()) / PAGE + 1 - t.pages.size(); };  // Long texts get all their pages at once.
    if (seated.size() && freePages.size() < std::accumulate(seated.begin(), seated.end(), pagesFor(waiting[0]), [&](size_t sum, auto &x) { return sum + pagesFor(x.second); })) return false;
    seated.emplace_back(freeSeats.back(), std::move(waiting[0]));
    freeSeats.pop_back(), waiting.pop_front();
    return true;
  }

  // Each text gets a row. Prompts take those that are left, in turn.
  void fill() {
    tokens.clear(), positions.clear(), seatOf.clear(), stints.clear(), wishes.clear();
    for (size_t i = 0; i < seated.size() || (seatOf.size() < rows && admit()); i++) {
      const size_t count = std::min({seated[i].second.tokens.size() - seated[i].second.fed, rows - seatOf.size() - (seated.size() - i - 1), chunk});
      auto lacks = [&] { return ceilDiv(seated[i].second.fed + count, PAGE) - seated[i].second.pages.size(); };
      while (i < seated.size() && lacks() > freePages.size()) sendBack();
      if (i == seated.size()) break;
      auto &[seat, t] = seated[i];
      for (; lacks(); freePages.pop_back()) pages[seat * pagesASeat + t.pages.size()] = freePages.back(), t.pages.push_back(freePages.back());
      for (size_t first = t.fed; t.fed < first + count; t.fed++) {
        if (t.fed == first || t.fed % tile == 0) stints.push_back({seat, (int)seatOf.size(), 0, (int)t.fed});
        stints.back().count++, seatOf.push_back(seat), positions.push_back(t.fed), tokens.push_back(t.tokens[t.fed]);
      }
      if (t.fed == t.tokens.size()) wishes.push_back({t.seed, t.temperature, u32(seatOf.size() - 1), u32(t.fed - 1)});
    }
    used = seatOf.size(), picked.resize(wishes.size());
    tokens.resize(rows), positions.resize(rows), seatOf.resize(rows);
  }

  void send() {
    if (!part) fill();
    if (parts > 1) c.hostBarrier();
    Table &from = *tables[c.id - part];
    const size_t own = rows / parts, first = own * part;
    seats.tokens.assign(&from.tokens[first], &from.tokens[first] + own), seats.positions.assign(&from.positions[first], &from.positions[first] + own);
    ownWishes.clear(), ownPicks = from.picked.data();
    for (Wish w : from.wishes) {
      if (w.row < first) ownPicks++;
      else if ((w.row -= first) < own) ownWishes.push_back(w);
    }
    Seated &s = seats.now;
    s.count = from.stints.size(), s.rows = from.used, seats.wishCount = ownWishes.size();
    c.upload((Stint *)s.stints, from.stints), c.upload((u32 *)s.seats, from.seatOf), c.upload((u32 *)s.positions, from.positions);
    c.upload((u32 *)s.pages, from.pages), c.upload((Wish *)seats.wishes, ownWishes);
  }

  void collect() {
    spinUntil(c, [&] { return cudaStreamQuery(c.stream) != cudaErrorNotReady; });
    checkHealth(c, now());
    CUDA(cudaMemcpyAsync(ownPicks, seats.picked, 4 * ownWishes.size(), cudaMemcpyDeviceToHost, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
    written += ownWishes.size();
    if (parts > 1) c.hostBarrier();
    for (size_t i = seated.size(); i--;) {
      Text &t = seated[i].second;
      if (t.fed < t.tokens.size()) continue;
      t.tokens.push_back(picked.back()), picked.pop_back();
      if (t.tokens.size() == t.most || ends.count(t.tokens.back())) tell(t, "reply"), leave(i);
    }
  }
};

void writeReplies(Card &c, const Steps &all) {
  double start = now();
  if (!c.id) readRequests(c);
  const Steps steps = holdWeights(c, all);
  Table table(c);
  if (!c.id) SAY("up after %.1f s more\n", now() - start);
  start = now();
  for (c.batch = 0;; c.batch++) {
    static bool done, idle;
    c.hostBarrier();
    if (!c.id) done = closed && (!unfinished || !given("requests")), idle = !unfinished;
    if (!c.id && (done || (!idle && c.batch % 100 == 0))) SAY("step %d: %.1f s, %zu tokens, %zu texts left\n", c.batch, now() - start, +written, +unfinished);
    c.hostBarrier();
    if (done) break;
    if (idle) {
      usleep(10000), checkHealth(c, now());
      continue;
    }
    table.send();
    for (auto &[line, step] : steps) {
      currentLine = line, step();
      if (cudaError_t e = cudaGetLastError(); e != cudaErrorNotReady) CUDA(e);
    }
    currentLine = nullptr;
    table.collect();
  }
  for (auto &[seat, t] : table.seated) tell(t, "begun");
  for (; !c.id && waiting.size(); waiting.pop_front()) tell(waiting[0], "begun");
  CUDA(cudaDeviceSynchronize());
}

const bool known = runInstead = writeReplies;

}  // namespace
