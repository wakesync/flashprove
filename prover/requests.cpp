// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instructions layout, batch and receipts (spec/ENDS.md, section 2): the statement, the tree of requests and what each client gets.
#include "requests.h"

#include <fstream>
#include <numeric>
#include <sstream>
#include <utility>

#include "care.h"
#include "files.h"
#include "runtime.h"

namespace {

std::pair<i64, Request> parse(const std::string &line, i64 number) {
  const Json j = Json::parse(line);
  for (const Json &x : j) REQUIRE(&j[x.key] == &x);  // No name comes twice.
  const std::string seed = j["seed"].str();
  const i64 temperature = j["temperature"].num(-1);
  REQUIRE(seed.size() == 64 && seed.find_first_not_of("0123456789abcdefABCDEF") == seed.npos);
  REQUIRE(temperature >= 0 && temperature <= 320 && j["prompt"].size() && j["reply"].size());
  for (auto name : {"temperature", "extra", "shared", "number"}) REQUIRE(j[name].text.size() < 19);
  REQUIRE(!((j["extra"].num() | j["shared"].num()) >> 20));

  Request r{line.substr(0, line.rfind('}')), {}, (u32)temperature, (u32)j["prompt"].size(), {}, (u32)j["extra"].num(), (int)j["shared"].num()};
  for (int i = 0; i < 32; i++) ((u8 *)&r.seed)[i] = std::stoi(seed.substr(2 * i, 2), nullptr, 16);
  for (auto part : {"prompt", "reply"})
    for (const Json &x : j[part]) REQUIRE(x.text.size() < 19 && x.num() == (u32)x.num()), r.tokens.push_back(x.num());
  r.ended = std::ranges::count(j.has("stops") ? j["stops"].nums() : std::vector<i64>{2, 11, 200001, 200007, 200008}, r.tokens.back());
  if (!j.has("number")) r.line += ", \"number\": " + std::to_string(number);
  return {j["number"].num(number), r};
}

std::map<i64, Request> all, shares[MAX_CARDS];

// All cards' threads first ask at the same line, and share the parsing.
const Request *request(Card &c, i64 number) {
  if (thread_local int batch = -1; std::exchange(batch, c.batch) != c.batch) {
    std::istringstream file(*requestsOf(c));
    size_t count = 0;
    for (std::string line; getline(file, line); count++)
      if (int(count % c.cards) == c.id) shares[c.id].insert(parse(line, count));
    c.hostBarrier();
    if (c.id == 0) {
      all.clear();
      for (auto &share : shares) all.merge(share);
      if (!count || all.size() != count) fail("--requests names no requests, or one number twice");
    }
    c.hostBarrier();
  }
  return all.contains(number) ? &all.at(number) : nullptr;
}

// A request's bytes, or those of none.
Octets bytesOf(const Request *r) {
  auto counted = [](const Octets &words) { return octets(u32(words.size() / 4)) + words; };
  if (!r) return counted("") + counted("");
  const Octets tokens = octets(r->tokens[0], 4 * r->tokens.size());
  return counted(octets(r->seed) + octets(r->temperature) + tokens.substr(0, 4 * r->prompt)) + counted(tokens.substr(4 * r->prompt));
}

struct Leaves {
  std::vector<std::vector<Digest>> levels;

  explicit Leaves(size_t count) {
    for (levels.emplace_back(count); count > 1;) levels.emplace_back(count = (count + 1) / 2);
  }

  // All cards' threads share the leaves and the lower nodes. Returns the root.
  Octets build(Card &c, auto leaf) {
    auto nodes = [&](size_t l, size_t from, size_t to) {
      for (const auto &below = levels[l - 1]; from < to; from++)
        levels[l][from] = 2 * from + 1 < below.size() ? hashNode(below[2 * from], below[2 * from + 1]) : below[2 * from];
    };
    const size_t low = std::max<int>(levels.size() - 7, 0), tops = levels[low].size(), from = tops * c.id / c.cards, to = tops * (c.id + 1) / c.cards;
    for (size_t i = from << low; i < std::min(to << low, levels[0].size()); i++) levels[0][i] = leaf(i);
    for (size_t l = 1; l <= low; l++) nodes(l, from << (low - l), std::min(to << (low - l), levels[l].size()));
    c.hostBarrier();
    for (size_t l = low + 1; c.id == 0 && l < levels.size(); l++) nodes(l, 0, levels[l].size());
    c.hostBarrier();
    return octets(levels.back()[0]);
  }

  Octets path(size_t i) const {
    Octets siblings;
    for (const auto &level : levels) siblings += (i ^ 1) < level.size() ? octets(level[i ^ 1]) : "", i /= 2;
    return siblings;
  }
};

struct Seals : Leaves {
  std::vector<Octets> receipts, openings;  // without their paths

  explicit Seals(size_t count) : Leaves(count), receipts(count), openings(count) {}
};

// Of this batch.
thread_local Octets layout;
thread_local std::shared_ptr<Seals> seals;
std::shared_ptr<Seals> common;

}  // namespace

void forgetRequests(const Card &c) {
  seals = nullptr, Octets().swap(layout);
  if (!c.id) all.clear(), common = nullptr;
}

#ifdef CHAIN
i64 ownerOf(Card &c, i64 chunk) {
  return chunk / (c.config()["length"].num() / c.config()["positions"].num());
}

#endif
std::vector<Span> spansOf(Card &c, int card, i64 slot, int numbers, int rows) {
#ifdef LONG
  if (c.config()["spread"].flag()) {
    const Request *r = request(c, slot);
    if (!r || std::ssize(r->tokens) > c.cards * rows + 1) fail("a request is missing, or has no room: number %ld", slot);
    return std::vector<Span>(rows / 32, {r, -card * rows / 32});
  }
#endif
  std::vector<Span> spans;
#ifdef CHAIN
  if (const Json &config = c.config(); config.has("chunks")) {  // These rows are a piece of a part.
    const i64 chunk = config["positions"].num(), parts = config["length"].num() / chunk, row = slot * rows;
    const i64 number = config["chunks"][card * config["slots"].num() + row / chunk].num(), owner = ownerOf(c, number);
    const Request *r = request(c, owner);
    if (!r || std::ssize(r->tokens) > parts * chunk + 1) fail("a request is missing, or has no room: number %ld", owner);
    return std::vector<Span>(rows / 32, {r, -int((number % parts * chunk + row % chunk) / 32)});
  }
#endif
  for (int s = 0; s < numbers; s++) {
    const i64 number = (slot * c.cards + card) * numbers + s;
    const Request *r = request(c, number);
    if (!r && numbers == 1) fail("a request is missing from --requests: number %ld", number);
    const int first = s - (r ? r->shared : 0);
    if (r && (std::ssize(spans) > s || 32ll * first + std::ssize(r->tokens) > rows + 1)) fail("a request has no room: number %ld", number);
    if (r && (first < (s ? spans.back().first : 0) || 32ull * r->shared >= r->prompt)) fail("a request shares too much: number %ld", number);
    if (std::ssize(spans) == s) spans.resize(first + (r ? ceilDiv(r->tokens.size() + r->extra, 32) : 1), {r, first});
  }
  spans.resize(rows / 32, Span(spans.back()));
  return spans;
}

INSTRUCTION(layout) {
  const i64 spans = j["spans"].num(), n = c.buffer(j["out"]).n;
  REQUIRE(spans > 0 && n % spans == 0);
  std::vector<u32 *> outs;
  for (auto key : {"out", "depth", "parent", "last"})
    if (j.has(key)) outs.push_back(c.at<u32>(j[key]));
  return [=, &c] {
    std::vector<u32> sent, lists[4];
    auto &[firsts, depths, parents, lasts] = lists;
    for (int card = 0; card < c.cards; card++)
      for (i64 slot = 0; slot < n / spans; slot++) {
        const size_t start = sent.size();
        std::vector<u32> path;
        for (const auto &[r, first] : spansOf(c, card, slot, spans, 32 * spans)) {
          const u32 s = sent.size() - start, own = first + (r ? r->shared : 0), depth = s - first;
          for (; path.size() > depth; path.pop_back()) lasts[start + path.back()] = s - 1;
          firsts.push_back(own), depths.push_back(depth), parents.push_back(depth ? path.back() : s), lasts.push_back(spans - 1);
          path.push_back(s), sent.push_back(own + (own == s ? depth << 16 : 0));
        }
      }
    if (outs.size() == 1 && sent != firsts) fail("this program's requests share no spans");
    for (size_t i = 0; i < outs.size(); i++) c.upload(outs[i], {&lists[i][c.id * n], &lists[i][c.id * n] + n});
    layout = octets(sent[0], 4 * sent.size());
  };
}

INSTRUCTION(batch) {
  const u32 count = j["count"].num(), each = sizeof(Fe);
  auto masksIn = [&](const char *role) {
    return [=, &c, in = j.has(role) ? c.at<Fe>(j[role]) : nullptr] {
      return in ? octets(*c.fetch(in, count * each, false), count * each) : Octets(count * each, 0);
    };
  };
  return [=, &c, &j, clients = masksIn("masks"), bits = masksIn("verdicts"), guarded = j.has("verdicts"), stacks = Octets(), index = Octets()]() mutable {
    const Octets masks = clients(), verdictMasks = bits(), zeros(sizeof(Digest), 0);
    const Secrets salts = c.secrets("proof", j["salt"].num());
    if (request(c, 0); c.id == 0) common = std::make_shared<Seals>(count);
    c.hostBarrier();
    const Octets root = (seals = common)->build(c, [&](u32 i) {
      const Blake blocks[3] = {salts.block(3 * i), salts.block(3 * i + 1), salts.block(3 * i + 2)};
      drawnOnHost(c, blocks, sizeof blocks, salts.label, 3 * i);
      const Octets own = octets(blocks[0], 40) + masks.substr(each * i, each), reply = octets(blocks[1], 40) + Octets(20, 0);
      const Octets more = octets(blocks[2]), read = more.substr(32) + verdictMasks.substr(each * i, each);
      const Octets text = tagged(own + tagged(reply, TAG_REPLY) + bytesOf(request(c, i)), TAG_REQUEST);
      const Octets name = tagged(more.substr(0, 32) + zeros, TAG_NAME), verdict = guarded ? tagged(read, TAG_VERDICT) : zeros;
      seals->receipts[i] = octets(u8(0)) + octets(i) + name + verdict + own + reply;
      seals->openings[i] = octets(i) + text + name + read;
      return digestOf(text + name + verdict, TAG_SLOT);
    });

    if (stacks.empty())
      for (const Json &stack : j["stacks"]) (stack.text == "index" ? index : stacks) += statementOf(c, stack.str());
    stacks.resize(std::max<size_t>(stacks.size(), 192));
    const Octets start = root + zeros;
    c.write(start.data(), start.size());
    c.transcript.chain("batch", program.plan + index + layout + stacks.substr(0, 96) + program.optionBytes() + start + stacks.substr(96));

    if (c.id == 0 && !c.path("layout").empty()) REQUIRE(std::ofstream(anew(c.path("layout"))) << layout << std::flush);
    followProof(c);
    if (c.id || !guarded || c.path("openings").empty()) return;
    c.help([own = seals, path = c.path("openings")] {
      std::ofstream file(anew(path));
      for (size_t i = 0; i < own->openings.size(); i++) file << "{\"number\": " << i << ", \"opening\": \"" << hex(own->openings[i] + own->path(i)) << "\"}\n";
      REQUIRE(file << std::flush);
    });
  };
}

INSTRUCTION(receipts) {
  return [&c, in = c.at<Fe>(j["in"]), first = j["first"].num(), count = j["count"].num()] {
    const Fe *score = (const Fe *)c.fetch(in, 3 * count * sizeof(Fe), false);
    if (c.id || c.path("receipts").empty()) return;
    std::ofstream file(first ? Held(mine(c.path("receipts")), -1) : anew(c.path("receipts")), first ? std::ios::app : std::ios::trunc);
    for (i64 i = first; i < first + count; i++, score += 3)
      if (const Request *r = request(c, i))
        file << r->line << ", \"score\": [" << score[0].lo << ", " << score[1].lo << ", " << score[2].lo << "], \"receipt\": \""
             << hex(seals->receipts.at(i) + seals->path(i)) << "\"}\n";
    REQUIRE(file << std::flush);
  };
}
