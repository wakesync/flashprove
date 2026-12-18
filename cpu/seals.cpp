// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Layout, batch and receipts: ENDS.md, sections 1 and 2.
#include <fstream>
#include <numeric>
#include <sstream>

#include "machine.h"

static string counted(const string& words) { return little(4, words.size() / 4) + words; }

static string request_bytes(const Json& request) {
  const string& digits = request["seed"].text;
  if (digits.size() != 64 || digits.find_first_not_of("0123456789abcdefABCDEF") + 1) fail("a seed has 64 hex digits");
  string prompt, reply;
  for (int i = 0; i < 64; i += 2) prompt += stoi(digits.substr(i, 2), nullptr, 16);
  prompt += little(4, request.num("temperature"));
  for (i64 token : request.nums("prompt")) prompt += little(4, token);
  for (i64 token : request.nums("reply")) reply += little(4, token);
  return counted(prompt) + counted(reply);
}

// The lines by number. Each has its number, and lacks its closing brace.
static std::map<i64, string> request_lines() {
  std::map<i64, string> lines;
  std::istringstream file(options.count("--requests") ? read_file(options["--requests"]) : "");
  for (string line; getline(file, line);) {
    const char* p = line.c_str();
    Json request = Json::parse(p);
    i64 i = request.num("number", lines.size());
    line = line.substr(0, line.rfind('}')) + (request.find("number") ? "" : ", \"number\": " + std::to_string(i));
    if (i < 0 || !lines.emplace(i, line).second) fail("a request's number is under 0, or comes twice");
  }
  return lines;
}

static Json parsed(string line) {
  const char* p = (line += '}').c_str();
  return Json::parse(p);
}

static string layout;
static vector<string> receipts;

INSTRUCTION(layout) {
  Buffer& out = buffer(op["out"]);
  out.expect("list");
  i64 spans = op.num("spans"), n = out.n, copies = out.copies();
  vector<u32> all(copies * n), depth(all), parent(all), last(all), sent(all);
  for (i64 j = 0; j < all.size(); j++) all[j] = j % spans;
  for (auto& [i, line] : request_lines()) {
    if (i >= all.size()) break;
    i64 s = i % spans, slot = i / spans, length = parsed(line).nums("prompt").size() + parsed(line).nums("reply").size();
    i64 j = slot % copies * n + slot / copies * spans + s;
    const u64 extra = parsed(line).num("extra", 0), shared = parsed(line).num("shared", 0);
    if (extra > 32 * spans || shared > s || 32 * shared >= length) fail("request " + to_string(i) + " has no room");
    length += extra, depth[j] = shared;
    std::fill_n(&all[j], std::min((length + 31) / 32 - depth[j], spans - s), s);
  }
  for (i64 j = 0; j < all.size(); j++) {
    i64 s = j % spans, start = j - s;
    sent[j] = all[j] + (depth[j] << 16), parent[j] = last[j] = s;
    if (all[j] != s) depth[j] = depth[j - 1] + 1;
    for (i64 k = start; k < j; k++)
      if (last[k] == s - 1 && depth[k] < depth[j]) last[k] = s, parent[j] = k - start;
  }
  for (auto& [key, list] : std::map<const char*, vector<u32>>{{"out", all}, {"depth", depth}, {"parent", parent}, {"last", last}})
    for (int card = 0; card < copies && op.find(key); card++) std::copy_n(&list[card * n], n, buffer(op[key]).on<u32>(card));
  layout = bytes_of(sent.data(), sent.size());
}

string plan() { return header.find("plan") ? header["plan"].text : hex(H(read_file(options["program"]), WHOLE_FILE)); }

INSTRUCTION(batch) {
  const i64 count = op.num("count");
  auto lines = request_lines();
  auto mask = [&](const char* key, i64 i) { return op.find(key) ? bytes_of(View(op[key]).shared(count) + i, 1) : string(16, 0); };
  auto secrets = [&](i64 i, int block) { return secret_block(secret_keys["proof"], op.num("salt"), 0, 3 * i + block); };
  vector<string> leaves, openings;
  for (i64 i = 0; i < count; i++) {
    const string own = secrets(i, 0).substr(0, 40) + mask("masks", i), reply = secrets(i, 1).substr(0, 40) + string(20, 0);
    const string read = secrets(i, 2).substr(32) + mask("verdicts", i);
    const string request = H(own + H(reply, REPLY) + (lines.count(i) ? request_bytes(parsed(lines[i])) : string(8, 0)), REQUEST);
    const string name = H(secrets(i, 2).substr(0, 32) + string(32, 0), NAME), verdict = op.find("verdicts") ? H(read, VERDICT) : string(32, 0);
    leaves.push_back(H(request + name + verdict, SLOT));
    receipts.push_back(little(1, 0) + little(4, i) + name + verdict + own + reply);
    openings.push_back(little(4, i) + request + name + read);
  }
  const Levels levels = levels_over(leaves);
  std::ofstream file(anew(op.find("verdicts") ? options["--openings"] : ""));
  for (i64 i = 0; i < count; i++) {
    for (auto [level, j] : siblings({i}, count)) receipts[i] += levels[level][j], openings[i] += levels[level][j];
    file << "{\"number\": " << i << ", \"opening\": \"" << hex(openings[i]) << "\"}" << std::endl;
  }

  if (options.count("--layout")) write_file(options["--layout"], layout);
  string stacks, index;
  for (auto& stack : op["stacks"]) (stack.text == "index" ? index : stacks) += statement_of(stack.text);
  stacks.resize(std::max<size_t>(stacks.size(), 192));
  transcript.proof += levels.back()[0] + string(32, 0);
  transcript.chain("batch", plan() + index + layout + stacks.substr(0, 96) + transcript.proof + stacks.substr(96));
}

INSTRUCTION(receipts) {
  static std::ofstream file(anew(options["--receipts"]));
  const i64 first = op.num("first"), count = op.num("count");
  for (auto& [i, line] : request_lines()) {
    if (i < first || i >= first + count) continue;
    const F* score = View(op["in"]).shared(3 * count) + 3 * (i - first);
    file << line << ", \"score\": [" << u64(score[0].v) << ", " << u64(score[1].v) << ", " << u64(score[2].v) << "], \"receipt\": \""
         << hex(receipts.at(i)) << "\"}" << std::endl;
  }
}
