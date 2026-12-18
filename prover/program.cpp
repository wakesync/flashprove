// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Reads a program (spec/MACHINE.md, section 2) and gives each buffer its place in memory.
#include <cmath>
#ifdef CHAIN
#include <deque>
#endif
#include <filesystem>
#include <fstream>
#include <iomanip>
#include <mutex>
#include <list>
#include <random>
#include <ranges>
#include <set>
#include <span>
#include <sstream>
#include <utility>

#include "care.h"
#include "files.h"
#include "runtime.h"
#ifdef CHAIN
#include "chain/units.h"
#endif

static bool contains(const auto &all, const auto &x) { return std::find(std::begin(all), std::end(all), x) != std::end(all); }

static Block declare(const Json &j) {
  static const std::string_view kinds[] = {"field", "int", "planes", "list", "bits", "ext", "g127", "raw", "tree", "matrix"};
  REQUIRE(contains(kinds, j["kind"].text));
  Block b{};
  b.kind = Buffer::Kind(std::ranges::find(kinds, j["kind"].text) - kinds);
  b.name = j["name"].str(), b.n = j["n"].num(), b.whole = j["whole"].num(b.n), b.each = j["each"].flag();
  b.bf16.is = j.has("bf16");
  REQUIRE(!b.bf16 || (j["bf16"].nums() == std::vector<i64>{Bf16::POWER} && j["digits"].num() == Bf16::DIGITS));
  b.digits = b.kind == Buffer::Int && !b.bf16 ? j["digits"].num(1) : b.kind == Buffer::Ext ? 2 : 1;
  b.bytes = b.kind < Buffer::Tree ? b.n * b.digits * b.entryBytes() : 0;
#ifdef CHAIN
  if (j.has("units")) b.unit = j["units"][0].num(), b.unitKey = j["units"][1].str(), b.numbers.resize(5);
  for (size_t i = 2; i < j["units"].size(); i++) b.numbers.at(i) = j["units"][i].num();
#endif
  return b;
}

// The keys under which an instruction names what it writes.
static std::vector<std::string_view> outputs(const Json &j) {
  std::string_view op = j["op"].text;
  if (op == "commit" || op == "given") return {"tree", "z", "answers"};
  if (op == "handover") return {"cells"};
  if (op == "divide") return {"out", "rest"};
  if (op == "evaluate") return {"answers"};
  if (op == "open") return {"pos", "out"};
  if (op == "sumcheck" || op == "lanes") return {"r", "coef", "maskw", "out", "phi", "told"};
  if (op == "digitfold") return {"out", "sums"};
  if (op == "early") return {"out", "rest"};
  if (op == "gram") return {"L", "z"};
  if (op == "sums") return {"out", "G", "held"};
  if (op == "bitcommit") return {"tree"};
#ifdef CHAIN
  if (op == "gather") return {"out", "sums"};
  if (op == "foldcommit") return {"tree"};
  if (op == "foldopen" || op == "foldweigh") return {"phi"};
#endif
  if (op == "bitproduct") return {"L", "out"};
  if (op == "bitend") return {"maskw", "weights", "phi"};
  if (op == "bitfold" || op == "bitopen") return {"maskw", "out", "weights", "phi", "total"};
  if (op != "call") return {"out", "constant"};
  std::vector<std::string_view> roles;
  for (const Json &role : j["writes"]) roles.push_back(role.text);
  return roles;
}

void forBuffers(const Json &line, const std::function<void(const Json &, Block *, bool)> &visit) {
  static const std::string_view others[] = {"op", "who", "tag", "name", "keep", "group", "key", "args", "writes", "data", "cols", "regions",
                                            given("check") ? "" : "phi"};
  auto walk = [&, outputs = outputs(line)](auto &walk, const Json &j, bool written) -> void {
    for (const Json &item : j)
      if (&j != &line || !contains(others, item.key)) walk(walk, item, item.key != "arrays" && ((written && item.key != "l") || contains(outputs, item.key)));
    auto named = j.type == Json::String ? program.names.find(j.text) : program.names.end();
    if (named != program.names.end()) visit(j, named->second, written);
  };
  walk(walk, line, false);
}

static void findBuffers(Line &line) {
  forBuffers(line.json, [&](const Json &, Block *b, bool written) {
    if (!contains(line.uses, b)) line.uses.push_back(b);
    if (written && !contains(line.writes, b)) line.writes.push_back(b), b->writers += line.op != "call await";
  });
}

static std::string readFile(const std::string &path) { return File(path).all(); }

static bool within(const Json &j, i64 least, i64 most) { return j.num() >= least && j.num() <= most; }

// The provider's numbers on padding must fit before anything is computed from them.
static void checkPadding(const Json &config) {
  for (const Json &p : config["padding"]) {
    const Json &own = p["own"], &room = p["room"];
    REQUIRE(own.size() == 2 && room.size() == 2 && within(room[0], 1, 1l << 31) && within(room[1], 1, 1l << 31) && within(own[0], 0, room[0].num()));
    REQUIRE(within(own[1], 0, room[1].num()) && within(p["at"], 0, 1l << 50) && within(p["gap"], 0, 1l << 31));
    for (const Json &b : p["blocks"]) REQUIRE(b.num() == -1 || (within(own[1], 1, 4 << 20) && within(b, 0, (1l << 50) / (own[0].num() + 1) / (own[1].num() + p["gap"].num()))));
  }
  for (const Json &x : config["alike"]) REQUIRE(within(x["row"], 1, 1l << 31) && within(x["live"], 0, x["row"].num()));
  for (const Json &x : config["stacks"]) REQUIRE(x.size() == 2 && within(x[0], 0, 1 << 20) && within(x[1], 1, 1 << 20));
}

// Adds to a line, a call's args or a config what only the provider knows. Its keys come first, and so prevail.
static void complete(const Json &j) {
  if (!j.has("private")) return;
  static const Json &all = *new Json(Json::parse(*new std::string(readFile(options["weights"] + "/private.json"))));
  REQUIRE(all.has(j["private"].text));
  auto &items = const_cast<Json &>(j).items;
  std::ranges::copy(all[j["private"].text], std::inserter(items, items.begin()));
  REQUIRE(!j.has("used") || within(j["used"], 0, j["lines"].num(1 << 24)));
}

// What the lines of another track use stays where it is until their join.
static void holdAside(int start, int join) {
  std::map<Block *, bool> written;
  std::map<Block *, std::set<std::string_view>> writers;  // "" stands for readers
  bool late = false;
  int i = start + 1;
  for (; program.lines.at(i).op != "aside"; i++) {
    Line &line = program.lines[i];
    line.aside = &program.lines[start];
    for (Block *b : line.uses) written[b] |= contains(line.writes, b), writers[b].insert(contains(line.writes, b) ? line.op.c_str() : "");
    late |= line.json.has("prime") && line.op != "call fetch";
    if (line.op == "prime") fail("line %d draws a prime aside", line.number);
  }
  for (; i < join; i++) {
    const Line &line = program.lines[i];
    if (line.aside && trackOf(line.aside->json) == trackOf(program.lines[start].json)) continue;
    if (late && line.op == "prime") fail("line %d draws a prime before the join of late lines", line.number);
    const bool apart = line.op == "gram" || line.op == "raise" || line.op == "bitsum";  // The first two write their own parts, and bitsums add at once.
    for (Block *b : line.uses)
      if (written.count(b) && !(apart && writers[b] == std::set<std::string_view>{line.op} && contains(line.writes, b)) && (written[b] || contains(line.writes, b)))
        fail("line %d uses %s before its join", line.number, b->name.c_str());
  }
  written[&program.lines[start].scratch] = true;
  for (Block *b : written | std::views::keys) b->first = std::min(b->first, start), b->last = std::max(b->last, join), b->still.emplace(start, join);
}

// Grams or raises that follow one another on a buffer may run at once, so their parts are apart.
static void checkShared() {
  std::map<std::pair<const Block *, int>, std::map<i64, i64>> parts;  // on a card: from, to
  for (const Line &line : program.lines) {
    const Json &j = line.json;
    const bool shares = line.op == "gram" || line.op == "raise";
    std::erase_if(parts, [&](const auto &x) { return contains(line.uses, x.first.first) && !(shares && contains(line.writes, x.first.first)); });
    auto take = [&](const Json &spot, i64 n) {
      for (int card = 0; card < program.cards; card++) {
        auto &taken = parts[{program.names.at(spot["b"].text), card}];
        const i64 from = spot["o"].num() + spot["c"].num() * card;
        if (auto next = taken.lower_bound(from + n); next != taken.begin() && std::prev(next)->second > from) fail("line %d writes another's part", line.number);
        if (n) taken[from] = from + n;
      }
    };
    const i64 chunks = j["J1"].num() * j["J2"].num(), R = j["R"].num();
    if (line.op == "raise") take(j["out"], 192 * j["chunks"].num());
    if (line.op != "gram") continue;
    if (j.has("psi")) take(j["L"], j["period"].num() ? chunks * 160 * roundUp(R, 16) : chunks * R * 128);
    for (const Json &claim : j["claims"]) take(claim["z"], chunks * R);
  }
}

// Late lines name the newest prime.
static void checkLate() {
  if (!contains(program.lines | std::views::transform(&Line::op), "prime")) return;
  for (std::string_view prime; const Line &line : program.lines) {
    if (line.json.has("prime") && line.json["prime"].text != prime) fail("line %d names an older prime", line.number);
    if (line.op == "prime") prime = line.json["out"].text;
  }
}

static bool waitsForRoom(const Line &line) { return line.op == "call fetch" && line.json["bufs"].has("prime"); }

// The first tick is too short for the uploads that wait in it, and has room for them.
static void fetchAtOnce(std::vector<Line> &lines) {
  const auto awaited = std::ranges::find(lines, "call await", &Line::op), sums = std::ranges::find(lines, "sums", &Line::op),
             end = std::ranges::find(sums, lines.end(), "lanes", &Line::op);
  auto to = sums;
  while (to > awaited && to[-1].op != "call fetch") to--;
  for (Line &line : std::span(to, std::stable_partition(to, end, waitsForRoom))) line.uses = line.writes;
}

#ifdef CHAIN
static void takeRests(std::vector<Line> &lines);

#endif
void Program::findUses() {
  std::map<Block *, int> fetched;
  for (Line &line : lines) {
    complete(line.json), complete(line.json["args"]);
#ifdef CHAIN
    if (line.op != "rest") findBuffers(line);
#else
    findBuffers(line);
#endif
  }
  fetchAtOnce(lines);
#ifdef LONG
  if (given("under")) setPassesAside(lines, options["under"]);
  if (given("ahead")) setOpeningAside(lines);
#endif
#ifdef CHAIN
  takeRests(lines);  // last, since rests name lines by their places
#endif
  for (int index = 0; Line &line : lines) {
    line.scratch.first = line.scratch.last = index;
    line.scratch.name = "(scratch)";
    for (Block *b : line.uses) {
      b->first = b->first < 0 ? index : b->first, b->last = index, b->lastUse = &line;
      if (line.op == "call fetch" || line.op.ends_with("park")) fetched[b] = index;
      if (line.op == "call await") b->still.emplace(fetched[b], index);
    }
    static const std::string_view needDigits[] = {"values", "subsets", "bitsum", "gram", "ring"};
    for (Block *b : line.uses) REQUIRE(!b->bf16 || !contains(needDigits, line.op));
    index++;
  }
  Block *leaving = nullptr;  // A tree has left the card when the next one goes.
  for (Line &line : lines)
    if (Block *left = line.json["away"].flag() ? std::exchange(leaving, names.at(line.json["tree"].text)) : nullptr) left->last = line.scratch.first;
  for (Block *b : fetched | std::views::keys)  // An upload that nothing awaits may land at any time.
    if (b->lastUse->op == "call fetch") b->first = 0, b->last = lines.size() - 1, b->still.emplace(0, b->last);
  checkShared();
  int joins[TRACKS] = {};
  for (int index = lines.size(); index--;) {
    if (lines[index].op != "aside" && lines[index].op != "join") continue;
    const int track = trackOf(lines[index].json);
    if (lines[index].op == "join") joins[track] = index;
    if (lines[index].op == "aside" && track) REQUIRE(joins[track]), holdAside(index, joins[track]);
  }
}

// A lazy form takes no memory, except for a pair's room (forms.h). Its line doesn't run, but goes into each view of it, under the key "form".
// So does what a call says of a coded output.
static void inlineForms(std::vector<Line> &lines) {
  std::map<std::string_view, Json> forms;
  std::function<void(Json &)> visit = [&](Json &j) {
    for (Json &item : j.items) visit(item);
    if (j["slopes"].flag())
      for (const Json &view : j["in"]) {
        program.names.at(view["b"].text)->sloped = true;
        if (Block *codes = view["form"].has("codes") ? program.names.at(view["form"]["codes"].text) : nullptr; codes && !std::exchange(codes->sloped, true))
          codes->bytes += roundUp(codes->n / 10, 1 << 22), codes->room = true;
      }
    if (auto form = forms.find(j["b"].text); form != forms.end()) j.items.push_back(form->second);
  };
  auto lazy = [](const Line &line) { return line.op == "values" && line.json["lazy"].flag(); };
  for (Line &line : lines) {
    if (line.op == "sum" || line.op == "sumcheck") visit(line.json);
    if (given("replay") && !given("live")) std::erase_if(line.json.items, [](const Json &item) { return item.key == "coded"; });
    for (const Json &coded : line.json["coded"]) {
      std::string_view name = line.json["bufs"][coded.key].text;
      (forms[name] = coded).key = "form";
      std::erase_if(const_cast<Json &>(line.json["bufs"]).items, [&](const Json &item) { return item.key == coded.key; });
      program.names.at(name)->bytes = 0;
    }
    if (!lazy(line)) continue;
    std::string_view name = line.json["out"]["b"].text;
    (forms[name] = line.json).key = "form";
    std::erase_if(forms[name].items, [](const Json &item) { return item.key == "out"; });
    Block &b = *program.names.at(name);
    const bool isByte = line.json["c0"].text == "0" && !line.json["on"].num() && !std::ranges::count(line.json["coefs"].items, "256", &Json::text);
    b.bytes = isByte ? roundUp(b.n / 10, 1 << 22) : 0, b.room = true;
  }
  auto allCoded = [](const Json &j) { return j.has("coded") && j["coded"].size() == j["writes"].size(); };
  std::erase_if(lines, [&](const Line &line) { return lazy(line) || allCoded(line.json); });
  for (const Line &line : lines)
    forBuffers(line.json, [&](const Json &, Block *b, bool written) {
      if (forms.count(b->name) && (written || (line.op != "sum" && line.op != "sumcheck")))
        fail("line %d names %s, which only sum and sumcheck may read", line.number, b->name.c_str());
    });
}

static void addBuffer(const Json &j) {
  Block &b = program.buffers.emplace_back(declare(j));
  b.offset = program.buffers.size() << 37;  // for the sizing pass
  if (!program.names.emplace(b.name, &b).second) fail("%s is declared twice", b.name.c_str());
}

// A sum that adds to every entry of a buffer that has just been cleared may set them instead.
void Program::dropZeros() {
  for (size_t i = 0; i < lines.size(); i++) {
    if (lines[i].op != "zero") continue;
    const std::string_view name = lines[i].json["out"].text;
    const std::string quoted = '"' + std::string(name) + '"';
    size_t next = i + 1;
    while (next < std::min(i + 8, lines.size()) && lines[next].json.text.find(quoted) == std::string::npos && !lines[next].json.has("track")) next++;
    if (next == lines.size() || lines[next].op != "sum") continue;
    Json &sum = lines[next].json;
    if (contains(sum["dims"].nums(), 0) || sum["late"].flag() != lines[i].json["late"].flag()) continue;
    const Json &out = sum["out"];
    std::map<i64, i64> sizes;
    for (size_t d = 0; d < out["s"].size(); d++)
      if (sum["dims"][d].num() > 1 && out["s"][d].num()) sizes[out["s"][d].num()] = sum["dims"][d].num();
    i64 covered = 1;
    for (auto [stride, n] : sizes) covered *= stride == covered ? n : 0;
#ifdef CHAIN
    if (out["b"].text != name || out.size() != 2 || covered != names.at(name)->n || names.at(name)->units || sum["in"].text.find(quoted) != std::string::npos) continue;
#else
    if (out["b"].text != name || out.size() != 2 || covered != names.at(name)->n || sum["in"].text.find(quoted) != std::string::npos) continue;
#endif
    std::erase_if(sum.items, [](const Json &x) { return x.key == "add"; });
    lines[i].op.clear();
  }
  std::erase_if(lines, [](const Line &line) { return line.op.empty(); });
}

static bool names(const Json &j, std::string_view buffer) {
  return j.text == buffer || std::ranges::any_of(j, [&](const Json &item) { return item.key != "tag" && names(item, buffer); });
}

// Folds of one table, with only sums between them, wait for the last, and so do the sums that use them.
static void joinLaneFolds(std::vector<Line> &lines) {
  for (size_t first = 0; first < lines.size() && !given("trace"); first++) {
    if (lines[first].op != "lanefolds") continue;
    size_t last = first;
    auto alike = [&](const Json &j) {
      return std::ranges::all_of(std::array{"J1", "A", "J2", "R", "slots", "width"},
                                 [&](auto key) { return j[key].num() == lines[first].json[key].num(); });
    };
    for (size_t i = first + 1; i < lines.size() && (lines[i].op == "sum" || lines[i].op == "lanefolds"); i++) {
      const Json &j = lines[i].json;
      if (lines[i].op == "sum") continue;
      if (j["planes"].size() != 1 || j["planes"]["b"].text != lines[first].json["planes"]["b"].text || !alike(j)) break;
      last = i;
    }
    std::vector<Line> early, late;
    Json folds{Json::Array, "before"};
    bool clash = false;
    auto meets = [](const Json &a, const Json &b) { return names(a, b["out"]["b"].text) || names(b, a["out"]["b"].text); };
    for (size_t i = first; i <= last; i++) {
      const Json &j = lines[i].json;
      const bool waits = std::ranges::any_of(folds, [&](auto &x) { return meets(j, x); }) ||
                         std::ranges::any_of(late, [&](auto &x) { return meets(j, x.json); });
      if (lines[i].op == "sum") (waits ? late : early).push_back(lines[i]);
      else clash |= waits, folds.items.push_back(j);
    }
    if (!clash && last > first) {
      folds.items.pop_back(), early.push_back(lines[last]), early.back().json.items.push_back(folds);
      std::ranges::move(late, std::back_inserter(early));
      lines.erase(lines.begin() + first, lines.begin() + last + 1), lines.insert(lines.begin() + first, early.begin(), early.end());
      last = first + early.size() - 1;
    }
    first = last;
  }
}

#ifdef CHAIN
// The planner's rests (spec/MACHINE.md): each step belongs to the line after it, and the lines themselves go.
static void takeRests(std::vector<Line> &lines) {
  std::map<std::string_view, Stay *> open, last;
  std::vector<Line> kept;
  kept.reserve(lines.size());
  for (Line &line : lines) {
    if (line.op != "rest") {
      kept.push_back(std::move(line));
      continue;
    }
    const std::string_view name = line.json["buffer"].text, step = line.json["step"].text;
    const int at = kept.size();
    if (step == "send" || (step == "free" && !open.count(name))) {
      Stay &stay = program.stays.emplace_back();
      stay.buffer = program.names.at(name), stay.copy = step == "send" ? &stay : last.at(name)->copy, stay.sent = stay.freed = at, open[name] = &stay;
      if (step == "send") continue;
    }
    Stay &stay = *open.at(name);
    (step == "free" ? stay.freed : step == "call" ? stay.called : stay.back) = at;
    if (step == "back") last[name] = &stay, open.erase(name);
  }
  REQUIRE(open.empty());
  lines = std::move(kept);
}

#endif
void Program::read(const std::string &path) {
  text = readFile(path);
#ifdef LONG
  if (std::filesystem::exists(path + ".own")) {  // spec/MACHINE.md, section 8
    const std::string digest = hex(tagged(text, TAG_FILE));
    text = readFile(path + ".own");
    if (text.substr(0, text.find('\n')).find("\"plan\":\"" + digest) == text.npos) fail("%s.own is another program's", path.c_str());
  }
#endif

  int number = 0;
  for (size_t start = 0, end; start < text.size(); start = end + 1) {
    end = std::min(text.find('\n', start), text.size());
    Json j = Json::parse({&text[start], end - start});
    if (++number == 1) {
      header = std::move(j);
      if (header.has("tape") && options.erase("check")) options["thin-check"] = "1";
    } else if (j["op"].text == "buf") {
      addBuffer(j);
    } else {
      if (j["stack"].text.find("..") + 1 || j["args"]["file"].text.find("..") + 1) fail("a name in the program leaves its folder");
      if (j["op"].text == "handover") std::erase_if(j.items, [](const Json &x) { return x.key == "outs" || x.key == "x"; });
      if (j["op"].text == "bitweigh") continue;  // bitend has set these weights
      const bool proves = j["who"].text.starts_with('p'), verifies = given("check") && j["who"].text.ends_with('v');
      if (proves) {
        std::string op = j["op"].text == "call" ? "call " + j["name"].str() : j["op"].str();
        std::ranges::replace(op, '.', '_');
        const bool twice = verifies && op == "open";  // --check reads the columns back
        if (twice) lines.emplace_back(Json(), number, "mark");
        lines.emplace_back(j, number, op);
        if (!twice) continue;
        lines.emplace_back(Json(), number, "rewind");
        std::erase_if(j.items, [](const Json &x) { return x.key == "tree" || x.key == "tail" || x.key == "parts"; });
        std::ranges::find(j.items, "cols", &Json::key)->key = "out";
        lines.emplace_back(std::move(j), number, "reopen");
        continue;
      }
      if (verifies && j["op"].text != "reveal") lines.emplace_back(j, number, j["op"].str());
    }
  }
  config = &header["config"];
  for (const Json &padded : (*config)["padding"])
    if (padded["file"].text.find("..") + 1) fail("a name in the program leaves its folder");
  complete(*config), checkPadding(*config);
  auto vacant = [&](const Json &x) { return x.has("tenant") && std::ranges::count((*config)["vacant"], x["tenant"].text, &Json::text); };  // spec/MIXED.md, section 2
  std::erase_if(lines, [&](const Line &line) { return vacant(line.json); });
  for (Line &line : lines) {
    std::erase_if(line.json.items, [](const Json &x) { return x.key == "houses"; });
    for (Json &x : line.json.items)
      if (x.key == "tables") std::erase_if(x.items, vacant);
  }
  cards = header["cards"].num();
#ifdef CHAIN
  REQUIRE(!config->has("chunks") || !(*config)["layout"].flag());
  findUnits();
  findLeaves();
#endif
  plan = header.has("plan") ? header["plan"].str() : hex(tagged(text, TAG_FILE));
  REQUIRE(header["format"].num() == 4 &&
          cards >= 1 && cards <= MAX_CARDS);
  checkLate(), dropZeros();
  inlineForms(lines), dropZeros();
  joinLaneFolds(lines);
#ifdef LONG
  usePacked();
#else
  if (given("packed")) usePacked();
#endif
  findUses(), keepSecrets();
#ifdef LONG
  findAwaits();
#endif

  std::map<std::pair<int, std::string_view>, Block *> constants;
  for (Line &line : lines) {
    if (line.op != "const" || line.writes.at(0)->writers > 1) continue;
    Block *b = line.writes[0];
    b->fixed = constants.try_emplace({b->kind, line.json["data"].text}, b).first->second;
    b->first = b->fixed == b ? 0 : -1, b->last = lines.size();
  }
  std::map<std::pair<std::string, bool>, Block *> files;
  for (Line &line : lines) {
    if (line.op != "call fetch" || !(given("resident") || line.json["args"]["stay"].flag()) || line.writes[0]->writers > 1) continue;
    Block *b = line.writes[0];
    b->fixed = files.try_emplace({std::filesystem::weakly_canonical(options["weights"] + "/" + line.json["args"]["file"].str()), b->each}, b).first->second;
    b->first = b->fixed == b ? 0 : -1, b->last = lines.size(), b->upload = Block::Once;
  }
}

size_t Program::proofBound() const {
  size_t bytes = 32 << 20;
  for (const Line &line : lines) {
    const Json &j = line.json;
    if (line.op == "send") bytes += j["n"].num() * 16 * (names.at(j["in"]["b"].text)->each ? cards : 1);
    if (line.op == "open") bytes += (j["t"].num() + 2) * (j["rows"].num() * cards * 16 + ceilLog2(2 * j["n"].num()) * 32);
    if (line.op == "bitopen") bytes += (j["t"].num() + 2) * 1536;
#ifdef CHAIN
    if (line.op == "foldcommit") bytes += 144;
    if (line.op == "foldopen") bytes += j["trees"].items.size() * j["t"].num() * 1152;
#endif
    for (i64 fill : j["fills"].nums()) bytes += 16 * fill;
    if (line.op == "turns") bytes += j["n"].num() * (16 * j["fill"].num() + 8);
    bytes += line.op == "sumcheck" || line.op.ends_with("lanes") || line.op.starts_with("bit") ? 8192 : 8;
  }
  return bytes;
}

static std::vector<size_t> liveBytes(const std::vector<Block *> &blocks) {
  std::vector<size_t> live(program.lines.size() + 2);
  for (Block *b : blocks) live[b->first] += b->bytes, live[b->last + 1] -= b->bytes;
  for (size_t i = 1; i < live.size(); i++) live[i] += live[i - 1];
  return live;
}

static void explainPeak(const std::vector<Block *> &blocks) {
  const std::vector<size_t> live = liveBytes(blocks);
  for (std::ofstream file(anew(given("lives") ? options["lives"] : "")); Block *b : blocks)
    if (b->bytes >> 20)
      file << program.lines[b->first].number << ' ' << program.lines[std::min<size_t>(b->last, program.lines.size() - 1)].number << ' '
           << b->bytes << ' ' << b->name << '\n';
  int peak = std::ranges::max_element(live) - live.begin(), shown = 0;
  if (given("memory") && options["memory"] != "1") {
    std::ofstream file(anew(options["memory"]));
    for (size_t i = 0; i < program.lines.size(); i++) file << program.lines[i].number << ' ' << live[i] << '\n';
  }
  const Line &line = program.lines.at(peak);
  printf("%.2f GB are live at line %d (%s, %s):\n", live[peak] / 1e9, line.number, line.op.c_str(), line.json["tag"].str().c_str());
  for (Block *b : blocks)
    if (b->first <= peak && peak <= b->last && !b->fixed && shown++ < 30)
      printf("  %8.3f GB  %s, lines %d to %d\n", b->bytes / 1e9, b->name.c_str(), program.lines[b->first].number, program.lines[std::min<size_t>(b->last, program.lines.size() - 1)].number);
}

namespace {
constexpr size_t SMALL = 4 << 20, LARGE = 8 << 20, MOVABLE = 32 << 20;

struct Placed {
  size_t start, end;
  int first, last;
};
}  // namespace

// Places under the ceiling that together last a block's life, or none. Each shares one line with the next.
static std::vector<Placed> wander(const Block &b, std::vector<Placed> taken, size_t floor, size_t ceiling) {
  const size_t size = roundUp(b.bytes, 256);
  std::ranges::sort(taken, {}, &Placed::first);
  std::vector<Placed> path, gaps, narrower;
  auto avoid = [&](const Placed &p) {
    narrower.clear();
    for (const Placed &gap : gaps)
      for (Placed side : {Placed{gap.start, std::min(gap.end, p.start)}, Placed{std::max(gap.start, p.end), gap.end}})
        if (side.start + size <= side.end) narrower.push_back(side);
    return !narrower.empty() && (gaps.swap(narrower), true);
  };
  for (Placed from{0, 0, 0, b.first}; from.last < b.last; from = path.back()) {
    gaps = {{floor, ceiling}};
    if (!avoid(from)) return {};
    auto blocker = std::ranges::find_if(taken, [&](const Placed &p) { return p.last >= from.last && !avoid(p); });
    int last = blocker == taken.end() ? b.last : blocker->first - 1;
    for (auto [start, end] : b.still | std::views::reverse)
      if (start <= last && last < end) last = start - 1;
    if (last <= from.last) return {};
    path.push_back({gaps[0].start, gaps[0].start + size, from.last, last});
  }
  return path;
}

// In turn, each block takes the lowest place that is free throughout its life. If that is over the ceiling, it tries
// to move from gap to gap instead. Those that are uploaded ahead must come first. Returns the highest end.
static size_t place(std::span<Block *const> blocks, size_t floor, size_t ceiling) {
  constexpr int PERIOD = 1024;
  std::vector<std::vector<Placed>> during(program.lines.size() / PERIOD + 1);
  std::vector<Placed> taken, path;
  size_t height = floor;
  for (Block *b : blocks) {
    taken.clear(), path.clear(), b->moves.clear();
    for (int t = b->first / PERIOD; t <= b->last / PERIOD; t++)
      for (const Placed &p : during[t])
        if (p.first <= b->last && b->first <= p.last && (p.first >= t * PERIOD || b->first >= t * PERIOD)) taken.push_back(p);
    if (b->first / PERIOD != b->last / PERIOD) std::ranges::sort(taken, {}, &Placed::start);
    size_t size = roundUp(b->bytes, 256), start = floor;
    for (const Placed &p : taken) {
      if (p.start >= start + size) break;
      start = std::max(start, p.end);
    }
    if (start + size > ceiling && size >= MOVABLE && b->kind < Buffer::Tree && !b->fixed && b->upload == Block::Now) path = wander(*b, taken, floor, ceiling);
    if (path.empty()) path.push_back({start, start + size, b->first, b->last});
    if (b->upload == Block::Ahead) path = {{start, start + size, 0, b->last}, {start, start + size, program.aheadFrom, (int)program.lines.size()}};
    for (const Placed &p : path) {
      for (int t = p.first / PERIOD; t <= p.last / PERIOD; t++) during[t].insert(std::ranges::upper_bound(during[t], p.start, {}, &Placed::start), p);
      if (&p != &path[0] && b->upload == Block::Now) b->moves.emplace_back(p.first + 1, p.start);
      height = std::max(height, p.end);
    }
    b->offset = path[0].start;
  }
  return height;
}

static bool lasts(const Block *b) { return b->first > 0 && b->last > 0.95 * program.lines.size(); }

// Looks for a good order: large and lasting blocks first, and those that end up too high move forward.
// Once all fit, so do those that wander, and the order with the fewest bytes moved wins.
static size_t placeLarge(std::vector<Block *> blocks, size_t floor, size_t ceiling) {
  auto weight = [](Block *b) { return b->bytes < LARGE && lasts(b) ? 1e30 : b->bytes; };  // These pile up from the floor.
  for (Block *b : blocks) b->urgency = weight(b) * std::pow(b->last - b->first + 1, 0.25);
  auto label = [](Block *b) { return std::to_string(b->first) + " " + b->name; };
  std::multimap<std::string, double> kept;
  std::ifstream file(options["order"]);
  for (std::pair<std::string, double> x; file >> x.second && file.ignore() && std::getline(file, x.first);) kept.insert(x);
  size_t named = 0;
  for (Block *b : blocks)
    if (auto found = kept.find(label(b)); found != kept.end()) b->urgency = kept.extract(found).mapped(), named++;
  const bool hasOrder = 2 * named > blocks.size();
  const bool hopeless = floor + std::ranges::max(liveBytes(blocks)) > ceiling;
  const int tries = given("tries") ? std::stoi(options["tries"]) : 100;
  std::minstd_rand random(tries - 99);
  std::vector<Block *> best;
  std::vector<double> urgencies;
  size_t least = ~0ull;
  for (int attempt = 0, last = tries, restarts = 0;; attempt++) {
    std::ranges::stable_sort(blocks, std::greater(), [](Block *b) { return std::pair(b->upload, b->urgency); });
    const size_t height = place(blocks, floor, ceiling);
    size_t moved = 0;
    for (Block *b : blocks) moved += b->moves.size() * b->bytes;
    if (height <= ceiling && best.empty()) last = attempt + tries * 3 / 10;
    if (height <= ceiling && moved < least) best = blocks, least = moved, urgencies.clear(), std::ranges::transform(best, std::back_inserter(urgencies), &Block::urgency);
    if ((hasOrder && height <= ceiling) || (!least && !attempt) || hopeless || (attempt == last && best.empty())) return height;
    if (!least || (attempt == last && (least < 2 * ceiling || restarts++))) {
      std::ofstream file(anew(options["order"]));
      for (size_t i = 0; i < best.size(); i++) file << std::setprecision(17) << urgencies[i] << ' ' << label(best[i]) << '\n';
      return place(best, floor, ceiling);
    }
    for (Block *b : blocks)  // If much still moves in the end, a second search counts all short lives alike.
      if (attempt == last) b->urgency = weight(b) * (b->last - b->first + program.lines.size() / 20.);
      else if (b->offset + b->bytes > ceiling || (height <= ceiling && !b->moves.empty())) b->urgency *= 1 + random() % 100 / 50.;
    if (attempt == last) last += tries / 2;
  }
}

// The many smaller blocks have the start of the memory to themselves. When its life begins, each takes the tightest gap.
static size_t placeSmall(const std::vector<Block *> &blocks) {
  std::vector<std::pair<int, Block *>> events;
  for (Block *b : blocks) events.insert(events.end(), {{2 * b->first, b}, {2 * b->last + 1, b}});
  std::ranges::stable_sort(events, {}, &std::pair<int, Block *>::first);
  std::map<size_t, size_t> gaps;  // start and end
  std::set<std::pair<size_t, size_t>> bySize;
  auto add = [&](size_t start, size_t end) {
    if (start < end) gaps[start] = end, bySize.emplace(end - start, start);
  };
  auto take = [&](size_t start) {
    const size_t end = gaps.extract(start).mapped();
    bySize.erase({end - start, start});
    return end;
  };
  size_t height = CONTROL_BYTES;
  add(height, SIZE_MAX);
  for (auto [time, b] : events) {
    const size_t size = roundUp(b->bytes + !b->bytes, 256);
    if (time % 2 == 0) b->offset = bySize.lower_bound({size, 0})->second;
    size_t start = b->offset, end = start + size;
    height = std::max(height, end);
    if (time % 2 == 0) {
      add(end, take(start));
      continue;
    }
    if (gaps.count(end)) end = take(end);
    if (auto before = gaps.lower_bound(start); before != gaps.begin() && (--before)->second == start) take(start = before->first);
    add(start, end);
  }
  return height;
}

// A batch would begin by waiting for its first weights. So they come at the end of the batch before, once that has room.
static void planUploads(const std::vector<size_t> &live, size_t room) {
  auto fetches = [](const Line &line) { return line.op == "call fetch" && !(given("defer") && line.json["late"].flag()); };
  std::vector<Block *> first;
  size_t bytes = 0;
  for (const Line &line : program.lines | std::views::take_while([](const Line &line) { return line.op != "sums"; }))
    if (fetches(line) && !waitsForRoom(line) && line.writes[0]->writers == 1 && !line.writes[0]->hollow) bytes += first.emplace_back(line.writes[0])->bytes;
  int &from = program.aheadFrom = program.lines.size() - 1;
  while (from && live[from - 1] + bytes < 0.85 * room && !fetches(program.lines[from - 1])) from--;
  while (program.lines[from].aside || program.lines[from].op == "aside") from++;
  // They then lie there from the start, which must not lift the peak over the room. What can rest on the host gives way.
  std::vector<size_t> begins(live.size());
  size_t later = 0, peak = 0;
  for (Block *b : first)
    if (b->bytes < LARGE || b->last < from) begins[std::max(b->first, 0)] += b->bytes, later += b->bytes;
  for (size_t i = 0; i < live.size(); i++) later -= begins[i], peak = std::max(peak, live[i] + later);
  const bool fits = program.parkOver || !program.stays.empty() || peak <= std::max(room, std::ranges::max(live));
  for (Block *b : first) {
    if (b->bytes < LARGE) b->upload = Block::Once, b->first = 0, b->last = program.lines.size();
    else if (fits && b->last < from && live[from] + bytes < room) b->upload = Block::Ahead, b->first = 0;
  }
}

#ifdef LONG
// The cards would wait for the tape's inputs. So the next batch begins there, if its weights have come and there is room.
static void planOpening(const std::vector<size_t> &live, size_t room) {
  const int from = std::ranges::find(program.lines, "handover", &Line::op) - program.lines.begin();
  std::set<Block *> own;
  for (Line &line : std::span(program.lines).subspan(program.opening, program.opened - program.opening)) {
    if (line.op == "call await" && !line.writes[0]->fixed && line.writes[0]->upload == Block::Now) return;
    std::ranges::copy_if(line.uses, std::inserter(own, own.end()), [](Block *b) { return b->first >= 0 && !b->fixed; });
    for (Block &b : line.apart) b.last = program.opened, own.insert(&b);
    own.insert(&line.scratch);
  }
  size_t bytes = *std::max_element(live.begin() + std::max(program.aheadFrom, 0), live.end());
  for (Block *b : own) bytes += b->bytes;
  if (program.aheadFrom > from || bytes > 0.85 * room) return;
  for (Block *b : own)
    if (b->upload == Block::Now) b->upload = Block::Ahead, b->first = 0, b->last = b->bytes < LARGE ? program.lines.size() : b->last;
  program.passFrom = from;
}

#endif
// A low guess of when each line begins, in seconds. A pace is the GB of its buffers that a line gets through in a second.
static std::vector<double> guessClock() {
  static const std::map<std::string_view, double> paces{
      {"sums", 700},       {"lanes", 1000}, {"gram", 1700},  {"sumcheck", 350}, {"bitcommit", 150}, {"bitfold", 1200}, {"bitopen", 650},
      {"bitproduct", 350}, {"commit", 70},  {"early", 1000}, {"call", 2500}};
  std::vector<double> clock{0};
  for (const Line &line : program.lines) {
    const bool works = paces.count(line.json["op"].text) && line.op != "call fetch" && line.op != "call await" && line.op != "reopen";
    double bytes = 0;
    for (const Block *b : line.uses) bytes += b->kind < Buffer::Tree ? b->bytes : 0;
    const double pace = works ? (*program.config)["paces"][line.json["name"].text].num(paces.at(line.json["op"].text)) : INFINITY;
    clock.push_back(clock.back() + (given("defer") && line.json["late"].flag() ? 0 : bytes / pace / 1e9 + (line.op == "sum") * 1e-5));
  }
  return clock;
}

namespace {
// One direction of the link to the host.
struct Link {
  std::map<double, double> busy;  // from, to

  void take(double from, double to) {
    auto first = busy.upper_bound(from);
    if (first != busy.begin() && std::prev(first)->second >= from) from = (--first)->first;
    auto end = first;
    for (; end != busy.end() && end->first <= to; end++) to = std::max(to, end->second);
    busy.erase(first, end), busy[from] = to;
  }
  // The first free stretch of this length from a time on.
  double after(double time, double length) const {
    auto next = busy.upper_bound(time);
    if (next != busy.begin()) time = std::max(time, std::prev(next)->second);
    for (; next != busy.end() && next->first < time + length; next++) time = next->second;
    return time;
  }
  // The start of the last one that ends by then.
  double before(double time, double length) const {
    for (auto next = busy.lower_bound(time); next != busy.begin() && (--next)->second > time - length;) time = next->first;
    return time - length;
  }
};
}  // namespace

// Wherever more than the limit is live, those buffers go to the host that have longest to wait for their next use.
// With --rest the copies run beside the work, so they need time. They keep away from calls that pull experts from other cards.
static void findStays(std::vector<size_t> live, size_t limit) {
  const bool beside = given("rest");
  const double rate = 1e9 * std::stod(given("link") ? options["link"] : "10");
  const size_t least = given("least") ? std::stod(options["least"]) * 1e6 : program.header["toy"].flag() ? 2048 : MOVABLE;
  const std::vector<double> clock = guessClock();
  auto lineAt = [&](double time) { return int(std::ranges::lower_bound(clock, time) - clock.begin()); };
  if (given("memory")) printf("a batch takes %.1f s or more\n", clock.back());
  Link down, up;
  std::map<Block *, std::set<int>> uses, writes;
  for (const Line &line : program.lines) {
    const int i = line.scratch.first;
    const bool pulls = line.op.ends_with("_routed"), calm = line.op == "sums" || line.op == "bitcommit" || line.op.starts_with("call ");
    if ((pulls || (!calm && given("calm"))) && clock[i] + 2e-3 < clock[i + 1]) down.take(clock[i], clock[i + 1]), up.take(clock[i], clock[i + 1]);
    for (Block *b : line.uses) {
      const bool plain = b->kind == Buffer::Tree && b->bytes >= std::min(least, LARGE) && program.lines[b->first].op == "commit" && !program.lines[b->first].json.has("keep") &&
                         !program.lines[b->first].json["away"].flag();
      if (!plain && (b->hollow || b->bytes < least || b->kind >= Buffer::Tree || b->fixed || b->upload != Block::Now)) continue;
      uses[b].insert(i);
      if (contains(line.writes, b) || b->room || (b->kind != Buffer::Planes && b->kind != Buffer::Int)) writes[b].insert(i);
    }
  }
  for (double end = 0; const Line &line : program.lines) {  // Weights come at once.
    if (line.op != "call fetch" || line.writes[0]->upload != Block::Now || (given("defer") && line.json["late"].flag())) continue;
    const double start = std::max(end, clock[line.scratch.first]);
    up.take(start, end = start + line.writes[0]->bytes / (line.writes[0]->each ? 1 : program.cards) / 14e9);
  }
  std::vector<Block *> coming, present;
  for (auto &[b, own] : uses) {
    for (int fill : b->filled | std::views::keys) writes[b].insert(fill);
    for (auto [start, end] : b->still) {
      own.insert({std::clamp(start, b->first, b->last), std::clamp(end, b->first, b->last)});
      if (auto w = writes[b].lower_bound(start); w != writes[b].end() && *w <= end) writes[b].insert(end);
    }
    writes[b].insert(b->first), coming.push_back(b);
  }
  std::ranges::sort(coming, std::greater(), [](Block *b) { return std::pair(b->first, b->offset); });
  std::map<Block *, Stay *> latest;
  for (int i = 0; i < (int)program.lines.size(); i++) {
    if (live[i] <= limit) continue;
    for (; !coming.empty() && coming.back()->first < i; coming.pop_back()) present.push_back(coming.back());
    std::erase_if(present, [&](Block *b) { return b->last <= i; });
    while (live[i] > limit) {
      Stay best{};
      double from = 0, to = 0;
      for (Block *b : present) {
        const auto &own = uses[b];
        const auto next = own.lower_bound(i);
#ifdef CHAIN
        if (next == own.begin() || next == own.end() || *next == i || *next > b->last) continue;  // past its last, a tree is read on the host (away)
#else
        if (next == own.begin() || next == own.end() || *next == i) continue;
#endif
        if (std::ranges::any_of(b->still, [&](auto span) { return span.first <= i && i <= span.second; })) continue;
        Stay stay{};
        stay.buffer = b, stay.sent = stay.freed = *std::prev(next) + 1, stay.called = stay.back = *next;
        double start = 0, end = 0;
        if (beside) {
          const double length = b->bytes / rate;
          const int written = 1 + std::max(*std::prev(writes[b].lower_bound(i)), latest[b] ? latest[b]->back - 1 : 0);
          if (latest[b] && writes[b].lower_bound(latest[b]->copy->sent) == writes[b].lower_bound(i)) stay.copy = latest[b]->copy;
          for (stay.sent = written; !stay.copy && stay.sent <= i && (start = down.after(clock[stay.sent], length)) > clock[stay.sent];)
            stay.sent = lineAt(start);
          if (!stay.copy) stay.freed = std::max({stay.freed, stay.sent + 1, lineAt(start + length)});
          end = up.before(clock[stay.back], length), stay.called = std::min<int>(stay.back, std::ranges::upper_bound(clock, end) - clock.begin() - 1);
        }
        if (stay.freed > i || stay.called <= i) continue;
        auto worth = [&](const Stay &s) { return beside ? clock[s.called] - clock[i] : s.back - s.freed; };
        if (!best.buffer || worth(stay) > worth(best)) best = stay, from = start, to = end;
      }
      if (!best.buffer) break;
      Stay &stay = *(latest[best.buffer] = &program.stays.emplace_back(best));
      Block *b = stay.buffer;
      if (!stay.copy) {
        stay.copy = &stay, stay.bytes = b->bytes, stay.first = stay.sent;
        if (beside) down.take(from, from + b->bytes / rate), b->still.emplace(stay.sent, stay.freed - 1);
      }
      if (beside) up.take(to, to + b->bytes / rate), b->still.emplace(stay.called, stay.back);
      stay.copy->last = stay.back;
      for (int k = stay.freed; k < stay.called; k++) live[k] -= b->bytes;
      uses[b].erase(uses[b].begin(), uses[b].find(stay.back));
    }
  }
}

// Small blocks that crowd far from the peak, as where waiting terms close, lie inside one block, which replaces them.
static void setCrowdApart(std::vector<Block *> &blocks, auto &regions) {
  std::vector<Block *> small, own;
  std::ranges::copy_if(blocks, std::back_inserter(small), [](Block *b) { return b->bytes < LARGE; });
  const std::vector<size_t> live = liveBytes(blocks), crowd = liveBytes(small);
  const size_t high = std::ranges::max(live) / 4 * 3;
  const int start = std::ranges::find(program.lines, "sums", &Line::op) - program.lines.begin();  // Earlier uploads may stay.
  int first = std::ranges::max_element(crowd) - crowd.begin(), last = first;
  if (first <= start) return;
  while (first > start && live[first - 1] < high) first--;
  while (last + 1 < (int)program.lines.size() && live[last + 1] < high) last++;
  if (!std::erase_if(blocks, [&](Block *b) { return b->bytes < LARGE && first < b->first && b->last < last && own.emplace_back(b); })) return;
  Block &region = regions.emplace_back(Block(), own).first;
  region.name = "(small blocks)", region.kind = Buffer::Tree, region.bytes = std::max(LARGE, placeSmall(own)), region.first = first, region.last = last;
  blocks.push_back(&region);
}

// Using a block's memory again at once would tie independent tasks together (fuse.cu). So it stays to the end of its run
// of launches, where there is room.
static void linger(std::vector<Block *> blocks) {
  constexpr size_t ALWAYS = 192 << 20, MARGIN = 4ull << 30;  // may linger even at the peak; what more must stay under it
  const auto &lines = program.lines;
  const int last = lines.size() - 1;
  std::vector<int> ends(lines.size(), last);
  for (int i = last; i-- > 0;) ends[i] = onlyLaunches(lines[i]) && onlyLaunches(lines[i + 1]) ? ends[i + 1] : i;
  std::vector<size_t> live = liveBytes(blocks), added(live.size());
  const size_t peak = given("rest") ? program.parkOver : program.parkOver ? 0 : std::ranges::max(live);
  std::ranges::stable_sort(blocks, {}, &Block::bytes);
  for (Block *b : blocks) {
    auto fits = [&](int i) {
      const size_t more = added[i] + b->bytes;
      return more < ALWAYS || (b->bytes >= LARGE && more < MARGIN && live[i] + more + MARGIN < peak);
    };
    const int least = std::min(b->last + 128 * (b->bytes < SMALL), last), end = ends[std::min(b->last, last)];
    while (b->last < least || (b->last < end && fits(b->last + 1))) added[++b->last] += b->bytes;
  }
}

// No two blocks share a byte at the same line.
static void checkPlaces(const std::vector<Block *> &blocks) {
  std::vector<std::tuple<int, bool, size_t, const Block *>> events;  // line, whether it ends, place
  for (const Block *b : blocks) {
    auto lies = [&](size_t at, int first, int last) { events.insert(events.end(), {{first, false, at, b}, {last, true, at, b}}); };
    std::pair<int, size_t> from{b->first + 1, b->offset};
    for (auto to : b->moves) lies(from.second, from.first - 1, to.first - 1), from = to;
    lies(from.second, from.first - 1, b->last);
    if (b->upload == Block::Ahead) lies(b->offset, std::max(program.aheadFrom, b->last + 1), program.lines.size() + 1);
  }
  std::ranges::sort(events);
  std::map<size_t, const Block *> held;
  for (auto [line, ends, at, b] : events) {
    if (!b->bytes || (ends && held.erase(at))) continue;
    auto next = held.lower_bound(at), before = next == held.begin() ? held.end() : std::prev(next);
    for (auto other : {next, before})
      if (other != held.end() && other->first < at + b->bytes && at < other->first + other->second->bytes) fail("%s and %s share a place", b->name.c_str(), other->second->name.c_str());
    held[at] = b;
  }
}

void Program::planMemory(bool explain) {
  placeHollow();
  const double beside = getenv("PROVE_BESIDE") && !given("fit") ? std::max(atof(getenv("PROVE_BESIDE")) - 0.4, 0.) * 1e9 : 0;
  const size_t room = (given("room") ? std::stod(options["room"]) * 1e9 : 83.5e9 - matrixBytes - hollowBytes - std::max<double>(pinnerBytes, 0.6e9 * given("pin"))) - beside;
  if (beside && !parkOver) options["rest"], parkOver = room - 2.5e9;
  std::vector<Block *> blocks;
  for (Block &b : buffers)
    if (b.first >= 0 && !b.hollow) blocks.push_back(&b);
  if (given("last-sums"))
    for (Block *b : blocks) b->first = 0, b->last = lines.size() - 1;
  for (Line &line : lines) {
    if (line.scratch.bytes) blocks.push_back(&line.scratch);
    for (Block &b : line.apart) blocks.push_back(&b);
  }
  linger(blocks);
  std::list<std::pair<Block, std::vector<Block *>>> regions;
  setCrowdApart(blocks, regions);
  std::ranges::stable_sort(blocks, std::greater(), &Block::bytes);
  // Trees that wait for the end would otherwise hold their room from the start.
  const auto rest = std::ranges::stable_partition(blocks, [&](Block *b) {
    return b->bytes >= (given("large") ? std::stod(options["large"]) * 1e6 : LARGE) || (b->bytes >= SMALL / 4 && lasts(b));
  }).begin();
  if (given("batches") && !given("resident")) planUploads(liveBytes(blocks), room);
#ifdef LONG
  if (opened && aheadFrom < 0) aheadFrom = std::ranges::find(lines, "handover", &Line::op) - lines.begin();
  if (opened) planOpening(liveBytes(blocks), room), passFrom < 0 ? fail("--ahead finds no room or no weights") : void();
#endif
#ifdef CHAIN
  if (!stays.empty()) {  // The program's own rests, as far as the buffer still has uses around them.
    std::deque<Stay> kept;
    std::map<const Stay *, Stay *> moved;
    std::map<const Block *, Stay *> latest;
    const size_t least = header["toy"].flag() ? 2048 : LARGE;
    // The lines that read or write a block. A rest is
    // refused if any of them, or a hold of another track or an upload, falls between its send and its back, and a
    // host copy serves again only if nothing but these plain readers used the block since it was sent.
    std::map<const Block *, std::vector<int>> used;
    static const std::set<std::string_view> PEERS = {"sums", "matrix", "deal", "early", "open", "handover", "planes", "forward"};  // whose kernels reach other cards' buffers (c.peer)
    for (int i = 0; i < (int)lines.size(); i++)
      for (const Block *b : lines[i].uses) used[b].push_back(i);
    static const std::set<std::string_view> READERS = {"sum", "copy", "index", "gram", "bitsum", "subsets"};
    auto uses = [&](const Block *b, int from, int to, bool readers) {
      auto &at = used[b];
      for (auto i = std::ranges::lower_bound(at, from); i != at.end() && *i < to; i++)
        if (!readers || b->room || contains(lines[*i].writes, b) || !(READERS.count(lines[*i].op) || lines[*i].op.starts_with("call "))) return true;
      return false;
    };
    std::vector<int> ends;  // the lines that end a tick, which all cards meet
    for (int i = 0; i < (int)lines.size(); i++)
      if (lines[i].op == "lanes") ends.push_back(i);
    auto reaches = [](const Line &line) { return PEERS.count(line.op) || line.op.find("neurons") != std::string::npos || line.op.find("routed") != std::string::npos; };
    auto metSince = [&](const Block *b, int freed) {  // whether all cards met since its last use before freed that reached other cards
      auto &at = used[b];
      for (auto i = std::ranges::lower_bound(at, freed); i != at.begin();)
        if (reaches(lines[*--i])) {
          auto end = std::ranges::lower_bound(ends, *i);
          return end != ends.end() && *end < freed;
        }
      return true;
    };
    int refused = 0, stale = 0, joined = 0;
    auto held = [](const Block *b, int from, int to) { return std::ranges::any_of(b->still, [&](auto span) { return span.first < to && span.second >= from; }); };
    for (Stay &stay : stays) {
      const Block *b = stay.buffer;
      if (b->bytes < least || b->kind >= Buffer::Tree || b->fixed || b->upload != Block::Now || stay.sent <= b->first || b->last < stay.back) continue;
      if (!metSince(b, stay.freed) || uses(b, stay.sent, stay.back, false) || held(b, stay.sent, stay.back)) {
        refused++;
        continue;
      }
      if (moved.count(stay.copy) && uses(b, moved[stay.copy]->sent, stay.sent, true)) stay.copy = &stay, stale++;  // Its host copy may be stale.
      if (Stay *last = latest[b]; last && stay.freed <= last->back) {  // No line of this prover uses it in between.
        last->called = stay.called, last->back = stay.back, last->copy->last = stay.back, moved[&stay] = last;
        stay.buffer->still.emplace(stay.called, stay.back), joined++;
        continue;
      }
      const bool copied = moved.count(stay.copy);
      if (!copied && stay.sent + 1 >= stay.called) continue;  // Its copy must go, and there is no line to wait for it.
      Stay &own = *(moved[&stay] = latest[b] = &kept.emplace_back(stay));
      own.copy = copied ? moved[stay.copy] : &own;
      if (own.copy == &own) own.freed = std::max(own.freed, own.sent + 1);  // A copy is waited for after the line that starts it.
      if (own.copy == &own) own.bytes = b->bytes, own.first = own.sent, own.buffer->still.emplace(own.sent, own.freed - 1);
      own.copy->last = own.back, own.buffer->still.emplace(own.called, own.back);
    }
    TELL("the program's %zu rests: %zu kept, %d joined to the one before, %d refused (other cards reach it and haven't met since, or a use or a hold falls between send and back), %d send again since their host copy may be stale\n",
           stays.size(), kept.size(), joined, refused, stale);
    stays = std::move(kept);
  } else
#endif
  if (parkOver) findStays(liveBytes(blocks), parkOver);

  // From each return on, a parked buffer is placed as a block of its own.
  std::vector<Block *> large(blocks.begin(), rest), onHost;
  std::deque<Block> returned;
  for (Stay &stay : stays | std::views::reverse) {
    large.push_back(&returned.emplace_front(*stay.buffer));
    if (stay.copy == &stay) onHost.push_back(&stay);
    REQUIRE(stay.buffer->first < stay.sent && stay.back <= stay.buffer->last);
    for (auto [first, last] : stay.buffer->filled) REQUIRE(last < stay.copy->sent || stay.freed <= first);
    returned[0].first = stay.called, stay.buffer->last = stay.freed - 1;
  }
  const size_t floor = placeSmall({rest, blocks.end()});
  if (explain) printf("small buffers take %.2f GB\n", floor / 1e9);
  arenaBytes = placeLarge(large, floor, room);
  if (beside && arenaBytes > room) fail("this doesn't fit beside what PROVE_BESIDE names");
  for (Block *b : large)
    if (explain && b->moves.empty() && b->offset + b->bytes > room)
      printf("no room for %s, %.3f GB at %.3f, lines %d to %d\n", b->name.c_str(), b->bytes / 1e9, b->offset / 1e9, lines[b->first].number, lines[std::min<size_t>(b->last, lines.size() - 1)].number);
  large.insert(large.end(), rest, blocks.end());
  if (explain || (arenaBytes > 83e9 && talks())) explainPeak(large);
  checkPlaces(large);

  size_t moved = 0, parked = 0, sent = 0;
  auto noteMoves = [&](Block *b, const Block &part) {
    for (auto [index, offset] : part.moves) lines[index].moved.push_back(b), moved += b->bytes;
  };
  for (Block *b : blocks) noteMoves(b, *b);
  for (auto part = returned.begin(); Stay &stay : stays) {
    Block *b = stay.buffer;
    b->moves.emplace_back(stay.called, part->offset), b->last = part->last, parked += b->bytes;
    std::ranges::copy(part->moves, std::back_inserter(b->moves));
    noteMoves(b, *part++), lines[stay.called].called.push_back(&stay), lines[stay.back].back.push_back(&stay);
    if (stay.copy == &stay) sent += b->bytes, lines[stay.sent].sent.push_back(&stay), lines[stay.freed].freed.push_back(&stay);
  }
  if (moved) TELL("%.1f GB move in each batch, to close gaps\n", moved / 1e9);
  if (parked)
    parkedBytes = placeSmall(onHost),
    TELL("%.1f GB go to the host in each batch and %.1f come back, through %.1f GB a card\n", sent / 1e9, parked / 1e9, parkedBytes / 1e9);
  if (parkedBytes > 100e9) failCode = NO_ROOM, fail("that is too much pinned memory; raise --park");
  for (auto &[region, own] : regions)
    for (Block *b : own) b->offset += region.offset;
  for (Block &b : buffers)
    if (b.fixed) b.offset = b.fixed->offset;
  if ((hollowAddresses = placeHollow())) TELL("%.1f GB of hollow buffers share %.2f GB\n", hollowAddresses / 1e9, hollowBytes / 1e9);
}

const Json &Card::config() const { return *program.config; }
bool Card::parks() const { return program.parkOver && !given("rest"); }
bool Card::toy() const { return program.header["toy"].flag(); }

const Buffer &Card::buffer(const Json &where) const {
  auto named = program.names.find(where.type == Json::String ? where.text : where["b"].text);
  if (named == program.names.end()) fail("no buffer is named in \"%s\"", where.str().c_str());
  return *named->second;
}

bool Card::unread(const Json &where) const {
  return program.names.at(where.text)->lastUse == currentLine && !given("trace");
}

View Card::view(const Json &where) const {
  View v{&buffer(where), where["o"].num(), where["c"].num(), where["ls"].num(), where["s"].nums()};
  if (where.has("l")) v.l = std::make_shared<View>(view(where["l"]));
  if (where.has("form")) v.form = &where["form"];
  v.p = arenas[id] + offsetOf(v.b) + (v.o + v.c * id) * v.b->entryBytes();
#ifdef CHAIN
  if (const Units *units = v.b->units.get()) v.p = arenas[id] + offsetOf(v.b) + (units->before[v.o / units->size] * units->size + v.o % units->size) * v.b->entryBytes();
#endif
  return v;
}

static std::recursive_mutex claiming;

static char *claim(Card &c, Buffer &b, size_t bytes) {
  if (c.sizing) {
    std::lock_guard lock(claiming);
    b.bytes = std::max(b.bytes, bytes);
  } else if (bytes > b.bytes) {
    fail("%s has grown since the sizing pass", b.name.c_str());
  }
  return c.arenas[c.id] + b.offset;
}

void *Card::hold(const Json &where, size_t bytes) {
  Block &b = (Block &)buffer(where);
  if (std::lock_guard lock(claiming); sizing && b.kind == Buffer::Raw) b.still.emplace(b.first, b.last);  // Calls keep pointers into it.
  return claim(*this, b, bytes);
}

void *Card::scratchBytes(size_t bytes) {
  REQUIRE(batch < 0);
  size_t start = std::exchange(scratchUsed, scratchUsed + roundUp(bytes, 256));
  return claim(*this, currentLine->ownScratch(), scratchUsed) + start;
}

void *Card::scratchApart(size_t bytes) {
  REQUIRE(batch < 0);
  if (currentLine->aside) return scratchBytes(bytes);
  std::lock_guard lock(claiming);
  if (apartUsed == currentLine->apart.size()) currentLine->apart.emplace_back(currentLine->scratch).bytes = 0;
  return claim(*this, currentLine->apart[apartUsed++], bytes);
}

const void *Card::jobBytes(const void *data, size_t bytes) {
  struct Pool {
    size_t asked = 0, left = 0;
    char *next = nullptr;
  } &pool = slot<Pool>(nullptr);
  static const double most = 1e9 * std::stod(option("jobs-on-card", "1.5"));
  if (sizing || batch >= 0 || (pool.asked += bytes) < most) return constantBytes(data, bytes);
  const size_t size = roundUp(bytes + 1, 256);
  if (size > pool.left) CUDA(cudaHostAlloc(&pool.next, pool.left = std::max<size_t>(size, 64 << 20), cudaHostAllocPortable | cudaHostAllocMapped));
  pool.left -= size;
  return memcpy(std::exchange(pool.next, pool.next + size), data, bytes);
}

const void *Card::constantBytes(const void *data, size_t bytes) {
  struct Pool {
    std::unordered_map<std::string, char *> known;
    char *next = nullptr;
    size_t left = 0;
  } &pool = slot<Pool>(nullptr);
  REQUIRE(batch < 0);
  if (sizing && currentLine && (currentLine->op.starts_with("sum") || currentLine->op == "copy")) return arenas[id];  // These name places that aren't dealt yet.
  char *&place = pool.known[std::string((const char *)data, bytes)];
  if (place) return place;
  size_t size = roundUp(bytes + 1, 256);
  if (static auto &byOp = *new std::map<std::string, size_t>; !id && given("constants")) {
    static const int once = atexit([] { for (auto &[op, n] : byOp) printf("%.3f GB of constants for %s\n", n / 1e9, op.c_str()); });
    byOp[currentLine ? currentLine->op : ""] += size;
  }
  if (size > pool.left) CUDA(cudaMalloc(&pool.next, pool.left = std::max<size_t>(size, 8 << 20)));
  place = pool.next, pool.next += size, pool.left -= size;
  CUDA(cudaMemcpyAsync(place, data, bytes, cudaMemcpyHostToDevice, stream));
  return place;
}
