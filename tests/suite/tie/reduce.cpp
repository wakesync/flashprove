// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// reduce GRAMMAR moves|plans FILE reads a schedule or a book of plans by the types that grammar.py finds in Lean's source.
// It prints what makes leaves, and leaves out the reasoning. A shared value is printed once, in a row of its own.
#include <fcntl.h>
#include <sys/mman.h>
#include <sys/stat.h>

#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <map>
#include <set>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

using std::string, std::string_view, std::to_string, std::vector;
using u64 = uint64_t;

enum Kind { NUM, SEQ, LIST, OPT, SHARED, SUM, SKIPS, PART, MATKIND, HOPE };
struct Type {
  Kind kind;
  vector<int> of;
  std::unordered_map<string_view, vector<int>> cases;
};

static vector<Type> types;
static std::map<string, int> top;
static int rule, short_unlap;
static const char *first, *last, *at;
static vector<u64> places[5];  // of the shared factors, terms, claims, tables and laws
static vector<bool> printed[5];
static bool again;   // in a value that was read before
static string* out;  // takes what is read, if set

[[noreturn]] static void fail(const char* what) {
  fprintf(stderr, "no %s at byte %ld\n", what, long(at - first));
  exit(1);
}

static char next() {
  while (at < last && (unsigned char)*at <= 32) at++;
  return at < last ? *at : 0;
}

static string_view word() {
  next();
  const char* from = at;
  while (at < last && (unsigned char)*at > 32) at++;
  if (out) out->append(from, at).push_back(' ');
  return {from, at};
}

static u64 number() {
  string_view x = word();
  u64 n = 0;
  if (x.starts_with('-')) x.remove_prefix(1);
  if (x.empty()) fail("number");
  for (char c : x) {
    if (c < '0' || c > '9') fail("number");
    n = 10 * n + (c - '0');
  }
  return n;
}

static string_view peek(int skip) {
  const char* from = at;
  string* kept = out;
  string_view x;
  for (out = nullptr; skip >= 0; skip--) x = word();
  at = from, out = kept;
  return x;
}

static void get(int type);

static void get(int type, string* into) {
  string* kept = out;
  out = into;
  get(type);
  out = kept;
}

static void print(const string& row) {
  fwrite(row.data(), 1, row.size(), stdout);
  putchar('\n');
}

static void reread(int kind, u64 n, int body, string* into) {
  const char* from = at;
  const bool was = again;
  at = first + places[kind][n], again = true;
  get(body, into);
  at = from, again = was;
}

static void shared(int kind, int body) {
  vector<u64>& known = places[kind];
  u64 n;
  if (next() == '+') {
    const u64 place = ++at - first;
    get(body, kind ? nullptr : out);
    if (!again) known.push_back(place);
    if (!kind || !out) return;
    n = std::lower_bound(known.begin(), known.end(), place) - known.begin();
    if (n == known.size() || known[n] != place) fail("known place");
  } else {
    string* kept = out;
    out = nullptr;
    n = number();
    out = kept;
    if (n >= known.size()) fail("shared value");
    if (!out) return;
    if (!kind) return reread(kind, n, body, out);
  }
  out->append(to_string(n)).push_back(' ');
  if (printed[kind].size() <= n) printed[kind].resize(2 * n + 1);
  if (printed[kind][n]) return;
  printed[kind][n] = true;
  string row = "FTCBL"[kind] + (" " + to_string(n) + " ");
  reread(kind, n, body, &row);
  print(row);
}

static void get(int type) {
  const Type& x = types[type];
  switch (x.kind) {
    case NUM:
      number();
      return;
    case SEQ:
      for (int y : x.of) get(y);
      return;
    case LIST:
      for (u64 n = number(); n--;) get(x.of[0]);
      return;
    case OPT:
      if (word() != "none") get(x.of[0]);
      return;
    case SHARED:
      return shared(x.of[0], x.of[1]);
    case SUM: {
      const auto found = x.cases.find(word());
      if (found == x.cases.end()) fail("such case");
      if (type == rule && found->first == "unlap" && peek(11) == "0" && stoull(string(peek(8))) < stoull(string(peek(7))))
        return get(short_unlap);
      for (int y : found->second) get(y);
      return;
    }
    case SKIPS: {  // numbers that end in a skip, one more, and another if there is a skip
      u64 skip = 0;
      for (int i = 0; i < x.of[0]; i++) skip = number();
      number();
      if (skip) number();
      return;
    }
    case PART:
      get(x.of[0]);
      if (next() == 'n') word(), get(x.of[1]);
      return;
    case MATKIND: {
      const u64 which = number();
      get(x.of[0]);
      if (which >= 2) get(x.of[1]);
      return;
    }
    case HOPE: {
      const char c = next();
      if (c == 's' || c == 't') word();
      get(x.of[c < 'a' ? 0 : c == 's' ? 1 : c == 't' ? 2 : 3]);
    }
  }
}

static void row(string text, int type) {
  get(type, &text);
  print(text);
}

// A case of a sum, of which the name and so many fields are printed
static void row(string text, int type, int fields) {
  const string_view name = word();
  text.append(name).push_back(' ');
  for (int y : types[type].cases.at(name)) get(y, fields-- > 0 ? &text : nullptr);
  print(text);
}

static void moves() {
  row("head ", top["head"]);
  if (peek(0) == "regrouped") {  // The text's definitions, with numbers of their own. Only the check of the circuit reads them.
    word(), get(top["regrouped"]);
    for (auto& known : places) known.clear();
  }
  const char* from = at;
  row("data ", top["shapes"]), row("own ", top["shapes"]);
  at = from;
  get(top["part"]);
  row("certs ", top["certs"]);
  for (u64 n = number(); n--;) {
    const string name = "given " + to_string(number()) + " ";
    if (peek(0) == "digit" || stoull(string(peek(1))) <= 65536) row(name, top["given"]);
    else get(top["given"]), print(name + "long");
  }
  get(top["kinds"]);
  const int move = top["move"];
  const std::set<string_view> wanted{"send", "commit", "query", "define", "ghost"};
  for (u64 i = 0, n = number(); i < n; i++) {
    const string_view kind = peek(0);
    if (kind == "draw") row("M " + to_string(i) + " ", move, 3);
    else if (wanted.contains(kind)) row("M " + to_string(i) + " ", move);
    else get(move);
  }
}

static void plans() {
  get(top["book"]);
  row("items ", top["items"]), row("answers ", top["answers"]);
  for (u64 n = number(); n--;) row("solve ", top["solve"], 1);
  get(top["pin"]);
  const int cue = top["cue"];
  u64 count = number();
  for (print("plans " + to_string(count)); count--;) {
    row("plan ", top["mask"]);
    get(top["hopes"]);
    for (u64 n = number(); n--;) {
      number();
      if (peek(0) != "act" || peek(1) == "own") row("A ", cue);
      else get(cue);
    }
  }
}

static vector<int> numbers(std::istream& in) {
  int n;
  in >> n;
  vector<int> found(n);
  for (int& x : found) in >> x;
  return found;
}

int main(int count, char** words) {
  if (count != 4) return 2;
  const vector<string> kinds{"num", "seq", "list", "opt", "shared", "sum", "skips", "part", "matkind", "hope"};
  std::ifstream grammar(words[1]);
  std::set<string> names;
  for (string kind, name; grammar >> kind;) {
    if (kind == "top") grammar >> name >> top[name];
    else if (kind == "case") grammar >> name, types.back().cases[*names.insert(name).first] = numbers(grammar);
    else types.push_back({Kind(std::find(kinds.begin(), kinds.end(), kind) - kinds.begin()), numbers(grammar), {}});
  }
  rule = top["rule"], short_unlap = top["unlap"];
  struct stat x;
  const int file = open(words[3], O_RDONLY);
  if (file < 0 || fstat(file, &x)) fail("file");
  at = first = (const char*)mmap(nullptr, x.st_size, PROT_READ, MAP_PRIVATE, file, 0);
  if (first == MAP_FAILED) fail("file");
  last = first + x.st_size;
  setvbuf(stdout, nullptr, _IOFBF, 1 << 22);
  string(words[2]) == "moves" ? moves() : plans();
  if (next()) fail("end");
  return fflush(stdout) || ferror(stdout);
}
