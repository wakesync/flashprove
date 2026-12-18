// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// A plain prover for MACHINE.md, against which the fast one is tested. TRACE.md has the command line.
#include <fcntl.h>
#include <grp.h>
#include <malloc.h>
#include <pwd.h>
#include <sys/random.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <unistd.h>

#include <cstring>
#include <deque>
#include <filesystem>
#include <format>
#include <fstream>
#include <iostream>
#include <mutex>
#include <set>
#include <sstream>

#include "machine.h"

static std::map<string, Buffer> buffers;
static string running;

void fail(const string& why, int code) {
  string said = running + ": " + why;
  for (char& x : said) x = (unsigned char)x < 32 ? '?' : x;
  fprintf(stderr, "line %ld %s\n", line_number, said.c_str());
  _exit(code);
}

string read_file(const string& path, i64 from, i64 n) {
  struct stat x;
  if (stat(path.c_str(), &x) || !S_ISREG(x.st_mode)) fail("can't read " + path);
  if (n < 0 && (n = x.st_size) >> 31) fail(path + " is too long");
  if (from < 0 || from > x.st_size - n) fail(path + " is too short");
  string bytes(n, 0);
  if (!std::ifstream(path).seekg(from).read(bytes.data(), n)) fail("can't read " + path);
  return bytes;
}

// The mode's bits for other accounts. A group that has this account's name and no members is its own.
static mode_t strangers(const struct stat& x) {
  static std::mutex asking;
  std::lock_guard lock(asking);
  const group* all = x.st_mode & 070 ? getgrgid(x.st_gid) : nullptr;
  const passwd* own = all ? getpwuid(geteuid()) : nullptr;
  return (own && !*all->gr_mem && !strcmp(all->gr_name, own->pw_name) ? x.st_mode : x.st_mode | x.st_mode >> 3) & 7;
}

// No folder on the way is another account's, or open to others.
void sheltered(const std::filesystem::path& path) {
  namespace fs = std::filesystem;
  struct stat x, top;
  if (path.empty() || getenv("ONE_USER") || stat("/", &top)) return;
  fs::path at, closed;
  const fs::path whole = fs::absolute(path).parent_path();
  std::deque<fs::path> left(whole.begin(), whole.end());
  for (int links = 40; !left.empty();) {
    at = left[0] == ".." ? at.parent_path() : left[0] == "." || left[0].empty() ? at : at / left[0];
    left.pop_front();
    if (lstat(at.c_str(), &x)) return;
    const bool seen = closed.empty() || !(at / "").string().starts_with((closed / "").string());
    if (seen && ((x.st_uid && x.st_uid != geteuid() && x.st_uid != top.st_uid) || (S_ISDIR(x.st_mode) && !(x.st_mode & S_ISVTX) && strangers(x) & 2)))
      fail("other accounts can change " + at.string());
    if (S_ISLNK(x.st_mode)) {
      const fs::path behind = fs::read_symlink(at);
      left.insert(left.begin(), behind.begin(), behind.end());
      at = at.parent_path();
      if (!links--) fail("the way to " + path.string() + " is too long");
    } else if (seen && x.st_uid == geteuid() && !(strangers(x) & 1)) {
      closed = at;
    }
  }
}

const string& mine(const string& path) {
  struct stat x;
  sheltered(path);
  if (path != "/dev/null" && path != "/dev/stdout" && !lstat(path.c_str(), &x) && (!S_ISREG(x.st_mode) || x.st_nlink > 1 || x.st_uid != geteuid()))
    fail(path + " is a link, has a second name or is another account's, so it stays as it is");
  return path;
}

// The same, and one that others may have opened goes first.
Held anew(const string& path) {
  if (struct stat x; !lstat(mine(path).c_str(), &x) && S_ISREG(x.st_mode) && x.st_mode & 077 && unlink(path.c_str())) fail("can't write " + path);
  if (path == "/dev/null" || path == "/dev/stdout") return {path, -1};
  int file = open(path.c_str(), O_WRONLY | O_CREAT | O_EXCL | O_CLOEXEC, 0600);  // whatever the folder's default rights
  if (struct stat x; file < 0 && errno == EEXIST &&
      ((file = open(path.c_str(), O_WRONLY | O_NOFOLLOW | O_NONBLOCK | O_CLOEXEC)) < 0 || fstat(file, &x) || !S_ISREG(x.st_mode) || x.st_mode & 077 || x.st_nlink > 1 || x.st_uid != geteuid()))
    fail("another program took the name " + path);
  const std::string same = "/proc/self/fd/" + std::to_string(file);
  return {file < 0 || access(same.c_str(), W_OK) ? path : same, file};
}

void write_file(const string& path, const string& bytes) {
  sheltered(path);
  std::filesystem::create_directories(std::filesystem::absolute(path).parent_path());
  if (!(std::ofstream(anew(path)) << bytes << std::flush)) fail("can't write " + path);
}

// Without a trace a buffer starts as junk, so that a program which counts on zeros fails.
Buffer& buffer(const Json& name) {
  if (!buffers.count(name.text)) fail("no buffer " + name.text);
  Buffer& b = buffers[name.text];
  if (b.data.empty()) b.data.assign(b.copies() * b.size(), options.count("--trace") ? 0 : 0x5a);
  return b;
}

static std::set<string> written_buffers(const Json& op) {
  static const std::map<string, vector<const char *>> special = {{"commit", {"z", "answers"}},
                                                                 {"given", {"z", "answers"}},
                                                                 {"open", {"pos"}},
                                                                 {"sumcheck", {"r", "coef", "maskw"}},
                                                                 {"gram", {"L"}},
                                                                 {"lanes", {"r", "coef", "maskw", "told"}},
                                                                 {"transpose", {"constant"}},
                                                                 {"evaluate", {"answers"}},
                                                                 {"bitfold", {"maskw"}},
                                                                 {"bitend", {"maskw", "weights"}},
                                                                 {"bitopen", {"weights"}},
                                                                 {"sums", {"held"}},
                                                                 {"handover", {"cells"}}};
  const string& name = op["op"].text;
  std::set<string> names;
  auto add = [&](View v) { names.insert(v.b->name); };
  if (name == "planes" || name == "forward" || name == "trees") std::ranges::for_each(op["out"].items, add);
  else if (op.find("out") && name != "matrix") add(op["out"]);
  if (special.count(name))
    for (auto key : special.at(name))
      if (op.find(key)) add(op[key]);
  if (name == "divide") add(op["rest"]);
  if (name == "sums")
    for (auto& table : op["tables"])
      if (table.find("G")) add(table["G"]);
  if (name == "gram")
    for (auto& claim : op["claims"]) add(claim["z"]);
  if (name == "bitproduct")
    for (auto& table : op["tables"]) add(table["L"]);
  if (name == "gather")
    for (auto& term : op["terms"])
      if (term.find("sums")) add(term["sums"]);
  if (name == "bitfold")
    for (auto& root : op["roots"]) add(root["out"]), add(root["weights"]);
  if (name == "call" && op["name"].text != "fetch" && op["name"].text != "unpack" && op["name"].text != "unpark")
    for (auto& role : op["writes"]) add(op["bufs"][role.text.c_str()]);
  return names;
}

static u64 checksum(const u8* bytes, i64 size) {
  u64 sum = 0;
  for (i64 i = 0; i < size; i += 4) {
    u32 word = 0;
    memcpy(&word, bytes + i, std::min<i64>(4, size - i));
    sum += word * (mix(i / 4) | 1);
  }
  return sum;
}

static string checksums(Buffer& b) {
  string text = b.name;
  for (int card = 0; card < b.copies(); card++) text += std::format(" {:016x}", checksum(b.on<u8>(card), b.size()));
  return text;
}

static void run(const Json& op) {
  const string &name = op["op"].text, s = transcript.s;
  i64 length = transcript.proof.size();
  running = name + (op.find("tag") ? " " + op["tag"].text : "");
  if (!instructions.count(name)) fail("no such instruction");
  if (op.find("prime") && op["prime"].text != drawn_prime.name) fail("not the newest prime");
  work_modulo(op.find("prime") ? drawn_prime.q : P);
  instructions[name](op);
  if (!options.count("--trace")) return;

  static std::ofstream trace(anew(options["--trace"]));
  string start = std::format("{} {} ", line_number, name);
  for (auto& written : written_buffers(op)) trace << start << checksums(buffers[written]) << std::endl;
  if (transcript.s != s) trace << start << "= " << hex(transcript.s) << std::endl;
  if (transcript.proof.size() != length) trace << start << "@ " << transcript.proof.size() << std::endl;
}

static string flat_name(string name) { return std::ranges::replace(name, '/', '_'), name; }

static void dump(const Json& op, const string& proof_path) {
  for (string name : written_buffers(op)) {
    auto& data = buffers[name].data;
    std::ranges::replace(name, '/', '_');
    write_file(std::format("{}.{}.{}", proof_path, line_number, name), {data.begin(), data.end()});
  }
}

// Calls f for every text in an instruction that is a buffer's name.
static void for_buffers(const Json& j, auto f) {
  if (buffers.count(j.text)) f(j.text);
  for (auto& item : j) for_buffers(item, f);
}

// Adds what only the provider knows, in place of keys of the same name.
static void complete(Json& j) {
  if (!j.find("private")) return;
  string file = read_file(options["--weights"] + "/private.json");
  const char* p = file.c_str();
  for (const Json all = Json::parse(p); auto& item : all[j["private"].text.c_str()].items) {
    std::erase_if(j.items, [&](const Json& old) { return old.key == item.key; });
    j.items.push_back(item);
  }
}

int main(int argc, char** argv) {
  if (argc > 1 && argv[1] == string("--version")) return puts(VERSION) < 0;
  umask(077);
  mallopt(M_MMAP_THRESHOLD, 1 << 19);  // Large blocks go back when they are freed.
  std::set_terminate([] {
    try {
      throw;
    } catch (const std::exception& error) {
      fail(error.what());
    }
  });
  const rlimit none{};
  setrlimit(RLIMIT_CORE, &none), std::ofstream("/proc/self/coredump_filter") << 0;
  vector<string> paths;
  options["--keep"] = ".", options["--verifier"] = std::filesystem::path(argv[0]).parent_path() / "../verifier/target/release/verifier";
  for (int i = 1; i < argc; i++) {
    string word = argv[i];
    if (!word.starts_with("--")) paths.push_back(word);
    else options[word] = word == "--test-keys" || word == "--check" || i + 1 == argc ? "" : argv[++i];
  }
  if (paths.size() != 2) fail("usage: prove PROGRAM PROOF [options]; see TRACE.md");
  secret_keys = {{"proof", string(32, 1)}, {"weights", string(32, 2 + std::filesystem::exists(options["--keep"] + "/master"))}, {"master", string(32, 2)}};
  if (!options.count("--test-keys")) {
    for (auto& [name, key] : secret_keys)
      if (getrandom(key.data(), 32, 0) != 32) fail("no randomness");
    if (options.count("--seed"))
      secret_keys["proof"] = H((options["--seed"] == "-" ? (std::ostringstream() << std::cin.rdbuf()).str() : read_file(options["--seed"])) +
                                   (options.count("--requests") ? read_file(options["--requests"]) : ""),
                               NAME);
    if (options.count("--weights-key")) secret_keys["weights"] = read_file(options["--weights-key"], 0, 32);
    if (options.count("--master-key")) secret_keys["master"] = read_file(options["--master-key"], 0, 32);
  }

  options["proof"] = paths[1], options["begun"] = paths[1] + ".begun", options["inputs"] = paths[1] + ".inputs";
  for (auto name : {"proof", "begun", "inputs", "--receipts", "--openings", "--layout", "--trace", "--last-sums"})
    if (struct stat x; options.count(name) && !getenv("PROVE_REPLACES") && !lstat(options[name].c_str(), &x) && S_ISREG(x.st_mode) && x.st_size)
      fail(options[name] + " is there already, so it stays as it is");
  string text = read_file(options["program"] = paths[0]);
  vector<std::pair<i64, Json>> program;
  std::istringstream lines(text);
  for (string line; getline(lines, line);) {
    line_number++;
    const char* p = line.c_str();
    Json j = Json::parse(p);
    if (line_number == 1) {
      header = j;
      const Json* name = j.find("name");
      const string second = options.count("--second") ? options["--second"] : options["--keep"];
      vector<string> keys = {options["--keep"] + "/key", options["--keep"] + "/master/key", second + "/key", second + "/master/key"};
      for (auto option : {"--weights-key", "--master-key"})
        if (options.count(option)) keys.push_back(options[option]);
      for (const string& key : keys)
        if (const string all = std::filesystem::is_regular_file(key) ? read_file(key) : "";
            all.find("marked" + string(66, 0)) + 1 && !(all.find("toy" + string(69, 0)) + 1))
          fail("a real key lies in " + key);
      if (options.count("--test-keys") && !j.flag("toy") && !(name && name->text == "index/setup"))
        fail("the test keys hide nothing, so they serve only toys and indexes");
      for (string name : {"weights", "master"}) secret_keys[name + "2"] = second_key(name).size() ? read_file(second_key(name), 0, 32) : secret_keys[name];
      if (options.count("--test-keys")) secret_keys["weights2"] = string(32, 2 + std::filesystem::exists(second + "/master"));
    } else if (j["op"].text == "buf") {
      Buffer b = {j["name"].text, j["kind"].text, j.num("n", 0), j["kind"].text == "int" ? j["digits"].as<int>() : 0, j.flag("each"), j.nums("bf16")};
      if (b.bf16.size() && !b.exact()) fail(b.name + " has another power than 133");
      if (!buffers.emplace(b.name, b).second) fail(b.name + " is declared twice");
    } else {
      const string& who = j["who"].text;
      if (who == "pv" || who == "p" || (who == "v" && options.count("--check"))) program.emplace_back(line_number, std::move(j));
    }
  }
  if ((options.count("--weights-key") || options.count("--master-key") || options.count("--seed")) && !header.flag("toy"))
    fail("this prover takes no care of secrets, so kept keys serve only toys");
  if (const Json *all = header.find("config")) {
    config = *all;
    if (const Json* padding = config.find("padding"))
      for (auto& padded : padding->items)
        if (padded.find("file") && padded["file"].text.find("..") + 1) fail("no such file");
    complete(config);
  }
  if (const Json *names = config.find("vacant")) {  // MIXED.md, section 2
    auto vacant = [&](const Json& x) { return x.find("tenant") && std::ranges::count(names->items, x["tenant"].text, &Json::text); };
    std::erase_if(program, [&](auto& line) { return vacant(line.second); });
    for (auto& [line, op] : program)
      for (Json& x : op.items)
        if (x.key == "tables" || x.key == "houses") std::erase_if(x.items, [&](const Json& y) { return vacant(y) || x.key == "houses"; });
  }
  std::map<string, i64> last_use;
  for (auto& [line, op] : program) for_buffers(op, [&](const string& name) { last_use[name] = line; });

  if (cards = header.num("cards"); header.num("cards") >> 4 || !std::has_single_bit(u32(cards))) fail("1, 2, 4 or 8 cards");
  for (auto [name, folder] : {std::pair<string, string>{"weights", ""}, {"master", "/master"}}) {
    const string path = options.count("--" + name + "-key") ? options["--" + name + "-key"] : options["--keep"] + folder + "/key";
    if (folder.size() && !std::filesystem::exists(std::filesystem::absolute(path).parent_path())) continue;
    auto plain = [](const string& key) { return !std::filesystem::exists(key) || read_file(key).substr(32, 72) != "keyed streams" + string(59, 0); };
    if (plain(path)) plain_keys.insert(secret_keys[name]);
    if (plain(second_key(name).size() ? second_key(name) : path)) plain_keys.insert(secret_keys[name + "2"]);
  }
  transcript.proof = {header.flag("link"), 0};
  for (auto& [line, op] : program) {
    line_number = line;
    complete(op);
    run(op);
    if (options["--dump"] == to_string(line)) dump(op, paths[1]);
    for_buffers(op, [&](const string& name) {
      if (last_use[name] != line) return;
      if (options["--dump"] == "last" && !buffers[name].data.empty())
        write_file(paths[1] + ".last." + flat_name(name), {buffers[name].data.begin(), buffers[name].data.end()});
      static std::ofstream sums(anew(options["--last-sums"]));
      if (sums && !buffers[name].data.empty()) sums << "0 last " << checksums(buffers[name]) << std::endl;
      buffers[name].data = vector<char>();
      buffers[name].object.reset();
    });
  }
  write_file(paths[1], transcript.proof);
}
