// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The key files. Behind a key stand records of 72 bytes: the form of its streams, "marked", "toy" (also from a test build), and for each stack a name, a root and a count.
// A marked key has a second file on another disk, its mark, with the key file's inode and change time and the same records.
// A copy of the key file, or an older state put back, doesn't fit the mark.
//
#include <sys/stat.h>

#include <filesystem>

#include "care.h"
#include "files.h"
#include "runtime.h"

namespace {

constexpr size_t KEY = sizeof(Digest), RECORD = 72, COUNT_AT = 64;
const Octets KEYED = Octets("keyed streams") + Octets(59, 0), MARKED = Octets("marked") + Octets(66, 0), TOY = Octets("toy") + Octets(69, 0);
using Place = std::array<u64, 3>;

[[noreturn]] void doubt(const char *why) {
  failCode = KEY_IN_DOUBT;
  fail("a key file is in doubt: %s", why);
}

size_t find(const Octets &records, std::string_view name) {
  size_t at = 0;
  while (at < records.size() && records.compare(at, name.size(), name)) at += RECORD;
  return std::min(at, records.size());
}

i64 &countAt(Octets &records, size_t at) { return *(i64 *)&records[at + COUNT_AT]; }

std::string markOf(const Octets &key) {
  const char *state = getenv("XDG_STATE_HOME"), *home = getenv("HOME");
  if (!given("mark") && !home) doubt("it needs --mark");
  return (given("mark") ? options["mark"] : (state && *state ? state : home + std::string("/.local/state")) + "/proved-inference") + "/" +
         hex(tagged(key.substr(0, KEY), TAG_NAME)) + ".key";
}

Place placeOf(const std::string &path) {
  struct stat s;
  if (stat(path.c_str(), &s)) doubt("it is gone");
  return {s.st_ino, (u64)s.st_ctim.tv_sec, (u64)s.st_ctim.tv_nsec};
}

void put(const File &file, i64 at, const Octets &bytes) { file.seek(at), file.write(bytes.data(), bytes.size()), file.syncAll(); }

// Both files, locked. The records have the larger counts.
struct Ledger {
  std::string path;
  File key;
  std::unique_ptr<File> mark;
  Octets records;

  explicit Ledger(const std::string &path) : path(path), key(path, O_RDWR) {
    sheltered(path + "/*");
    mine(std::filesystem::canonical(path));
    key.lock();
    const Octets all = key.all();
    if (all.size() < KEY || (all.size() - KEY) % RECORD) doubt("its length is wrong");
    records = all.substr(KEY);
    if (find(records, MARKED) == records.size()) return;
    if (refusesMarked()) fail("a test build takes no marked key");
    if (!std::filesystem::exists(markOf(all))) doubt("its mark is missing");
    for (const std::filesystem::path at = markOf(all); auto &x : {at, at.parent_path()})
      if (struct stat s; stat(x.c_str(), &s) || s.st_uid != geteuid() || (getenv("ONE_USER") ? s.st_mode : strangers(s)) & 2) doubt("others can change its mark");
    failCode = KEY_IN_DOUBT, sheltered(markOf(all) + "/*"), failCode = 1;
    mark = std::make_unique<File>(markOf(all), O_RDWR);
    mark->lock();
    Octets other = mark->all();
    Place place;
    if (other.size() < sizeof place || (other.size() - sizeof place) % RECORD) doubt("its mark's length is wrong");
    other.copy((char *)&place, sizeof place), other.erase(0, sizeof place);
    if (place != Place{} && place != placeOf(path)) doubt("it was copied, moved, changed or put back");
    for (size_t from = 0; from < other.size(); from += RECORD) {
      const size_t at = find(records, std::string_view(other).substr(from, KEY));
      if (at == records.size()) records += other.substr(from, RECORD);
      if (records.compare(at, COUNT_AT, other, from, COUNT_AT)) doubt("its mark has another root");
      countAt(records, at) = std::max(countAt(records, at), countAt(other, from));
    }
    if (place == Place{}) save();
  }

  void save() const {
    if (mark) put(*mark, 0, octets(Place{}) + records);
    put(key, KEY, records);
    if (mark) put(*mark, 0, octets(placeOf(path)));
  }
};

void makeKey(const std::string &path, const Digest &fresh) {
  const bool marked = marksKeys();
  const Octets records = KEYED + (marked ? MARKED : "") + (isToy() || testBuild() ? TOY : "");
  const std::filesystem::path mark = marked ? markOf(octets(fresh)) : "";
  if (marked) makeFolder(mark.parent_path()), mine(mark);
  put(File(path, O_WRONLY | O_CREAT | O_EXCL), 0, octets(fresh) + records);
  if (marked) put(File(mark, O_WRONLY | O_CREAT | O_EXCL), 0, octets(placeOf(path)) + records);
}

}  // namespace

std::string keyPath(std::string_view name) {
  const char *keep = name.ends_with('2') && given("second") ? "second" : "keep";
  if (given("test-keys") || !given(keep)) return "";
  return options[keep] + (name.starts_with("master") ? "/master/key" : "/key");
}

Digest openKey(const std::string &path, const Digest &fresh) {
  if (!std::filesystem::exists(path)) {
    if (!doorsOpen() && !std::ranges::count(program.lines, "save", &Line::op)) doubt("it is gone");
    makeKey(path, fresh);
  }
  const Ledger ledger(path);
  Digest key;
  ledger.key.read(&key, KEY, 0);
  const bool toy = find(ledger.records, TOY) < ledger.records.size();
  if (doorsOpen() && ledger.mark && !toy) doubt("it wasn't made for a toy");
  if (doorsOpen()) return key;
  if (toy && marksKeys() && !isToy()) doubt("it was made for a toy, or by a test build");
  struct stat s;
  if (stat(path.c_str(), &s) || !S_ISREG(s.st_mode) || s.st_uid != geteuid() || s.st_mode & 077 || s.st_nlink != 1)
    doubt("it must be a file with one name, for its owner alone");
  if (!memcmp(&key, (char *)&key + 1, KEY - 1)) doubt("its bytes are all equal");
  if (!ledger.records.starts_with(KEYED)) doubt("its streams aren't keyed");
  return key;
}

bool holdsRealKey(const std::string &folder) {
  if (!std::filesystem::exists(folder + "/key")) return false;
  const Octets all = File(folder + "/key").all(), records = all.substr(std::min(KEY, all.size()));
  return find(records, MARKED) < records.size() && find(records, TOY) == records.size();
}

bool saysKeyed(const std::string &path) {
  if (!std::filesystem::exists(path)) return true;
  Octets all = File(path).all();
  return all.substr(std::min(KEY, all.size())).starts_with(KEYED);
}

i64 booked(const std::string &path, const Octets &name) {
  Ledger ledger(path);
  const size_t at = find(ledger.records, name);
  return at < ledger.records.size() ? countAt(ledger.records, at) : 0;
}

void book(const std::string &path, const Octets &record, i64 more, i64 most, const std::string &stack) {
  Ledger ledger(path);
  const size_t at = find(ledger.records, std::string_view(record).substr(0, KEY));
  if (at == ledger.records.size()) ledger.records += record + Octets(8, 0);
  if (ledger.records.compare(at, COUNT_AT, record)) fail("the tails of %s already hide other weights; start from an empty folder", stack.c_str());
  if (i64 &count = countAt(ledger.records, at); count >> 62 || (count += more) > most) failCode = TAILS_ARE_USED, fail("the tails of %s are used up; see plan/link.py", stack.c_str());
  ledger.save();
}
