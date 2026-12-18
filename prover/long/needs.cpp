// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What a start needs of the machine. run/long/fit.py finds that without cards, by --dry, and --fit holds the machine to it.
#include <sys/statvfs.h>

#include <cmath>
#include <filesystem>
#include <fstream>
#include <mutex>

#include "care.h"
#include "files.h"
#include "runtime.h"

namespace {

constexpr double GB = 1e9, RESERVE = 150l << 30;  // The watch on pins keeps this free (park.cu).
const std::set<std::string> SHAPING{"ahead", "all-units", "binary-runs", "check", "defer", "heap", "jobs-on-card", "large", "least", "link", "long-roots", "no-fuse", "no-wait", "one-track", "order", "packed", "padding",
                                    "park", "pin", "pool", "queries", "resident", "rest", "rings", "room", "round", "solid", "under"};
const std::set<std::string> ALSO{"batches", "calm", "depth", "fours", "host-heap", "labels", "pairs", "park-rate", "parks", "patience", "piece", "pin-first", "searchers", "squares", "tries"};
Json fit;
std::mutex noting;
std::map<std::string, std::map<i64, i64>> pages;
size_t saved, sized, outside;

double need(const char *key) { return fit[key].real(); }

double stated(const std::string &path, const std::string &word, double missing) {
  std::ifstream file(path);
  for (std::string line; std::getline(file, line);)
    if (line.starts_with(word) && line.size() > word.size() && line.find_first_of("0123456789") != line.npos) return atof(&line[word.size()]);
  return missing;
}

double freeOnHost() {
  const std::string group = "/sys/fs/cgroup/memory.";
  const double allowed = stated(group + "max", "", INFINITY) - stated(group + "current", "", 0) + stated(group + "stat", "file ", 0) - stated(group + "stat", "shmem ", 0);
  return std::min(1024 * stated("/proc/meminfo", "MemAvailable:", INFINITY), allowed);
}

double freeOnDisk(std::filesystem::path path) {
  struct statvfs disk;
  for (path = std::filesystem::absolute(path); statvfs(path.c_str(), &disk); path = path.parent_path()) REQUIRE(path != path.parent_path());
  return double(disk.f_bavail) * disk.f_frsize;
}

size_t taken(size_t arena) {
  size_t free, all;
  CUDA(cudaMemGetInfo(&free, &all));
  return all - free - arena;
}

}  // namespace

void readFit() {
  if (given("ask")) options.try_emplace("fit", "1");
  if (!given("fit")) return;
  const std::string path = options["fit"] == "1" ? options["program"] + ".fit" : options["fit"];
  if (!std::filesystem::exists(path)) failCode = WRONG_CALL, fail("%s is missing; run/long/fit.py makes it", path.c_str());
  fit = Json::parse(*new std::string(File(path).all()));
  for (auto &[name, value] : options)
    if (SHAPING.count(name) && fit["words"][name].text != value) failCode = WRONG_CALL, fail("%s was made for other words than --%s %s; leave these out, or run run/long/fit.py with them", path.c_str(), name.c_str(), value.c_str());
  if (const char *beside = getenv("PROVE_BESIDE"); beside && atof(beside) * GB > need("beside") + need("spare") / 2) failCode = WRONG_CALL, fail("%s leaves other programs less than %s GB; run run/long/fit.py with --beside", path.c_str(), beside);
  const double moreHeap = given("host-heap") && fit["heap"].flag() ? std::max(0., std::stod(options["host-heap"]) - fit["words"]["host-heap"].real(8)) * GB * need("cards") : 0;
  for (const Json &word : fit["words"]) {
    const std::string name(word.key);
    if (!SHAPING.count(name) && !ALSO.count(name)) failCode = WRONG_CALL, fail("%s has a word that isn't on memory or speed", path.c_str());
    options.try_emplace(name, word.text);
  }
  if (given("order")) options["order"] = std::filesystem::path(path).replace_filename(std::filesystem::path(options["order"]).stem().string() + ".order");

  const double weights = given("pin") * need("weights"), pinned = need("pinned") + moreHeap + weights, host = pinned + need("own") + (1.5 * pinned > 1e11) * RESERVE;
  const std::string keep = given("keep") ? options["keep"] : given("index") ? options["index"] : ".";
  printf("this start needs %.0f cards with %.1f GB free on each (%.1f stay spare), and %.0f GB of the host's memory (%.0f pinned for its own work, %.0f for weights)\n",
         need("cards"), need("card") / GB, need("spare") / GB, host / GB, (pinned - weights) / GB, weights / GB);
  printf("it writes %.1f GB in %s, and %.2f GB at most a proof\n", need("saved") / GB, keep.c_str(), need("proof") / GB);
  if (const double free = freeOnHost(); free < host) failCode = NO_ROOM, fail("the host has only %.0f GB of memory to give", free / GB);
  if (const double free = freeOnDisk(keep); free < need("saved")) failCode = NO_ROOM, fail("the disk of %s has only %.1f GB left", keep.c_str(), free / GB);
  if (const double free = freeOnDisk(options["proof"]); free < 3 * need("proof")) failCode = NO_ROOM, fail("the disk of %s has only %.1f GB left", options["proof"].c_str(), free / GB);
  if (given("ask") && given("late")) exit(0);
}

// Half of the spare memory may go.
void checkCards(int gpus) {
  if (!given("fit")) return;
  if (gpus < need("cards")) failCode = NO_ROOM, fail("a start needs more cards than these %d", gpus);
  for (int k = 0; k < gpus && k < need("cards") && !given("late"); k++) {
    size_t free, all;
    CUDA(cudaSetDevice(k)), CUDA(cudaMemGetInfo(&free, &all));
    if (free < need("card") - need("spare") / 2) failCode = NO_ROOM, fail("a card has only %.1f GB free of %.1f", free / GB, all / GB);
  }
  if (given("ask")) exit(0);
  if (fit["plan"].text != program.plan || fit["bytes"].num() != std::ssize(program.text)) failCode = WRONG_CALL, fail("the fit is another program's; run run/long/fit.py again");
}

void placed(const Card &c) {
  if (given("fit") && program.arenaBytes > std::stod(options["room"]) * GB) failCode = NO_ROOM, fail("the buffers find no places in the fit's room; run run/long/fit.py again");
  if (!given("dry")) return;
  std::lock_guard lock(noting);
  sized = std::max(sized, taken(0));
  if (given("memory") && !c.id) std::ofstream(anew(options["dry"])) << "{\"arena\": " << program.arenaBytes << "}\n";
}

size_t neededBeside(const Card &c) { return given("fit") ? (c.batch < 0) * need("later") + need("spare") / 2 : 0; }

void allLoaded(Card &c, size_t free) {
  if (given("fit") && free < need("spare") / 2) failCode = NO_ROOM, fail("a card has only %.2f GB left; run run/long/fit.py again, with --beside %.1f more", free / GB, (need("spare") - free) / GB);
  if (!given("dry")) return;
  {
    std::lock_guard lock(noting);
    outside = std::max(outside, taken(program.arenaBytes));
  }
  c.hostBarrier();
  if (c.id) return;
  i64 weights = 0;
  for (auto &[path, runs] : pages)
    for (i64 done = 0; auto [from, to] : runs) weights += std::max<i64>(to - std::max(from, done), 0), done = std::max(done, to);
  std::ofstream(anew(options["dry"])) << "{\"plan\": \"" << program.plan << "\", \"bytes\": " << program.text.size() << ", \"cards\": " << c.cards << ", \"arena\": " << program.arenaBytes
                                << ", \"sized\": " << sized << ", \"outside\": " << outside << ", \"pinners\": " << pinnerBytes << ", \"weights\": " << weights << ", \"saved\": " << saved
                                << ", \"proof\": " << program.proofBound() << ", \"heap\": " << !heapUsers.empty() << "}\n";
}

void noteRead(const std::string &path, i64 from, i64 to) {
  if (!given("dry")) return;
  std::lock_guard lock(noting);
  i64 &end = pages[std::filesystem::weakly_canonical(path)][from];
  end = std::max(end, to);
}

void noteSaved(size_t bytes) {
  std::lock_guard lock(noting);
  saved += bytes;
}
