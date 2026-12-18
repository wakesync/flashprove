// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What the runtime's own files share. Instructions need only machine.h.
#pragma once
#include <immintrin.h>

#include <atomic>
#include <climits>
#include <deque>
#include <set>
#include <span>
#include <unordered_map>

#include "machine.h"

// A stretch of a card's memory, needed from one instruction to another.
struct Block : Buffer {
  int first = -1, last = -1;
  const struct Line *lastUse = nullptr;
  int writers = 0;
  bool room = false;  // if those that read it also write it
  i64 whole = 0;  // its n in the program; n itself leaves out a tail of zeros
  i64 unit = 0;
  bool hollow = false;  // see hollow.cpp
  std::vector<i64> numbers;  // the hint "units"
  std::string unitKey;
  enum { Now, Ahead, Once } upload = Now;  // in its own batch, in the batch before, or in the first for all
  double urgency = 0;      // how early it is placed
  Block *fixed = nullptr;  // a constant that nothing overwrites: the first equal one, which is filled at load
  std::vector<std::pair<int, size_t>> moves;  // before that instruction it goes to that offset
  std::set<std::pair<int, int>> still;        // between these an upload or another track may use it
  std::set<std::pair<int, int>> filled;       // between these its repeats are written (padding.h)

  size_t offsetAt(int index) const {
    size_t at = offset;
    for (auto [from, to] : moves) at = from <= index ? to : at;
    return at;
  }
};

// A buffer's wait in host memory, at this offset there. Before these lines its copy starts, its place is given up,
// the copy back starts, and it is needed.
struct Stay : Block {
  Block *buffer;
  int sent, freed, called, back;
  Stay *copy;  // whose bytes on the host it uses: its own, or those of an earlier stay
};

// An instruction that the prover runs.
struct Line {
  Json json;
  int number;      // in the file
  std::string op;  // or "call NAME"
  std::vector<Block *> uses, writes, moved;
  std::vector<Stay *> sent, freed, called, back;  // just before it
  Block scratch{};
  std::vector<Block> apart;
  Line *aside = nullptr;  // the line that put it on another track
  bool awaited = false, again = false;  // a park or unpark: an await ends it; its key is next unparked
  double hostTime = 0;    // on the first card's thread, in the latest batch without a profile

  Block &ownScratch() { return aside ? aside->scratch : scratch; }
};

struct Program {
  std::string text, plan;
  Json header;
  const Json *config;
  int cards;
  std::deque<Block> buffers;
  std::unordered_map<std::string_view, Block *> names;
  std::vector<Line> lines;
  std::deque<Stay> stays;
  size_t arenaBytes, parkedBytes = 0, parkOver = 0;  // the last is the limit of --park or --rest, if it holds
  int aheadFrom = -1;  // the instruction before which the next batch's first uploads begin
  int opening = 0, opened = 0, passFrom = -1;  // With --ahead, lines opening to opened - 1 run in the batch before, ahead of that one.

  void read(const std::string &path);
  void dropZeros();
  void usePacked();
  void findUses();
  void planMemory(bool explain);
  size_t proofBound() const;
  Octets optionBytes() const { return {header["link"].flag(), 0}; }
};

// The start of every card's memory.
struct Control {
  u64 arrived[TRACKS][MAX_CARDS], barriers[TRACKS];
  unsigned long long checksum, found;
  u32 nonce, blocks;
};
constexpr size_t CONTROL_BYTES = 1024;

extern Program &program;
extern std::map<std::string, std::string> options;
extern thread_local Line *currentLine;
bool endsAwaits();  // A run of them shares the barrier of its last line.
inline size_t offsetOf(const Buffer *b) {
  auto *block = static_cast<const Block *>(b);
  return block->moves.empty() ? b->offset : block->offsetAt(currentLine->scratch.first);
}
inline bool given(const char *option) { return options.count(option); }
inline int trackOf(const Json &j) { return given("trace") || given("dump") || given("one-track") ? 0 : (u64)j["track"].num() % TRACKS; }
double now();
inline double patience() {
  static const double times = given("patience") ? std::clamp(std::stod(options["patience"]), 1., 30.) : 1;
  return times;
}

// Ends the run if another thread or a kernel has failed, or if a wait that began then has lasted too long.
void checkHealth(Card &c, double since);

template <class Done> void spinUntil(Card &c, Done done) {
  double since = 0;
  for (u32 spins = 1; !done(); spins++) {
    _mm_pause();
    if (spins % (1 << 22) == 0) checkHealth(c, since ? since : since = now());
  }
}

// fuse.cu
using Steps = std::vector<std::pair<Line *, Step>>;
Steps fuse(Card &c, const Steps &steps);
bool onlyLaunches(const Line &line);

// cpus.cpp
void dealCpus(const std::vector<int> &devices);
void pinDriver(int card);
void pinToSpareCpus();
void startSearchers();
u64 searchOnHost(const Digest &s, int bits);

// transcript.cu
void openTranscript(Card &c);
void restartTranscript(Card &c);
std::string_view proofSoFar();
size_t finalBytes();  // for any thread: how many of these the cards have written, but for kept commitments' openings
void rewindProof(size_t length);  // the bytes after it stay, to be read again

// main.cpp
void checkDeadline();

// rooms.cpp
struct Pinning {  // While one exists, less than 0.5 GB a second for 30 s ends the program, and so does a host with under 150 GiB left.
  const bool timed;  // else only the latter holds
  explicit Pinning(bool timed = true);
  ~Pinning();
  static void did(size_t bytes);
  static void await();  // until none is left
  static inline std::atomic<bool> unwanted;
};
void watchLoad(int cards, const std::atomic<bool> &over);
void *reserveRoom(size_t bytes);
void *pinRoom(const Card &c, void *p, size_t bytes, size_t part = 0);
char *pinnedRoom(const Card &c, size_t bytes, size_t part = 0);
void awaitRooms();
void releaseRooms(bool failed);
// kept.cu
Octets statementOf(const Card &c, const std::string &stack);  // what a batch's first state takes from it

// main.cpp
Step prepareOp(Card &c, const std::string &op, const Json &j);

inline void (*runInstead)(Card &c, const Steps &steps);  // Only the writer sets it.

// program.cpp
void forBuffers(const Json &line, const std::function<void(const Json &name, Block *b, bool written)> &visit);

// padding.cu
std::vector<Step> fillRepeats(Card &c, const Line &line, Step *step = nullptr);  // may replace the line's step; these go ahead of it

// hollow.cpp
size_t placeHollow();  // behind the arena; returns the addresses that they take
void mapHollow(int device, char *arena, const std::set<int> &readers);
void clearHollow(char *arena, bool unmap);
inline size_t hollowBytes, hollowAddresses;
inline int lastWoken;  // a batch
extern bool pinsAreReal;

// postpone.cpp
Step postpone(Card &c, const Line &line, Step &step);  // may replace the line's step, and return one to follow it
Step takePostponed();                                  // the rest of this batch's check, for when its proof is complete

// thin.cpp
void wantInputs(std::span<Fe> room);  // while loading
void followProof(Card &c);            // once the layout, or a one-time proof's index, is written
void awaitInputs(Card &c);
Step thinCheck(Card &c);  // for when this batch's proof is complete

// rest.cpp
Step carry(Card &c, const Stay *stay, bool down, char *to, const char *from, size_t bytes);  // starts behind the main track's work so far
Step awaitCarried(Card &c, const Stay *stay);
void tellCarried(Card &c);

// secrets.cpp
void keepSecrets();                            // to the program's end
Step careAfter(Card &c, const Line &line);     // while loading; the steps bring what was drawn to the host
Step careAtEnd(Card &c);
void careBefore(Card &c);                      // a batch
void drawAgain(Card &c);                       // starts the comparison,
Step drawnAgain(const Card &c);                // and this waits for all cards'
bool keyed(std::string_view key);  // Test keys, and keys without the record, have plain streams.
bool wipes();
void wipe(Card &c, bool waits);
void wipeUnused(Card &c);  // from the handover on

// spare.cpp
void spare(Card &c, Line &line, Step &step);  // may replace the line's step

// prime.cu
u128 drawnPrime();

// testing.cu
Step traced(Card &c, Line &line, Step step);
void traceAll(Card &c);
Step replayed(Card &c, Line &line);

// profile.cpp
void startProfile();
void endProfile(const std::string &path);

inline std::atomic<size_t> matrixBytes;  // what fixed matrices keep on each card; known after the sizing pass
inline std::atomic<size_t> pinnerBytes;  // what --pin takes on each card; known after the sizing pass
#ifdef LONG

#include "long/long.h"
#endif
