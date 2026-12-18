// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Keys, their counts, and what is wiped on the host (spec/MACHINE.md, sections 5 and 9).
#pragma once
#include "machine.h"

// Further exit codes. Set failCode ahead of fail().
constexpr int WRONG_CALL = 2, NO_ROOM = 10, TAILS_ARE_USED = 11, KEY_IN_DOUBT = 12, NOT_WIPED = 13, DRAWS_DIFFER = 14, STOPPED = 15;
inline thread_local int failCode = 1;

// Test options and figures that follow the model: for toys, runs without kept keys and test builds.
bool doorsOpen();
bool talks();
bool isToy(), testBuild(), marksKeys(), refusesMarked();  // A test build leaves real, marked keys alone.
#define SAY(...) (Waiting{}, (void)printf(__VA_ARGS__))  // A wipe doesn't wait for the reader.
#define TELL(...) (talks() ? SAY(__VA_ARGS__) : (void)0)

// A line of --batches.
struct Order {
  Digest seed;
  bool trial = false;
  int batch = -1;
  std::shared_ptr<const Octets> requests;
};
const Order &order();  // of this batch
std::shared_ptr<const Octets> requestsOf(const Card &c);  // read once, also for a pass ahead
Octets keyMaterial(const Card &c, const Order &order, const Digest &weights, const Digest &second, const Digest &requests);

// ledger.cpp
std::string keyPath(std::string_view name);  // empty if that key has no file
Digest openKey(const std::string &path, const Digest &fresh);
bool saysKeyed(const std::string &path), holdsRealKey(const std::string &folder);
i64 booked(const std::string &path, const Octets &name);
void book(const std::string &path, const Octets &record, i64 more, i64 most, const std::string &stack);

// secrets.cpp. "idle" also wipes it whenever no batch waits.
void wipeOnHost(int card, std::function<void()> wipe, bool idle = true);
void wipeOnHost(const Card &c, void *bytes, size_t size, bool idle = true);
void *roomInParts(const Card &c, size_t bytes, size_t part);  // a hostRoom for kernels alone, since no copy may cross parts; wiped at the end
void wipeRoom(const Card &c, char *room, size_t size, bool idle);  // a large one, which only batches fill
// The values of rows that have a tail alone, which no check of the verifier reads. They are computed again with the second draw.
struct EmptyRows {
  const Buffer *tail = nullptr;
  i64 start, byCard, tails;
  bool woven;
  std::vector<i64> rows;
};
void shownOfEmpty(Card &c, const EmptyRows &empty, std::vector<Fe> points, std::function<const u8 *(i64 point, i64 row)> place, i64 skip = 0);
inline bool spilled[MAX_CARDS];  // into the host's heap, since it was wiped
void wipeAtExit();
void wipeAllocated(int device);
inline thread_local size_t managedBytes;  // These take room once they are touched.
bool cardIsShared();  // the current one, with another program's 2 GiB or more beyond PROVE_BESIDE
void guardProcess();  // first of all
void watchSignals();
void lockInMemory(const void *bytes, size_t size);

// main.cpp. A thread that may write to the cards says so, and stops here after a failure.
bool mayLaunch(bool now);  // returns what held before
// Around a wait for another thread, which may never end after a failure.
struct Waiting {
  bool before = mayLaunch(false);
  ~Waiting() { mayLaunch(before); }
};

// requests.cpp
void forgetRequests(const Card &c);

// health.cu
int testCards(int gpus, double gigabytes);
