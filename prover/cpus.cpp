// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The host's CPUs: which thread runs where, and the search for short proofs of work.
#include <sched.h>
#include <unistd.h>

#include <fstream>
#include <set>
#include <span>
#include <thread>

#include "runtime.h"

namespace {

using Cpus = std::set<int>;
auto &cores = *new std::vector<Cpus>[1][MAX_CARDS];  // a card's driver takes the first, then come its searchers, then helpers; it outlives the exit
int searchers;

// Reads a list such as "0-47,96-143".
Cpus readCpus(const std::string &path) {
  Cpus cpus;
  std::ifstream file(path);
  for (int from, to; file >> from; file.get()) {
    if (to = from; file.peek() == '-') file.get(), file >> to;
    while (from <= to) cpus.insert(from++);
  }
  return cpus;
}

void pin(int card, size_t from, size_t to, int cards = 1) {
  cpu_set_t set;
  CPU_ZERO(&set);
  for (auto &own : std::span(cores + card, cards))
    for (size_t i = from; i < std::min(to, own.size()); i++)
      for (int cpu : own[i]) CPU_SET(cpu, &set);
  if (CPU_COUNT(&set)) sched_setaffinity(0, sizeof set, &set);
}

// Four hashes side by side.
struct Four {
  __m256i x;
  Four(u64 a = 0) : x(_mm256_set1_epi64x(a)) {}
  Four(__m256i x) : x(x) {}
  Four operator+(Four b) const { return _mm256_add_epi64(x, b.x); }
  Four operator^(Four b) const { return x ^ b.x; }
};

#include "../third_party/blake2/rotate.h"

// Bit i says whether nonce + i passes.
__attribute__((flatten)) int tryFour(const Digest &s, u64 nonce, u64 mask) {
  const Four m[16] = {s.w[0], s.w[1], s.w[2], s.w[3], Four(nonce) + _mm256_setr_epi64x(0, 1, 2, 3), TAG_WORK};
  Four h[8] = {BLAKE2B_INIT};
  blake::blake2b_compress<Four>(h, m, 41, (u64)-1);
  return _mm256_movemask_pd((__m256d)_mm256_cmpeq_epi64(h[0].x & Four(mask).x, Four().x));
}

// "best" holds the search's number over the complement of the least nonce found, so it only ever grows.
struct alignas(64) {
  Digest s;
  u64 mask;
  std::atomic<u64> best;
} search;
struct alignas(64) {
  std::atomic<u32> number;
} finished[256];

// Tries one thread's share of the nonces, until the rest can't be the least.
void searchShare(u64 number, int share) {
  const Digest s = search.s;
  const u64 mask = search.mask;
  for (u32 nonce = 4 * share; (number << 32 | ~nonce) > search.best; nonce += 4 * (searchers + 1))
    if (int passed = tryFour(s, nonce, mask)) {
      u64 found = number << 32 | ~(nonce + __builtin_ctz(passed));
      for (u64 old = search.best; old < found && !search.best.compare_exchange_weak(old, found);) {}
    }
}

void searcher(int share) {
  pin((share - 1) % program.cards, 1 + (share - 1) / program.cards, 2 + (share - 1) / program.cards);
  for (u32 number = 0;;) {
    for (u64 spins = 0; search.best >> 32 == number; spins++) spins < 1 << 25 ? _mm_pause() : (void)usleep(100);
    number = search.best >> 32;
    searchShare(number, share);
    finished[share].number.store(number, std::memory_order_release);
  }
}

}  // namespace

u64 searchOnHost(const Digest &s, int bits) {
  u64 number = (search.best >> 32) + 1;
  search.s = s, search.mask = (1ull << bits) - 1;
  search.best.store(number << 32 | ~(512u << bits), std::memory_order_release);
  searchShare(number, 0);
  // Don't wait for a thread that has lost its CPU.
  u64 deadline = __rdtsc() + 8000;
  for (int share = 1; share <= searchers; share++) {
    while (finished[share].number != number && __rdtsc() < deadline) {}
    if (finished[share].number != number) searchShare(number, share);
  }
  return ~(u32)search.best;
}

void startSearchers() {
  std::string spare;
  for (auto &own : cores)
    for (size_t i = 1 + ceilDiv(searchers, program.cards); i < own.size(); i++)
      for (int cpu : own[i]) spare += "," + std::to_string(cpu);
  if (!spare.empty()) printf("spare CPUs: %s\n", &spare[1]);
  for (int share = 1; share <= searchers; share++) std::thread(searcher, share).detach();
}

// Deals out the cores to the cards near them.
void dealCpus(const std::vector<int> &devices) {
  cpu_set_t allowed;
  sched_getaffinity(0, sizeof allowed, &allowed);
  int gpus = std::ranges::max(devices) + 1;
  searchers = std::min(6 * gpus, CPU_COUNT(&allowed) / 3);
  if (gpus == program.cards) {
    Cpus near[MAX_CARDS];
    for (int k = 0; k < gpus; k++) {
      char bus[32] = {};
      CUDA(cudaDeviceGetPCIBusId(bus, sizeof bus, devices[k]));
      for (char &letter : bus) letter = tolower(letter);
      near[k] = readCpus("/sys/bus/pci/devices/" + std::string(bus) + "/local_cpulist");
    }
    for (int cpu = 0; cpu < CPU_SETSIZE; cpu++) {
      if (!CPU_ISSET(cpu, &allowed)) continue;
      Cpus core = {cpu};
      for (int twin : readCpus("/sys/devices/system/cpu/cpu" + std::to_string(cpu) + "/topology/thread_siblings_list"))
        if (CPU_ISSET(twin, &allowed)) core.insert(twin), CPU_CLR(twin, &allowed);
      auto claim = [&](int k) { return std::pair(!near[k].count(cpu), cores[k].size()); };
      cores[std::ranges::min(devices, {}, claim)].push_back(core);
    }
    searchers = gpus * std::clamp<int>(std::ranges::min(std::span(cores, gpus), {}, &std::vector<Cpus>::size).size() - 4, 0, 6);
  }
  if (given("searchers")) searchers = std::clamp(std::stoi(options["searchers"]), 0, 255);
}

void pinDriver(int card) { pin(card, 0, 1); }
void pinToSpareCpus() { pin(0, 1 + ceilDiv(searchers, program.cards), SIZE_MAX, MAX_CARDS); }
void Card::pinHelper() const { pin(id, 1 + ceilDiv(searchers, cards), SIZE_MAX); }
