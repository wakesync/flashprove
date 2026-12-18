// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Weights are read once. A card keeps a share of each matrix that all cards use, and collects the others in every step.
// Its own experts are packed, if that pays. If they still don't fit, a share of them is parked:
// it waits in host memory, and passes through a few shelves.
#include "held.h"

#include <numeric>

#include "care.h"
#include "packed.cuh"

namespace {

constexpr int PAIRS = 1 << 16, SAMPLE = 16, SHELVES = 3;

__device__ void readUnit(const u8 *from, u32 unit, u64 apart, u16 (&pairs)[16]) {
  const u32 units = (apart + 15) / 16;
  const uint4 *first = (const uint4 *)from + unit + unit / units * units, both[2] = {first[0], first[units]};
  const u8 *bytes = (const u8 *)both;
#pragma unroll
  for (int i = 0; i < 16; i++) pairs[i] = apart == 1 ? bytes[2 * i] | bytes[2 * i + 1] << 8 : bytes[i] | bytes[16 + i] << 8;
}

__global__ void countPairs(const u8 *from, u64 apart, Part part, u32 *counts) {
  const u32 unit = SAMPLE * (blockIdx.x * blockDim.x + threadIdx.x);
  if (unit >= part.units || part.find(unit) < 0) return;
  u16 pairs[16];
  readUnit(from, unit, apart, pairs);
  for (u16 pair : pairs) atomicAdd(counts + pair, 1);
}

// The list takes at most head.others pairs, and all are counted.
__global__ void packPairs(u8 *to, const u8 *from, Head head, Part part, const u16 *numbers, u32 *others) {
  const u32 unit = blockIdx.x * blockDim.x + threadIdx.x, bits = head.bits - 8;
  const i64 at = unit < part.units ? part.find(unit) : -1;
  if (at < 0) return;
  u16 pairs[16];
  alignas(16) u8 lows[16];
  u64 highs = 0;
  readUnit(from, unit, head.apart, pairs);
#pragma unroll
  for (int i = 0; i < 16; i++) {
    const u32 number = numbers[pairs[i]];
    lows[i] = number, highs |= u64((number >> 8) % (1 << bits)) << bits * i;
    if (number >> head.bits) {
      if (const u32 k = atomicAdd(others, 1); k < head.others) ((u64 *)(to + head.list()))[k] = (16ull * unit + i) << 16 | pairs[i];
    }
  }
  ((uint4 *)(to + head.lows()))[at] = *(const uint4 *)lows;
  if (bits == 2) ((u32 *)(to + head.lows() + head.n))[at] = highs;
  else ((u64 *)(to + head.lows() + head.n))[at] = highs;
}

bool stays(const Line &line) { return line.json["args"]["stay"].flag() || line.writes[0]->hollow; }

cudaEvent_t newEvent() {
  cudaEvent_t event;
  CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming));
  return event;
}

struct Held {
  u8 *at, *host;  // the latter if it is parked
  size_t bytes;
  Head head;  // no bits if it isn't packed
  Part part;
};

struct Holder {
  Card &c;
  Pool &pool = c.state<Pool>();
  u32 *counts = (u32 *)pool.take(4 * PAIRS);
  cudaStream_t links, uploads;
  cudaEvent_t vacated = newEvent(), arrived[SHELVES];
  std::vector<Held *> parked;
  u8 *shelves[SHELVES];
  u64 sent = 0, used = 0;
  double share, owed = 0;

  explicit Holder(Card &c) : c(c) {
    alsoWipe(c, counts, pool.end - (u8 *)counts);
    for (cudaStream_t *s : {&links, &uploads}) CUDA(cudaStreamCreateWithFlags(s, cudaStreamNonBlocking));
    for (cudaEvent_t &e : arrived) e = newEvent();
  }

  template <class T> void bring(T *to, const void *from, size_t bytes) {
    CUDA(cudaMemcpyAsync(to, from, bytes, cudaMemcpyDefault, c.stream)), CUDA(cudaStreamSynchronize(c.stream));
  }

  Held shaped(const Buffer &b) {
    Held h{pool.next, nullptr, b.bytes, {b.bytes / 2, u64(b.bf16 ? 1 : b.digits == 2 ? b.n : c.config()["width"].num())}, {u32(b.bytes / 32)}};
    auto [known, rows, columns] = c.attached<Live>(b);
    if (const bool split = !b.bf16 && b.digits == 1; known && split) known = columns.room == h.head.apart && (rows.own * !!rows.count | rows.room) % 2 == 0, rows.own /= 2, rows.room /= 2;
    if (known && (columns.own * !!rows.count | columns.room) % 128 == 0) h.part = {h.part.units, columns.own / 16, columns.room / 16, rows}, h.head.n = (u64)rows.size() * columns.own;
    return h;
  }

  // Unless told otherwise, nothing is parked if that leaves a tenth of the pool to the texts, and else enough to leave them a third.
  void findShare(const Steps &steps) {
    double own = 1, room = pool.left();
    for (auto &[line, step] : steps) {
      if (line->op != "call await" || stays(*line)) continue;
      if (const Block &b = *line->writes[0]; b.each) own += shaped(b).head.n * (b.bf16 ? 1.5 : 1.3);
      else room -= b.bytes / c.cards;
    }
    share = given("parked") ? std::stod(options["parked"]) : room - own > pool.left() / 10 ? 0 : 1 - (room - pool.left() / 3) / own;
  }

  Held pack(const Buffer &b, const u8 *from) {
    Held plain{pool.next, nullptr, b.bytes}, h = shaped(b);
    const u64 apart = h.head.apart;
    if (b.digits > 2 || b.bytes % (2 * apart) || h.head.n % 128 || (apart > 1 && apart % 16)) return plain;

    std::vector<u32> count(PAIRS);
    std::vector<u16> book(PAIRS), numbers(PAIRS);
    CUDA(cudaMemsetAsync(counts, 0, 4 * PAIRS, c.stream));
    countPairs<<<ceilDiv(h.part.units, 256 * SAMPLE), 256, 0, c.stream>>>(from, apart, h.part, counts);
    bring(count.data(), counts, 4 * PAIRS);
    std::iota(book.begin(), book.end(), 0);
    std::ranges::stable_sort(book, std::greater(), [&](u16 pair) { return count[pair]; });
    for (int i = 0; i < PAIRS; i++) numbers[book[i]] = i;
    auto size = [&](int bits) { return std::accumulate(book.begin() + (1 << bits), book.end(), h.head.n * bits / 8, [&](u64 sum, u16 pair) { return sum + 8 * SAMPLE * count[pair]; }); };
    h.head.bits = size(10) < size(12) ? 10 : 12;
    if (h.head.list() >= b.bytes) return plain;
    h.head.others = (b.bytes - h.head.list()) / 8;
    u32 *others = counts + PAIRS / 2, found;
    c.upload((u16 *)counts, numbers), book.resize(1 << h.head.bits), c.upload((u16 *)(h.at + Head::BYTES), book);
    CUDA(cudaMemsetAsync(others, 0, 4, c.stream));
    packPairs<<<ceilDiv(h.part.units, 256), 256, 0, c.stream>>>(h.at, from, h.head, h.part, (u16 *)counts, others);
    bring(&found, others, 4);
    if (found > h.head.others) return plain;
    h.head.others = found, h.bytes = h.head.list() + 8 * found;
    return h;
  }

  void sendNext() {
    const Held *h = parked[sent % parked.size()];
    CUDA(cudaEventRecord(vacated, c.stream)), CUDA(cudaStreamWaitEvent(uploads, vacated));
    CUDA(cudaMemcpyAsync(shelves[sent % SHELVES], h->host, h->bytes, cudaMemcpyHostToDevice, uploads));
    CUDA(cudaEventRecord(arrived[sent++ % SHELVES], uploads));
  }

  Step own(const Buffer &b, u8 *to) {
    if (pool.left() < b.bytes) fail("the weights don't fit; raise --parked");
    Held *h = new Held(pack(b, to));
    if (!h->head.bits) bring(h->at, to, h->bytes);
    if ((owed += h->bytes * share) < h->bytes) pool.take(h->bytes);
    else owed -= h->bytes, parked.push_back(h), CUDA(cudaMallocHost(&h->host, h->bytes)), wipeOnHost(c, h->host, h->bytes), bring(h->host, h->at, h->bytes);
    return [=, this] {
      const u8 *from = h->host ? shelves[used % SHELVES] : h->at;
      if (h->host) CUDA(cudaStreamWaitEvent(c.stream, arrived[used++ % SHELVES]));
      if (h->head.bits) unpack(c, to, from, h->head, h->part);
      else CUDA(cudaMemcpyAsync(to, from, h->bytes, cudaMemcpyDefault, c.stream));
      if (h->host) sendNext();
      c.barrier();  // Cards lend each other experts.
    };
  }

  // The steps that start the copies and that wait for them.
  std::pair<Step, Step> shared(const Buffer &b, u8 *to) {
    static u8 *shares[MAX_CARDS];
    const size_t share = roundUp(ceilDiv(b.bytes, c.cards), 256);
    auto bytes = [=, all = b.bytes](int k) { return std::min(share * (k + 1), all) - std::min(share * k, all); };
    bring(shares[c.id] = pool.take(share), to + share * c.id, bytes(c.id));
    c.hostBarrier();
    const cudaEvent_t done = newEvent();
    Step start = [=, this, from = std::to_array(shares)] {
      CUDA(cudaEventRecord(vacated, c.stream)), CUDA(cudaStreamWaitEvent(links, vacated));
      for (int i = 0, k = c.id; i < c.cards; i++, k = (k + 1) % c.cards) CUDA(cudaMemcpyAsync(to + share * k, from[k], bytes(k), cudaMemcpyDefault, links));
      CUDA(cudaEventRecord(done, links));
    };
    return {start, [=, this] { CUDA(cudaStreamWaitEvent(c.stream, done)); }};
  }
};

}  // namespace

Pool::Pool() {
  size_t free, total;
  CUDA(cudaMemGetInfo(&free, &total));
  const size_t bytes = given("pool") ? std::stod(options["pool"]) * 1e9 : free - std::min<size_t>(free, 6e8);
  CUDA(cudaMalloc(&next, bytes));
  end = next + bytes;
}

u8 *Pool::take(size_t bytes) {
  if ((bytes = roundUp(bytes, 256)) > left()) fail("the card's memory is full; raise --parked");
  return std::exchange(next, next + bytes);
}

Steps holdWeights(Card &c, const Steps &steps) {
  Holder &holder = *new Holder(c);
  holder.findShare(steps);
  Steps later;
  std::map<const Block *, size_t> starts;
  c.hostBarrier();
  for (auto &[line, step] : steps) {
    const bool fetches = line->op == "call fetch";
    if (!fetches && line->op != "call await") {
      if (line->op != "care") later.emplace_back(line, step);
      continue;
    }
    currentLine = line, step();
    if (stays(*line)) continue;
    const Block *b = line->writes[0];
    u8 *at = c.at<u8>(line->json["bufs"]["out"]);
    if (fetches) {
      starts[b] = later.size(), later.emplace_back(line, [] {});
      continue;
    }
    // No kernel waits for another card from here to the next barrier, so memory may be pinned.
    CUDA(cudaStreamSynchronize(c.stream)), c.hostBarrier();
    later.emplace_back(line, nullptr);
    if (b->each) later.back().second = holder.own(*b, at);
    else std::tie(later[starts[b]].second, later.back().second) = holder.shared(*b, at);
    c.hostBarrier();
  }
  currentLine = nullptr;
  size_t largest = 0, total = 0;
  for (const Held *h : holder.parked) largest = std::max(largest, h->bytes), total += h->bytes;
  for (u8 *&shelf : holder.shelves) shelf = holder.pool.take(largest);
  for (int i = 0; i < SHELVES && total; i++) holder.sendNext();
  if (!c.id) SAY("%.2f GB of a card's weights are parked, and %.2f GB are left for texts\n", total / 1e9, holder.pool.left() / 1e9);
  return later;
}
