// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls "park" and "unpark" (LONG.md section 1). The copies run on a stream of their own, in the program's order.
//
#include <condition_variable>
#include <deque>
#include <fstream>
#include <mutex>
#include <thread>
#include <ranges>
#include <utility>

#include "care.h"
#include "runtime.h"

namespace {

// Pinned memory, in blocks of two sizes. They are dealt out while loading, and used again after a key's last unpark.
struct Garage {
  static constexpr size_t SIZES[2] = {1 << 20, 16 << 20}, SLAB = 64;
  struct Room {
    bool large;
    std::vector<u8 *> blocks;
  };
  std::map<std::string_view, Room> taken;
  std::vector<u8 *> vacant[2];
  std::vector<u8 *> all[2];  // The sizing pass makes them, and the next one deals them out again.
  size_t dealt[2] = {}, pinnedUpTo[2] = {};
  std::jthread pinner;
  cudaStream_t stream;

  Garage() { CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking)); }

  void leave(std::string_view key) {
    if (!taken.count(key)) return;
    const Room room = taken.extract(key).mapped();
    vacant[room.large].insert(vacant[room.large].end(), room.blocks.begin(), room.blocks.end());
  }

  // No row lies in two blocks.
  const Room &take(std::string_view key, size_t bytes, size_t row) {
    leave(key);
    Room &room = taken[key] = {bytes > SIZES[1] / 2};
    const size_t size = SIZES[room.large];
    std::vector<u8 *> &blocks = all[room.large], &free = vacant[room.large];
    for (size_t n = ceilDiv(bytes, size / row * row); n--; free.pop_back()) {
      if (size_t &next = dealt[room.large]; free.empty()) {
        if (next == blocks.size()) blocks.push_back(next % SLAB && next > pinnedUpTo[room.large] ? blocks.back() + size : (u8 *)reserveRoom(SLAB * size));
        free.push_back(blocks[next++]);
      }
      room.blocks.push_back(free.back());
    }
    return room;
  }
};

// A token's row, and the start of it that goes to the host. The rest is padding, which repeats the last "period" bytes of that.
struct Shape {
  i64 rows = 1, row, kept, period = 0;

  Shape() = default;
  Shape(Card &c, const Buffer &b, i64 tokens) : row(b.bytes), kept(b.bytes) {
    const std::string stem = b.name.substr(0, b.name.rfind('.'));
    for (const Json &entry : c.config()[tokens && c.option("padding") == "skip" && c.option("parks") != "whole" ? "alike" : ""]) {
      if (!entry.has("live") || !std::ranges::count(entry["buffers"], stem, &Json::text) || (b.digits > 1 && !b.bf16)) continue;
      const i64 parts = entry["row"].num() / 128, own = entry["live"].num() / 128 + 1;
      if (own < parts && b.bytes % (16 * parts * tokens) == 0) rows = tokens, row = b.bytes / rows, period = row / parts, kept = own * period;
    }
  }
};

void copyPieces(const Shape &s, const Garage::Room &room, u8 *card, bool back, i64 most, cudaStream_t stream, auto before, auto after) {
  const i64 unit = s.period ? s.kept : 1, all = s.rows * s.kept, block = Garage::SIZES[room.large] / unit * unit, piece = ceilDiv(most, unit) * unit;
  for (i64 at = 0, n; at < all; at += n) {
    before(at), n = std::min({piece, all - at, block - at % block});
    const i64 line = s.period ? s.kept : n, pitch = s.period ? s.row : n;
    u8 *there = room.blocks[at / block] + at % block, *here = card + (s.period ? at / s.kept * s.row : at);
    if (back) CUDA(cudaMemcpy2DAsync(here, pitch, there, line, line, n / line, cudaMemcpyDefault, stream));
    else CUDA(cudaMemcpy2DAsync(there, line, here, pitch, line, n / line, cudaMemcpyDefault, stream));
    after();
  }
}

__global__ void repeatKernel(uint4 *buffer, u32 row, u32 kept, u32 period) {
  buffer += i64(blockIdx.x) * row;
  for (u32 i = kept + threadIdx.x; i < row; i += blockDim.x) buffer[i] = buffer[kept - period + (i - kept) % period];
}

// Copies are paced.
// A thread of its own deals out small pieces, a few at a time. To the host they go at the rate
// of --park-rate, in GB/s, or within 150 ms, until someone waits for the end.
struct Pacer {
  struct Job {
    Garage::Room room;
    u8 *card;
    Shape shape;
    cudaEvent_t ready;
    Parking *parking;
    bool back;
  };
  std::mutex mutex;
  std::condition_variable_any added;
  std::deque<Job> queue;
  std::atomic<bool> *hurry;
  std::atomic<int> left = 0;
  std::jthread thread;

  void start(Card &c) {
    int device;
    CUDA(cudaGetDevice(&device));
    if (thread.joinable()) return;
    hurry = &c.state<Parking>().wanted;
    thread = std::jthread([=, this, &c, rate = std::stod(c.option("park-rate", "2.2"))](std::stop_token stop) {
      cudaStream_t stream;
      c.pinHelper();
      CUDA(cudaSetDevice(device)), CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
      cudaEvent_t done[4];
      size_t turn = 0;
      for (cudaEvent_t &event : done) CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming));
      for (Job job; take(job, stop);) {
        while (cudaEventQuery(job.ready) == cudaErrorNotReady) usleep(200);
        const Shape &s = job.shape;
        const i64 all = s.rows * s.kept;
        const auto begun = std::chrono::steady_clock::now();
        auto before = [&](i64 at) {
          if (!job.back && !*hurry) std::this_thread::sleep_until(begun + std::chrono::nanoseconds(i64(at / std::max(rate, all / 1.5e8))));
          while (cudaEventQuery(done[turn % 4]) == cudaErrorNotReady) usleep(20);
          mayLaunch(true);
        };
        copyPieces(s, job.room, job.card, job.back, job.back || all >> 29 ? 1 << 21 : 1 << 18, stream, before, [&] { CUDA(cudaEventRecord(done[turn++ % 4], stream)), mayLaunch(false); });
        if (job.back && s.period) mayLaunch(true), repeatKernel<<<s.rows, 64, 0, stream>>>((uint4 *)job.card, s.row / 16, s.kept / 16, s.period / 16), mayLaunch(false);
        while (cudaStreamQuery(stream) == cudaErrorNotReady) usleep(20);
        job.parking->running = false, left--;
      }
    });
  }
  bool take(Job &job, std::stop_token stop) {
    std::unique_lock lock(mutex);
    if (!added.wait(lock, stop, [&] { return !queue.empty(); })) return false;
    return job = queue.front(), queue.pop_front(), true;
  }
  void add(const Job &job) {
    std::lock_guard lock(mutex);
    *hurry = false, job.parking->running = true, left++;
    queue.push_back(job), added.notify_all();
  }
};

Step preparePaced(Card &c, const Json &buffer, const Shape &shape, const Garage::Room &room, bool back) {
  cudaEvent_t ready;
  CUDA(cudaEventCreateWithFlags(&ready, cudaEventDisableTiming));
  Pacer &pacer = c.state<Pacer>();
  pacer.start(c);
  return [=, &c, &pacer, job = Pacer::Job{room, c.at<u8>(buffer), shape, ready, &c.attached<Parking>(buffer), back}, stream = c.state<Garage>().stream] {
    CUDA(cudaEventRecord(ready, c.stream)), CUDA(cudaStreamWaitEvent(stream, ready)), CUDA(cudaEventRecord(ready, stream));
    pacer.add(job);
  };
}

// The copy runs beside later lines if an await ends it. It goes in pieces, between which other copies get their turn.
Step prepareMove(Card &c, const Json &buffer, const Shape &shape, const Garage::Room &room, bool back) {
  const bool awaited = currentLine->awaited;
  cudaEvent_t &event = c.attached<cudaEvent_t>(buffer);
  if (!event) CUDA(cudaEventCreateWithFlags(&event, cudaEventDisableTiming));
  return [=, &c, card = c.at<u8>(buffer), stream = c.state<Garage>().stream, &pacer = c.state<Pacer>()] {
    if (pacer.left) *pacer.hurry = true, spinUntil(c, [&] { return !pacer.left; });
    CUDA(cudaEventRecord(event, c.stream));
    CUDA(cudaStreamWaitEvent(stream, event));
    copyPieces(shape, room, card, back, 4 << 20, stream, [](i64) {}, [] {});
    if (back && shape.period) repeatKernel<<<shape.rows, 64, 0, stream>>>((uint4 *)card, shape.row / 16, shape.kept / 16, shape.period / 16);
    CUDA(cudaEventRecord(event, stream));
    if (!awaited) CUDA(cudaStreamWaitEvent(c.stream, event));
  };
}

bool isPaced(Card &c) { return currentLine->awaited && c.option("park-rate") != "0"; }

}  // namespace

// Starts on the blocks that are new, after those before them.
void pinGarage(Card &c) {
  Garage &garage = c.state<Garage>();
  std::vector<std::pair<size_t, u8 *>> rooms;
  for (int large : {0, 1})
    for (size_t &i = garage.pinnedUpTo[large], size = Garage::SIZES[large]; i < garage.all[large].size(); i++) {
      u8 *block = garage.all[large][i];
      if (rooms.empty() || rooms.back().second + rooms.back().first != block || i % Garage::SLAB == 0) rooms.emplace_back(0, block);
      rooms.back().first += size;
    }
  garage.taken.clear(), garage.vacant[0].clear(), garage.vacant[1].clear(), garage.dealt[0] = garage.dealt[1] = 0;
  int device;
  CUDA(cudaGetDevice(&device));
  garage.pinner = std::jthread([=, &c, watched = std::make_unique<Pinning>()] {
    const double start = now();
    std::atomic<size_t> next = 0, bytes = 0;
    std::vector<std::jthread> threads;
    for (int i = 0; i < 6; i++)
      threads.emplace_back([&] {
        c.pinHelper();
        CUDA(cudaSetDevice(device));
        for (size_t k; (k = next++) < rooms.size(); bytes += rooms[k].first) pinRoom(c, rooms[k].second, rooms[k].first);
      });
    threads.clear();
    if (bytes && !c.id) TELL("pinned %.1f GB a card for parking in %.1f s, %.2f GB/s in all\n", bytes / 1e9, now() - start, c.cards * bytes / 1e9 / (now() - start));
  });
}

void awaitGarage(Card &c) { c.state<Garage>().pinner = {}; }

// That await is the next line to write a parked buffer, or to use an unparked one.
void findAwaits() {
  std::unordered_map<const Block *, bool> nextUse, nextWrite;
  std::unordered_map<std::string_view, bool> nextMove;
  for (Line &line : program.lines | std::views::reverse) {
    const bool in = line.op == "call unpark";
    if (in || line.op == "call park") line.awaited = (in ? nextUse : nextWrite)[program.names.at(line.json["bufs"].items[0].text)], line.again = std::exchange(nextMove[line.json["args"]["key"].text], in);
    for (const Block *b : line.uses) nextUse[b] = line.op == "call await";
    for (const Block *b : line.writes) nextWrite[b] = line.op == "call await";
  }
}

CALL(park) {
  const Json &in = j["bufs"]["in"];
  if (!c.buffer(in).bytes) return {};
  const Shape shape(c, c.buffer(in), j["args"]["rows"].num(0));
  const Garage::Room &room = c.state<Garage>().take(j["args"]["key"].text, shape.rows * shape.kept, shape.period ? shape.kept : 1);
  if (c.sizing) return {};
  return (isPaced(c) ? preparePaced : prepareMove)(c, in, shape, room, false);
}

CALL(unpark) {
  const Json &out = j["bufs"]["out"];
  if (!c.buffer(out).bytes) return {};
  Garage &garage = c.state<Garage>();
  std::string_view key = j["args"]["key"].text;
  const Shape shape(c, c.buffer(out), j["args"]["rows"].num(0));
  REQUIRE(garage.taken.count(key));
  const Garage::Room room = garage.taken[key];
  REQUIRE(room.blocks.size() * Garage::SIZES[room.large] >= shape.rows * shape.kept);
  if (!currentLine->again) garage.leave(key);
  if (c.sizing) return {};
  return (isPaced(c) ? preparePaced : prepareMove)(c, out, shape, room, true);
}
