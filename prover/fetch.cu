// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The calls "fetch" and "await", which bring weights to the cards while these work on something else.
//
// The weights stay in the operating system's file cache, which outlives the prover and costs nothing at its start.
// A few threads for each card pass them through small pinned buffers. Of a shared buffer each card takes one run,
// and hands it on to its peers. With --pin the cards read the cache's pages themselves.
#include <atomic>
#include <condition_variable>
#include <deque>
#include <mutex>
#include <optional>
#include <set>
#include <thread>

#include "care.h"
#include "files.h"
#include "padding.h"
#include "pinners.h"
#include "runtime.h"

namespace {

struct Upload {
  cudaEvent_t vacated = nullptr;  // earlier instructions are done with the buffer's memory
  std::atomic<int> piecesLeft = 0;
  bool each = false;  // Shared buffers are small and needed soon, so they go first.
};

struct Uploader {
  static constexpr i64 PIECE = 4 << 20;

  struct Piece {
    std::string path;
    i64 offset, bytes;
    u8 *to;
    bool toAll;
    Upload *upload;
    i64 line = 1, pitch = 1, stride = 1;  // the bytes of a line, and from line to line in the buffer and in the file

    i64 most() const { return PIECE / line * line; }

    void read(u8 *into) const {
      const File file(path);
      for (i64 done = 0, run = stride == line ? bytes : line; done < bytes; done += run) file.read(into + done, run, offset + done / line * stride);
    }
  };

  std::mutex mutex;
  std::condition_variable_any added;
  std::deque<Piece> queue;
  std::vector<std::jthread> threads;

  std::map<std::string, std::set<std::pair<i64, i64>>> wanted;  // each file's runs of pages

  using Runs = std::vector<std::tuple<std::string, i64, i64>>;
  std::optional<Runs> asked;
  std::atomic<int> steps;
  std::atomic<bool> pinned;  // Until then uploads go as without --pin.

  // Once all is pinned, and once the card has its memory.
  void stepOn(const Card &c) {
    if (++steps == 2) showArena(c), pinned = true;
  }

  void pinFiles(const Card &c) {
    Runs runs;
    for (auto &[path, pages] : wanted)
      for (size_t first = runs.size(); auto [from, to] : pages) {
        if (runs.size() == first || from > std::get<2>(runs.back())) runs.emplace_back(path, from, to);
        std::get<2>(runs.back()) = std::max(std::get<2>(runs.back()), to);
      }
    REQUIRE(!asked || *asked == runs);
    if (std::exchange(asked, runs)) return;
    openPinner(c);
    int device;
    CUDA(cudaGetDevice(&device));
    std::thread([this, &c, runs, device, watched = std::make_unique<Pinning>()] {
      std::atomic<size_t> next = 0;
      std::vector<std::jthread> helpers;
      for (int thread = 0; thread < UPLOAD_THREADS; thread++)
        helpers.emplace_back([&, thread] {
          for (size_t i; !Pinning::unwanted && (i = next++) < runs.size();) {
            auto &[path, from, to] = runs[i];
            checkDeadline(), askPinner(c, thread, path, {from, to - from}), Pinning::did(to - from);
          }
        });
      helpers.clear();
      CUDA(cudaSetDevice(device));
      if (!Pinning::unwanted) stepOn(c);
    }).detach();
  }

  void start(const Card &c) {
    if (threads.empty() && given("pin")) pinFiles(c), stepOn(c);
    for (int thread = threads.size(); thread < UPLOAD_THREADS; thread++) {
      int device;
      void *from;
      cudaStream_t stream;
      CUDA(cudaGetDevice(&device));
      CUDA(cudaMallocHost(&from, PIECE));
      CUDA(cudaStreamCreateWithFlags(&stream, cudaStreamNonBlocking));
      threads.emplace_back([=, this, &c](std::stop_token stop) {
        c.pinHelper();
        CUDA(cudaSetDevice(device));
        for (Piece p; take(p, stop);) {
          const bool pin = pinned;
          if (!pin) p.read((u8 *)from);
          while (cudaEventQuery(p.upload->vacated) == cudaErrorNotReady) usleep(500);
          mayLaunch(true);
          if (pin) askPinner(c, thread, p.path, {p.offset, p.bytes, p.to - (u8 *)c.arenas[c.id], p.line, p.pitch, p.stride});
          else if (p.line == p.pitch) CUDA(cudaMemcpyAsync(p.to, from, p.bytes, cudaMemcpyHostToDevice, stream));
          else CUDA(cudaMemcpy2DAsync(p.to, p.pitch, from, p.line, p.line, p.bytes / p.line, cudaMemcpyHostToDevice, stream));
          for (int k = 1; p.toAll && k < c.cards; k++)
            CUDA(cudaMemcpyAsync(c.peer(p.to, (c.id + k) % c.cards), p.to, p.bytes / p.line * p.pitch, cudaMemcpyDefault, stream));
          CUDA(cudaStreamSynchronize(stream)), mayLaunch(false);
          p.upload->piecesLeft--;
        }
      });
    }
  }

  bool take(Piece &p, std::stop_token stop) {
    std::unique_lock lock(mutex);
    if (!added.wait(lock, stop, [&] { return !queue.empty(); })) return false;
    p = queue.front();
    p.bytes = std::min(p.bytes, p.most());
    Piece &rest = queue.front();
    rest.offset += p.bytes / p.line * p.stride, rest.to += p.bytes / p.line * p.pitch, rest.bytes -= p.bytes;
    if (!rest.bytes) queue.pop_front();
    return true;
  }

  void add(const Piece &whole) {
    std::lock_guard lock(mutex);
    whole.upload->piecesLeft += ceilDiv(whole.bytes, whole.most());
    queue.insert(std::ranges::upper_bound(queue, whole.upload->each, {}, [](const Piece &p) { return p.upload->each; }), whole);
    added.notify_all();
  }
};

struct Padding {
  std::vector<i64> own, room, blocks;
  i64 at, gap;

  Padding(const Json &j) : own(j["own"].nums()), room(j["room"].nums()), blocks(j["blocks"].nums()), at(j["at"].num(0)), gap(j["gap"].num(0)) {}
};

// A warp clears what the file leaves of one line. The sizes are (lines, runs of 16 bytes).
__global__ void __launch_bounds__(256) clearPadding(uint4 *to, u32 lines, const i64 *blocks, uint2 own, uint2 room) {
  u32 line = blockIdx.x * 8 + threadIdx.x / 32;
  if (line >= lines) return;
  u32 first = blocks[line / room.x] >= 0 && line % room.x < own.x ? own.y : 0;
  for (u32 i = first + threadIdx.x % 32; i < room.y; i += 32) to[(i64)line * room.y + i] = {};
}

Step prepareClearing(Card &c, u8 *to, const Buffer &b, const Padding &padding) {
  auto &[own, room, blocks, at, gap] = padding;
  i64 bytes = b.bytes, share = b.each ? c.id : 0;
  if (own == room && !std::ranges::count(blocks, -1)) return [] {};
  if ((own[1] | room[1]) % 16 || bytes % (room[0] * room[1]) || (b.digits > 1 && (b.each || b.n < ((const Block &)b).whole))) return [=, &c] { CUDA(cudaMemsetAsync(to, 0, bytes, c.stream)); };
  i64 lines = bytes / room[1];
  REQUIRE(share * ((const Block &)b).whole * b.entryBytes() / room[1] + lines <= std::ssize(blocks) * room[0]);
  return [=, &c, blocks = c.constant(blocks) + share * ((const Block &)b).whole * b.entryBytes() / room[1] / room[0], own = make_uint2(own[0], own[1] / 16), room = make_uint2(room[0], room[1] / 16)] {
    clearPadding<<<ceilDiv(lines, 8), 256, 0, c.stream>>>((uint4 *)to, lines, blocks, own, room);
  };
}

// Absent bf16 experts take no memory, if all lines that use the buffer keep away from them.
void dropAbsent(Block &b, const Live &live) {
  static const std::set<std::string> careful{"call fetch", "call await", "call exact_neurons", "call exact_add", "call hybrid_add", "sum", "digitfold", "limbsums", "early", "open"};
  if (!live.known || b.fixed || !b.each || !b.bf16.is || live.rows.room % 256 || live.columns.room % 1024 || given("trace") || given("dump")) return;
  // Each of these checks its reach while it loads.
  auto isCareful = [](const Line &line) { return careful.count(line.op) && line.json.has("parts") == line.json.has("across"); };
  for (int i = b.first; i <= b.last; i++)
    if (const Line &line = program.lines[i]; std::ranges::count(line.uses, &b) && !isCareful(line)) return;
  b.bytes = b.entryBytes() * std::max<i64>(live.rows.count, 1) * live.rows.room * live.columns.room;
}

// The parts of a smaller file that fall in this stretch of the padded tensor.
std::vector<Uploader::Piece> unpadded(const Uploader::Piece &whole, const Padding &padding) {
  auto &[own, room, blocks, at, gap] = padding;
  REQUIRE(own[0] <= room[0] && own[1] <= room[1] && whole.bytes % room[1] == 0);
  std::vector<Uploader::Piece> parts;
  i64 first = whole.offset / room[1], end = first + whole.bytes / room[1];
  for (i64 b = 0; b < (i64)blocks.size(); b++) {
    i64 from = std::max(first, b * room[0]), to = std::min(end, b * room[0] + own[0]);
    if (blocks[b] < 0 || from >= to) continue;
    parts.push_back({whole.path, at + (blocks[b] * own[0] + from - b * room[0]) * (own[1] + gap), (to - from) * own[1],
                     whole.to + (from - first) * room[1], whole.toAll, whole.upload, own[1], room[1], own[1] + gap});
  }
  return parts;
}

}  // namespace

void pinWeights(Card &c) { c.state<Uploader>().pinFiles(c); }

CALL(fetch) {
  const Json &out = j["bufs"]["out"];
  const Buffer &b = c.buffer(out);
  u8 *to = c.at<u8>(out);
  const Json &other = c.config()["padding"][j["args"]["file"].text];
  Padding padding(other);
  bool padded = other.has("file");
  std::string path = c.option("weights", ".") + "/" + (padded ? other : j["args"])["file"].str();
  i64 digits = b.kind == Buffer::Int ? b.digits : 1, bytes = b.n * b.entryBytes();
  i64 shares = b.each ? c.cards : 1, share = b.each ? c.id : 0;
  if (!padded && File(path).size() != digits * shares * bytes) fail("%s should have %ld bytes", path.c_str(), digits * shares * bytes);
  if (!bytes) return {};

  Uploader &uploader = c.state<Uploader>();
  Upload *upload = &c.attached<Upload>(out);
  bool dealt = !b.each && bytes >= 1 << 15;
  if (c.sizing && !c.id) dropAbsent((Block &)b, liveOf(c, out));
  if (liveOf(c, out).known && (!padding.own[0] || std::ranges::max(padding.blocks) < 0) && c.config().has("hollow")) hollow(c, b, {{(i64)b.bytes, 4, ZEROS}});
  c.attached<Live>(out) = liveOf(c, out);
  i64 line = padded ? padding.room[1] : 1, lines = bytes / line;
  i64 first = dealt ? lines * c.id / c.cards * line : 0, end = dealt ? lines * (c.id + 1) / c.cards * line : bytes;
  std::vector<Uploader::Piece> parts;
  for (i64 d = 0; d < digits; d++) {
    Uploader::Piece whole{path, (d * shares + share) * (padded ? ((const Block &)b).whole * b.entryBytes() : bytes) + first, end - first, to + d * bytes + first, dealt, upload};
    for (auto &part : padded ? unpadded(whole, padding) : std::vector{whole}) parts.push_back(part);
  }
  for (auto &part : parts) {
    const i64 span = (part.bytes / part.line - 1) * part.stride + part.line;
    bool isNew = uploader.wanted[path].emplace(part.offset / 4096 * 4096, roundUp(part.offset + span, 4096)).second;
#ifdef LONG
    if (isNew) noteRead(path, part.offset, part.offset + span);
#endif
    if (isNew && given("pin") && !c.id) pinnerBytes += part.bytes / 480;
  }
  if (c.sizing) return {};

  uploader.start(c), upload->each = b.each;
  if (!upload->vacated) CUDA(cudaEventCreateWithFlags(&upload->vacated, cudaEventDisableTiming));
  return [=, &c, &uploader, clear = prepareClearing(c, to, b, padding)] {
    clear();
    if (dealt) c.barrier();
    CUDA(cudaEventRecord(upload->vacated, c.stream));
    for (auto &part : parts) uploader.add(part);
  };
}

bool endsAwaits() {
  if (currentLine == &program.lines.back() || currentLine->writes.at(0)->last == currentLine->scratch.first) return true;
  const Line &next = currentLine[1];
  return (next.op != "call await" && next.op != "call unpack_weights") || next.json["args"].has("if") || next.moved.size() || next.sent.size() || next.called.size();
}

CALL(await) {
  if (const Json &args = j["args"]; args.has("if") && !args[args["if"].text].size()) return {};
  Upload *upload = &c.attached<Upload>(j["bufs"]["out"]);
#ifdef LONG
  cudaEvent_t copied = c.attached<cudaEvent_t>(j["bufs"]["out"]);  // by park or unpark
  Parking *parking = &c.attached<Parking>(j["bufs"]["out"]), *all = &c.state<Parking>();
#endif
  return [=, &c, last = endsAwaits()] {
#ifdef LONG
    if (parking->running) all->wanted = true, spinUntil(c, [&] { return !parking->running; });
    if (copied) CUDA(cudaStreamWaitEvent(c.stream, copied));
#endif
    if (const Waiting waiting; true) spinUntil(c, [&] { return !upload->piecesLeft; });
    if (last) c.barrier();
  };
}
