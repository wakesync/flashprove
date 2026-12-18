// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Care of secrets (spec/MACHINE.md, section 9). What the cards and their threads drew is drawn again here, by other code,
// and compared before the proof is written. After each proof the cards' memory is wiped, and the host's when no batch waits.
#include <cuda_runtime.h>
#include <malloc.h>
#include <signal.h>
#include <poll.h>
#include <sys/prctl.h>
#include <sys/resource.h>

#include <bit>
#include <cstring>
#include <fstream>
#include <future>
#include <mutex>
#include <thread>

#include "care.h"
#include "files.h"
#include "runtime.h"
#include "views.h"

namespace {

using Block64 = std::array<u64, 8>;

#include "../third_party/blake2/secrets.h"

Digest hashed(std::string_view bytes) {
  Block64 h = std::to_array(blake2b_IV);
  h[0] ^= blake::param();
  for (size_t at = 0; !at || at < bytes.size(); at += 128) {
    u64 m[16] = {};
    const size_t n = bytes.copy((char *)m, 128, at);
    compress(h, m, at + n, at + 128 >= bytes.size());
  }
  return {{h[0], h[1], h[2], h[3]}};
}

Digest named(Octets bytes) {
  if (bytes.size() % 2) bytes += char(0), bytes += char(TAG_NAME + 128);
  else bytes += char(TAG_NAME);
  return hashed(bytes);
}

// From its file or its seed, where it has one.
Digest keyAgain(const Card &c, std::string_view name, const Order &order = {}) {
  if (given("test-keys")) return name == "proof" ? order.seed : c.key(name);
  if (name == "proof")
    return named(
        keyMaterial(c, order, keyAgain(c, "weights"), given("second") ? keyAgain(c, "weights2") : Digest{}, hashed(*order.requests)));
  if (keyPath(name).empty()) return c.key(name);
  Digest key;
  File(keyPath(name)).read(&key, sizeof key, 0);
  return key;
}

struct Again {
  Block64 start = std::to_array(blake2b_IV);
  Digest key;
  bool keyed;

  Again(const Card &c, std::string_view name, const Order &order = {}) : key(keyAgain(c, name, order)), keyed(::keyed(name)) {
    const u64 m[16] = {key.w[0], key.w[1], key.w[2], key.w[3]};
    start[0] ^= blake::param(keyed ? sizeof key : 0);
    if (keyed) compress(start, m, 128, false);
  }
  ~Again() { explicit_bzero(this, sizeof *this); }

  Block64 block(u64 label, u64 card, u64 i) const {
    const u64 own[16] = {i, label, card, TAG_SECRET}, old[16] = {8, i, key.w[0], key.w[1], key.w[2], key.w[3], label, card};
    Block64 h = start;
    compress(h, keyed ? own : old, keyed ? 128 + 25 : 64, true);
    return h;
  }
  Block64 elements(u64 label, u64 card, u64 j) const {
    for (;; j += 1ull << 48) {
      const Block64 h = block(label, card, j);
      bool fits = true;
      for (int k = 0; k < 8; k += 2) fits &= ((u128)h[k + 1] << 64 | h[k]) < -(u128)WRAP;
      if (fits) return h;
    }
  }
};

// Bytes of a stream, from block "first" on.
struct Drawn {
  const char *name, *bytes;
  size_t size, place;  // in a room on the host
  u64 label, card, first;
  bool field;
  std::map<size_t, std::array<u64, 3>> others;  // elements that are copies: the label, card and entry of their source
  bool inG = false;

  void check(const Again &again) const {
    for (size_t at = 0; at < size; at += 64) {
      Block64 right = field ? again.elements(label, card, first + at / 64) : again.block(label, card, first + at / 64);
      for (auto other = others.lower_bound(at / 16); other != others.end() && other->first < at / 16 + 4; other++) {
        auto [from, k, entry] = other->second;
        std::copy_n(&again.elements(from, k, entry / 4)[entry % 4 * 2], 2, &right[other->first % 4 * 2]);
      }
      for (int k = 0; k < 8 && inG; k += 2) {
        const u128 x = ((u128)right[k + 1] << 64 | right[k]) % (u128(1) << 127);
        right[k] = x, right[k + 1] = x >> 64;
      }
      if (memcmp(bytes + at, right.data(), std::min<size_t>(64, size - at))) failCode = DRAWS_DIFFER, fail("%s isn't what its secret stream gives", name);
    }
  }
};

struct Shown {
  const EmptyRows &empty;
  std::vector<Fe> points;
  std::function<const u8 *(i64, i64)> place;
  i64 skip;  // so many first elements of a card's tail don't count

  void check(const Card &c, const Again &again) const;
};

// Of one card.
struct Care {
  std::map<const Buffer *, size_t> numberOf;  // in drawn
  std::deque<Shown> shown;
  std::vector<Drawn> drawn;
  std::vector<size_t> afterLine;
  char *rooms[2];  // which batches use in turn
  size_t used = 0;
  std::deque<std::pair<Drawn, Octets>> onHost;
  Octets filler;
  std::shared_future<void> checked[2];
  std::vector<std::pair<size_t, size_t>> wiped[4];  // if no batch waits, and if one does; or then at the handover, and the rest
  bool early = false;
  std::atomic<int> begun;  // batches
  std::vector<std::pair<void *, size_t>> beside[2];  // the arena; the second before an early pass too
  std::vector<std::pair<Step, bool>> onHostWipes;
} care[MAX_CARDS];
std::mutex listing;

void Shown::check(const Card &c, const Again &again) const {
  for (i64 row : empty.rows) {
    std::vector<Fe> tail;  // from the highest power down
    for (i64 i = empty.tails; i--;)
      for (int k = empty.woven ? c.cards : 1; k--;) {
        const int card = empty.woven ? k : c.id;
        const Drawn &x = care[card].drawn[care[card].numberOf.at(empty.tail)];
        const u64 entry = empty.start + empty.byCard * card + row * empty.tails + i;
        const auto other = x.others.find(entry);
        const auto [label, from, at] = other != x.others.end() ? other->second : std::array{x.label, x.card, entry};
        const Block64 block = again.elements(label, from, at / 4);
        tail.push_back(i < skip ? Fe{} : Fe{block[at % 4 * 2], block[at % 4 * 2 + 1]});
      }
    for (size_t q = 0; q < points.size(); q++) {
      Fe value{};
      for (const Fe &x : tail) value = value * points[q] + x;
      if (memcmp(&value, place(q, row), sizeof value)) failCode = DRAWS_DIFFER, fail("an empty row's value isn't what its tail gives");
    }
  }
}

__attribute__((noinline)) void wipeStack() {
  char below[1 << 18];
  explicit_bzero(below, sizeof below);
}

bool wanted(const char *option) { return given(option) ? options[option] != "0" : keyed("weights"); }
bool ofProof(const Line &line) { return line.op == "random" && line.json["key"].text == "proof"; }
bool isSetup() { return std::ranges::count(program.lines, "save", &Line::op); }

Drawn drawnBy(const Card &c, const Line &line) {
  const Block &b = *line.writes[0];
  return {b.name.c_str(),
          c.arenas[c.id] + offsetOf(&b),
          b.kind == Buffer::Field ? b.n * sizeof(Fe) : b.bytes,
          0,
          (u64)line.json["label"].num(),
          u64(b.each ? c.id : 0),
          0,
          b.kind == Buffer::Field,
          {},
          b.kind == Buffer::G127};
}

// Copies the bytes to the host, behind the stream's work so far.
Step bring(Card &c, size_t number) {
  Care &own = care[c.id];
  Drawn &x = own.drawn[number];
  x.place = std::exchange(own.used, own.used + x.size);
  return [&c, &own, place = x.place, from = x.bytes, size = x.size] {
    CUDA(cudaMemcpyAsync(own.rooms[c.batch % 2] + place, from, size, cudaMemcpyDeviceToHost, c.stream));
  };
}

// Sealed masks are copied into pools.
bool noteCopies(Card &c, const Line &copy, const std::map<const Buffer *, const Line *> &sources, Drawn &to) {
  if (copy.op != "copy") return false;
  const View out = c.view(copy.json["out"]), in = c.view(copy.json["in"]);
  if (out.l || in.l || !sources.count(in.b) || ((const Block *)in.b)->writers > 1 || !to.field) return false;
  const std::vector<i64> dims = copy.json["dims"].nums();
  for (int k = 0; k < c.cards; k++) {
    if (out.b->each && k != c.id) continue;
    for (i64 i = 0; i < volume(dims); i++) {
      i64 at = out.o + out.c * k, from = in.o + in.c * k;
      for (i64 d = 0, rest = i; d < std::ssize(dims); rest /= dims[d++]) at += rest % dims[d] * out.stride(d), from += rest % dims[d] * in.stride(d);
      to.others[at] = {(u64)sources.at(in.b)->json["label"].num(), u64(in.b->each ? k : 0), (u64)from};
    }
  }
  return true;
}

// What the weights' keys give is long. Batches are tied to the commitment, so only setups, one-time proofs and links draw it again, and batches their signs.
Step checkLasting(Card &c, const Drawn &x, const std::string &key) {
  return [=, &c] {
    constexpr size_t PIECE = 4 << 20, HELPERS = 6;
    const Again again(c, key);
    CUDA(cudaStreamSynchronize(c.stream));
    int device;
    CUDA(cudaGetDevice(&device));
    const Waiting waiting;
    std::vector<std::jthread> helpers;
    for (size_t h = 0; h < HELPERS; h++)
      helpers.emplace_back([&, h] {
        c.pinHelper();
        CUDA(cudaSetDevice(device));
        std::vector<char> bytes(PIECE);
        for (size_t at = h * PIECE; at < x.size; at += HELPERS * PIECE) {
          Drawn piece = x;
          piece.bytes = bytes.data(), piece.size = std::min(PIECE, x.size - at), piece.first = at / 64;
          CUDA(cudaMemcpy(bytes.data(), x.bytes + at, piece.size, cudaMemcpyDeviceToHost));
          piece.check(again);
        }
        explicit_bzero(bytes.data(), PIECE);
      });
  };
}

void findWiped(Care &own) {
  for (int waits : {0, 1, 2, 3}) {
    std::vector<std::pair<size_t, size_t>> kept{{0, CONTROL_BYTES}, {program.arenaBytes, program.arenaBytes}};
    for (int i = 0; waits == 2 && i < std::ssize(program.lines); i++) {
      const Line &line = program.lines[i];
      auto keep = [&](const Block &b) {
        for (int at : {program.passFrom, i - 1, i}) kept.emplace_back(b.offsetAt(at), b.offsetAt(at) + roundUp(b.bytes, 256));
      };
      if (i < program.opened || (i >= program.passFrom && !line.json["late"].flag())) keep(line.scratch), std::ranges::for_each(line.apart, keep);
      for (const Block *b : line.uses) i >= program.passFrom && b->first >= 0 && !program.lines[b->first].json["late"].flag() ? keep(*b) : void();
      for (const Block *b : line.moved) i >= program.passFrom ? keep(*b) : void();
    }
    for (auto [start, size] : own.wiped[2]) kept.emplace_back(start, start + size);
    for (const Block &b : program.buffers)
      if (b.first >= 0 && (b.fixed || (waits == 2 && b.last + 1 >= std::ssize(program.lines)) || b.upload == Block::Once || (waits && b.upload == Block::Ahead))) kept.emplace_back(b.offset, b.offset + roundUp(b.bytes, 256));
    std::erase_if(kept, [](auto span) { return span.first > program.arenaBytes; });  // hollow
    std::ranges::sort(kept);
    for (size_t from = 0; auto [start, end] : kept) {
      if (from < start) own.wiped[waits].emplace_back(from, start - from);
      from = std::max(from, end);
    }
  }
}

}  // namespace

void keepSecrets() {
  for (Line &line : program.lines)
    if (wanted("redraw") && ofProof(line)) {
      Block &b = *line.writes[0];
      b.last = program.lines.size() - 1, b.lastUse = nullptr, b.still.emplace(b.first, b.last);
    }
}

void drawnOnCard(Card &c, const void *bytes, size_t size, u64 label) {
  if (c.sizing || !wanted("redraw")) return;
  care[c.id].afterLine.push_back(care[c.id].drawn.size());
  care[c.id].drawn.push_back({"a binary tail", (const char *)bytes, size, 0, label, (u64)c.id, 0, false});
}

void drawnOnHost(Card &c, const void *bytes, size_t size, u64 label, u64 first) {
  static const bool again = wanted("redraw");
  if (again) care[c.id].onHost.emplace_back(Drawn{"a seal's salt", nullptr, size, 0, label, 0, first, false}, Octets((const char *)bytes, size));
}

void shownOfEmpty(Card &c, const EmptyRows &empty, std::vector<Fe> points, std::function<const u8 *(i64, i64)> place, i64 skip) {
  if (empty.tail && care[c.id].numberOf.count(empty.tail) && (!empty.woven || !c.id)) care[c.id].shown.emplace_back(empty, std::move(points), std::move(place), skip);
}

Fe nextFiller(Card &c) {
  static const bool again = wanted("redraw");
  static thread_local Secrets stream;
  if (!c.fillers) stream = c.secrets("proof"), c.atEnd([] { explicit_bzero(&stream, sizeof stream); });
  const Fe x = stream.element(c.fillers++);
  if (again && !c.id) care[0].filler += octets(x);
  return x;
}

void alsoWipe(const Card &c, void *bytes, size_t size, bool ofPass) {
  care[c.id].beside[ofPass].emplace_back(bytes, size);
}

// The linker sends all allocations here.
static std::map<void *, std::pair<size_t, int>> allocated;  // size, and device or -1

static cudaError_t listed(cudaError_t e, void **p, size_t size, bool onCard) {
  int device = -1;
  if (onCard) cudaGetDevice(&device);
  std::lock_guard lock(listing);
  if (!e && (onCard || size >= 4096)) allocated[*p] = {size, device};
  return e;
}

static void *unlisted(void *p) {
  std::unique_lock lock(listing);
  const auto found = allocated.extract(p);
  lock.unlock();
  if (found) found.mapped().second < 0 ? explicit_bzero(p, found.mapped().first) : (void)cudaMemset(p, 0, found.mapped().first);
  return p;
}

extern "C" {
cudaError_t __real_cudaMalloc(void **, size_t), __real_cudaMallocManaged(void **, size_t, unsigned), __real_cudaFree(void *);
cudaError_t __real_cudaMallocHost(void **, size_t), __real_cudaHostAlloc(void **, size_t, unsigned), __real_cudaFreeHost(void *);
cudaError_t __wrap_cudaMalloc(void **p, size_t n) { return listed(__real_cudaMalloc(p, n), p, n, true); }
cudaError_t __wrap_cudaMallocManaged(void **p, size_t n, unsigned flags) { return managedBytes += n, listed(__real_cudaMallocManaged(p, n, flags), p, n, true); }
cudaError_t __wrap_cudaMallocHost(void **p, size_t n) { return listed(__real_cudaMallocHost(p, n), p, n, false); }
cudaError_t __wrap_cudaHostAlloc(void **p, size_t n, unsigned flags) { return listed(__real_cudaHostAlloc(p, n, flags), p, n, false); }
cudaError_t __wrap_cudaFree(void *p) { return __real_cudaFree(unlisted(p)); }
cudaError_t __wrap_cudaFreeHost(void *p) { return __real_cudaFreeHost(unlisted(p)); }
}

bool cardIsShared() {
  int device;
  size_t free, total;
  CUDA(cudaGetDevice(&device)), CUDA(cudaMemGetInfo(&free, &total));
  double others = total - free + managedBytes - 2.5e9 - (getenv("PROVE_BESIDE") ? atof(getenv("PROVE_BESIDE")) * 1e9 : 0);  // 2.5 GB are our allowance.
  std::lock_guard lock(listing);
  for (auto [p, what] : allocated) others -= (what.second == device) * what.first;
  return others >= 2ul << 30;
}

// The current device's.
void wipeAllocated(int device) {
  std::lock_guard lock(listing);
  for (auto [p, what] : allocated)
    if (what.second == device) cudaMemset(p, 0, what.first);
}

void wipeOnHost(int card, std::function<void()> wipe, bool idle) {
  std::lock_guard lock(listing);
  care[card].onHostWipes.emplace_back(std::move(wipe), idle);
}

void wipeOnHost(const Card &c, void *bytes, size_t size, bool idle) {
  wipeOnHost(c.id, [=] { explicit_bzero(bytes, size); }, idle);
}

void wipeRoom(const Card &c, char *room, size_t size, bool idle) {
  wipeOnHost(c.id, [=, &c, clean = std::make_shared<std::atomic<int>>()] {
    constexpr size_t PIECE = 64 << 20, HELPERS = 6;
    if (const int begun = care[c.id].begun; clean->exchange(begun) == begun && !runInstead) return;
    std::vector<std::jthread> helpers;
    for (size_t h = 0; h < HELPERS; h++)
      helpers.emplace_back([=, &c] {
        c.pinHelper();
        for (size_t at = h * PIECE; at < size; at += HELPERS * PIECE) explicit_bzero(room + at, std::min(PIECE, size - at));
      });
  }, idle);
}

void wipeAtExit() {
  std::lock_guard lock(listing);
  std::vector<std::jthread> threads;
  for (size_t k = 0; k < MAX_CARDS; k++)
    threads.emplace_back([k] {
      for (size_t i = 0; auto [p, what] : allocated)
        if (what.second < 0 && i++ % MAX_CARDS == k) explicit_bzero(p, what.first);
    });
  for (Care &own : care)
    threads.emplace_back([&] {
      for (auto &[wipe, idle] : own.onHostWipes) wipe();
    });
}

// Freed memory is cleared.
void operator delete(void *p) noexcept {
  if (p) explicit_bzero(p, malloc_usable_size(p));
  free(p);
}
void operator delete(void *p, size_t) noexcept { operator delete(p); }
void operator delete(void *p, std::align_val_t) noexcept { operator delete(p); }
void operator delete(void *p, size_t, std::align_val_t) noexcept { operator delete(p); }

static bool underTool() {
  for (char **variable = environ; *variable; variable++)
    if (std::string_view v = *variable; v.starts_with("NV_SANITIZER") || v.starts_with("NV_COMPUTE_PROFILER") || v.starts_with("NSYS_")) return true;
  return false;
}

static sigset_t watched() {
  sigset_t set;
  sigemptyset(&set);
  auto add = [&](int number) {
    if (struct sigaction now; !sigaction(number, nullptr, &now) && now.sa_handler != SIG_IGN) sigaddset(&set, number);
  };
  sigaddset(&set, SIGUSR1);
  for (int number : {SIGTERM, SIGINT, SIGHUP, SIGQUIT}) add(number);
  if (underTool()) return set;
  for (int number : {SIGUSR2, SIGALRM, SIGXCPU, SIGXFSZ, SIGVTALRM, SIGPROF, SIGIO, SIGPWR, SIGSTKFLT}) add(number);
  for (int number = SIGRTMIN; number <= SIGRTMAX; number++) add(number);
  return set;
}

void lockInMemory(const void *bytes, size_t size) {
  static std::atomic<bool> told;
  if (mlock(bytes, size) && !told.exchange(true)) fputs("keys can't be locked in memory; raise ulimit -l\n", stderr);
}

// No core file, and no signal that ends the prover unwiped.
void guardProcess() {
  const rlimit none{};
  const sigset_t set = watched();
  std::ofstream("/proc/self/coredump_filter") << 0;
  if (setrlimit(RLIMIT_CORE, &none) || (!underTool() && prctl(PR_SET_DUMPABLE, 0))) fail("core files can't be turned off");
  if (!given("test-cards")) pthread_sigmask(SIG_BLOCK, &set, nullptr);
  signal(SIGPIPE, SIG_IGN);
}

void watchSignals() {
  static volatile sig_atomic_t crash;
  std::thread([set = watched()] {
    int number;
    sigwait(&set, &number);
    failCode = crash || number == SIGUSR1 ? 1 : STOPPED;
    fail("a signal ends the prover: %s", strsignal(crash ? crash : number));
  }).detach();
  std::set_terminate([] { fail("a thread has thrown an error that nothing caught"); });
  if (underTool()) return;
  for (int number : {SIGSEGV, SIGBUS, SIGFPE, SIGILL, SIGABRT, SIGSYS, SIGTRAP})
    signal(number, [](int number) {
      constexpr std::string_view said = "a crash; not all may be wiped\n";
      crash = number, mayLaunch(false), kill(getpid(), SIGUSR1), (void)!write(2, said.data(), said.size());
      for (int left = 120; left--;) poll(nullptr, 0, 1000);
      _exit(NOT_WIPED);  // This thread holds a lock that the wipe needs.
    });
}

Step careAfter(Card &c, const Line &line) {
  std::vector<Step> steps;
  for (size_t number : std::exchange(care[c.id].afterLine, {})) steps.push_back(bring(c, number));
  static const bool redraw = wanted("redraw"), setup = isSetup() || std::ranges::count(program.lines, "once", &Line::op);
  for (const Block *b : line.uses)
    if (redraw && b->lastUse == &line && b->first >= 0 && program.lines[b->first].op == "random" && program.lines[b->first].writes[0] == b && !ofProof(program.lines[b->first]) &&
        (setup || program.lines[b->first].json["key"].text == "master2"))
      steps.push_back([&c, late = program.lines[b->first].json["late"].flag(), check = checkLasting(c, drawnBy(c, program.lines[b->first]), program.lines[b->first].json["key"].str())] {
        if (!late || !c.deferring) check();  // A deferring batch doesn't draw it.
      });
  if (steps.empty()) return {};
  return [=] {
    for (const Step &step : steps) step();
  };
}

Step careAtEnd(Card &c) {
  Care &own = care[c.id];
  std::map<const Buffer *, const Line *> sources;
  std::map<const Buffer *, Drawn> found;
  for (Line &line : program.lines) {
    currentLine = &line;
    if (wanted("redraw") && ofProof(line)) sources[line.writes[0]] = &line, found[line.writes[0]] = drawnBy(c, line);
    else
      for (const Block *b : line.writes)
        if (found.count(b) && !noteCopies(c, line, sources, found[b])) {
          if (!c.toy()) fail("%s is changed, so it can't be drawn again; see --redraw", b->name.c_str());
          found.erase(b);  // Tests also draw plain data.
        }
  }
  currentLine = nullptr;
  std::vector<Step> steps;
  for (auto &[b, x] : found) own.numberOf[b] = own.drawn.size(), own.drawn.push_back(x), steps.push_back(bring(c, own.drawn.size() - 1));
  for (char *&room : own.rooms) CUDA(cudaMallocHost(&room, own.used + 1));
  if (wipes()) findWiped(own);
  return [=] {
    for (const Step &step : steps) step();
  };
}

void careBefore(Card &c) {
  care[c.id].begun++;
  if (auto &older = care[c.id].checked[c.batch % 2]; older.valid()) Waiting{}, older.get();
}

void drawAgain(Card &c) {
  Care &own = care[c.id];
  const size_t filled = own.filler.size();
  own.onHost.emplace_back(Drawn{"filler", nullptr, filled, 0, 0, 0, 0, true}, std::exchange(own.filler, {}));
  auto check = [&c, &own, room = own.rooms[c.batch % 2], order = order(), onHost = std::exchange(own.onHost, {}), shown = std::exchange(own.shown, {})]() mutable {
    c.pinHelper();
    const double start = now();
    const auto again = std::make_unique<const Again>(c, "proof", order);
    explicit_bzero(&order.seed, sizeof order.seed), order.requests = nullptr;
    for (Drawn x : own.drawn) x.bytes = room + x.place, x.check(*again);
    for (auto &[x, copy] : onHost) x.bytes = copy.data(), x.check(*again), explicit_bzero(copy.data(), copy.size());
    for (const Shown &values : shown) values.check(c, *again);
    explicit_bzero(room, own.used), wipeStack();
    if (!c.id && own.used) TELL("%.1f MB were drawn again in %.1f ms\n", own.used / 1e6, (now() - start) * 1e3);
  };
  own.checked[c.batch % 2] = std::async(std::launch::async, std::move(check));
}

Step drawnAgain(const Card &c) {
  std::vector<std::shared_future<void>> all;
  for (int k = 0; k < c.cards; k++) all.push_back(care[k].checked[c.batch % 2]);
  return [=] {
    for (auto &card : all) card.get();
  };
}

bool wipes() { return wanted("wipe") && !given("last-sums"); }

void wipeUnused(Card &c) {
  if (!wipes()) return;
  for (auto [bytes, size] : care[c.id].beside[1]) CUDA(cudaMemsetAsync(bytes, 0, size, c.stream));
  if (!(care[c.id].early = c.deferring)) return;
  for (auto [start, size] : care[c.id].wiped[2]) CUDA(cudaMemsetAsync(c.arenas[c.id] + start, 0, size, c.stream));
}

void wipe(Card &c, bool waits) {
  if (!wipes()) return;
  const double start = now();
  for (auto [start, size] : care[c.id].wiped[std::exchange(care[c.id].early, false) ? 3 : waits]) CUDA(cudaMemsetAsync(c.arenas[c.id] + start, 0, size, c.stream));
  for (int ofPass = 0; ofPass <= (!waits || program.passFrom < 0); ofPass++)
    for (auto [bytes, size] : care[c.id].beside[ofPass]) CUDA(cudaMemsetAsync(bytes, 0, size, c.stream));
  spilled[c.id] |= heapFills[1].peak();
  if (!waits) {
    forgetRequests(c), wipeStack();
    for (auto &[wipe, idle] : care[c.id].onHostWipes)
      if (idle) wipe();
  }
  CUDA(cudaStreamSynchronize(c.stream));
  if (!c.id) SAY("wiped in %.1f ms\n", (now() - start) * 1e3);
}
