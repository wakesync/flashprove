// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Loads a program and runs it, with one thread for each card. README.md has the options.
#include <fcntl.h>
#include <poll.h>
#include <sys/mman.h>
#include <sys/random.h>
#include <unistd.h>

#include <chrono>
#include <climits>
#include <cstdarg>
#include <cstring>
#include <filesystem>
#include <fstream>
#include <future>
#include <mutex>
#include <thread>
#include <utility>

#include "arena.h"
#include "care.h"
#include "files.h"
#include "pinners.h"
#include "runtime.h"
#include "tasks.h"

static const char USAGE[] = R"(usage: prove PROGRAM PROOF [options], or prove --test-cards [--gpus N] [--room GB]
  --weights DIR   the model's tensors
  --keep DIR      what a setup program saves, and the weights' secret key
  --second DIR    the same for the safeguard, if the program reads both
  --index DIR     the index's folder; a toy's may be that of --keep
  --mark DIR      on another disk, where keys are marked (~/.local/state/proved-inference); with "none" a new key gets no mark, and a test build's key serves
  --requests FILE, --receipts FILE, --openings FILE, --layout FILE, --words FILE: see spec/ENDS.md and spec/HIDING.md
  --check         do the verifier's arithmetic too, and write no proof that fails it
  --thin PATH     the verifier of PROGRAM.thin, for a program with a tape, if not the one built in this tree
  --batches N     prove N batches; a % in PROOF, --requests, --receipts, --openings or --layout stands for the batch's number
  --batches -     prove a batch for each line of the standard input, as these come. A line may give the proof's seed (64 hex digits),
                  and then the word trial: that batch books no opening, and writes its proof's digest alone
  --late          with those, read and pin at once, but take the cards' memory only when the first line has come
  --sleeps        with those, a line "sleep" gives the cards' memory back until the next batch; wait for the answer "asleep"
  --defer         if another batch waits, leave the weights' late opens to it, which then writes this one's proof
  --padding skip  leave out work on a frame's padding; time then tells of the model's sizes
  --gpus N        use at most N GPUs; cards then share them
  --shift N       card k runs on GPU k + N
  --verbose       also print sizes and names, which tell of the model
  --swap          go on though the machine has swap, which must be encrypted
For speed and memory, without changing the proof:
  --pin           pin the weights' pages in the file cache
  --packed        upload them as pack.py has packed them
  --resident      the weights stay on the cards, and links to one file share a buffer
  --heap BYTES    an entry, for exact numbers that are unusually long; 0.25 unless given
  --host-heap GB  for each card, which take what --heap can't; 8 unless given. Any values fit 176 bytes an entry
  --round GB      for the sums of a layer with state space or several experts a token, which take as many rounds as needed (4.2)
  --jobs-on-card GB  of small tables for launches; further ones lie on the host (1.5)
  --long-roots GB binary roots from this size a card are made faster, with up to 69 GB more memory on all cards together
  --binary-runs N binary roots encode so many of their blocks at once, which is faster and takes more memory
  --memory [FILE] show what is live at the peak, write the bytes that are live at each line, and stop; --lives FILE gets each large block's lines and bytes
  --room GB       a card's memory for buffers, 83.5 less what --pin takes, unless given; buffers move if they fit no other way
  --order FILE    keeps the order in which buffers were placed, whose search is slow; a search goes on from it
  --tries N       of that search before it gives up, 100 unless given
  --large MB      buffers from this size are placed by that search, 8 unless given
  --park GB       where more than this would be live on a card, buffers wait in host memory; slow
  --rest GB       the same, but only those with time to go and come beside the work, at --link GB a second (10),
                  and of --least MB or more (32), by --piece, --depth and --calm
  --pin-first     finish all pinning before the first batch
  --patience N    cards and host wait N times as long for one another before they give up, 30 at most
  --searchers N   host threads that look for nonces
)"
#ifdef LONG
R"(For long requests:
  --under [^]A,B  run each pass up to the calls A and B beside the end of the tick before (^: from one root sooner); they mustn't wait for the host
  --fit [FILE]    take the words on memory from PROGRAM.fit (run/long/fit.py), say what the start needs, and refuse if the machine lacks it
  --ask           the same, and stop there; with --late the cards aren't asked
  --dry FILE      load, write what was taken, and stop
  --park-rate R, --parks whole: how parked buffers go to the host
)"
#endif
#ifdef CHAIN
R"(  --all-units     hold dead units too (spec/LONG.md)
  --queries card|host, --fours N, --squares N: how the chain uses host and cards
  --push F        the chain's sums: blind (the default), or windows (quicker; time then follows the scores' spread)
  --rings GB      room for the chain's labels (22); --pool GB is that for the total program's odd tiles (0.5)
  --labels inline make labels on the main stream; --pairs plain makes them without tensor products
)"
#endif
R"(For finding faults:
  --watch-load    print what memory is free while loading
  --solid         give hollow buffers all their memory
  --no-fuse       launch small kernels one by one
  --plain-rounds  sum-checks and folds take no short cuts on the exact function's codes
  --one-track     nothing runs aside
  --no-wait       no kernel waits for the host or for another card
  --strict        treat a toy like a real program; a test build refuses it, so servers give it
For toys, runs without --keep and builds with TESTING=1 only:
  --test-keys, --trace FILE, --last-sums FILE, --dump LINE, --replay DIR: see cpu/TRACE.md; with --live 1 only unknown calls are replayed
  --profile FILE  where the first card's time goes in the last batch, or with --defer in the one before
  --redraw 0|1    draw all masks, tails, salts and filler again on the host, and write no proof if they differ
  --wipe 0|1      clear cards and host after each proof; both are on if the kept key's streams are keyed
  --balance 1, --boxes 1: print sums and sizes of numbers
  --constants     at the end, show what the kernels' constants take
)"
#ifdef LONG
R"(  --mend          with --replay and --live 1: the known calls' results are traced and then replaced
  --gaps FILE     each row's logit of the next token, its noise and the best noisy logit go to FILE.SLOT.CARD
  --soil          every buffer begins its life full of dirt
  --ahead [CALL]  if another batch waits, run its first pass at the handover, or what comes before this call; its refusals count against this batch
)"
#endif
#ifdef CHAIN
R"(  --from N        batches before number N are blind; for timing
  --say 1         print each card's time in the chain's sums
)"
#endif
R"(The variable PROVE_BESIDE holds the GB that another program keeps on each card, which come off --room (a fit has counted them). --rest is then 2.5 under that, unless given.
Outputs must be new or empty, unless the variable PROVE_REPLACES is set.
If the variable PROVE_DEADLINE holds a Unix time, the prover then lets its kernels finish and gives up.
Exit codes: 2 a wrong call, 3 a check sum doesn't fit, 4 the check refuses, 5 a proof was dropped, 8 the heap is full, 9 a row is refused,
10 the machine lacks room, 11 the tails are used up, 12 a key file is in doubt, 13 not all is wiped, 14 the draws differ, 15 a signal stopped it.)";

Program &program = *new Program;
std::map<std::string, std::string> options;
thread_local Line *currentLine;

static std::vector<int> devices;  // by card
static volatile u32 *fault;

static std::atomic<bool> failed, moreMayCome;
static std::atomic<int> batches, sleepAt = -1;  // that have come, and that came ahead of the last "sleep"
static bool another, foreseen;    // whether the next batch was waiting when this one began, and this one at the one before
static bool fresh;                // whether the cards' memory was empty
static Digest proofKey;
static Order thisOrder;
static std::deque<Order> orders;  // that wait
static std::mutex ordering;
static std::future<double> saving;
static thread_local std::vector<std::function<void()>> endings;

static auto &registry() {
  static std::map<std::string, std::map<Domain, Prepare>> all;
  return all;
}

bool registerInstruction(const std::string &name, Prepare prepare, Domain domain) {
  if (!registry()[name].emplace(domain, prepare).second) fail("%s is defined twice", name.c_str());
  return true;
}

double now() { return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count(); }

static char *arenas[MAX_CARDS];
Mapped mapped[MAX_CARDS];

static bool wiping, loaded;  // the latter: sizes and names of the model may be known
static std::atomic<int> launching;  // cards' threads that may still start kernels
static thread_local bool launches;

bool mayLaunch(bool now) {
  const bool before = std::exchange(launches, now);
  launching += now - before;
  if (now && failed) fail("stopped");
  return before;
}

bool isToy() { return program.header["toy"].flag(); }

bool testBuild() {
#ifdef TESTING
  return true;
#endif
  return false;
}

bool marksKeys() { return given("mark") ? options["mark"] != "none" : !testBuild(); }
bool refusesMarked() { return testBuild() && !isToy(); }

bool doorsOpen() {
  return testBuild() || (!given("strict") && (isToy() || !(given("keep") || given("second") || runInstead)));
}

bool talks() { return doorsOpen() || given("verbose") || given("memory"); }

// The lock is kept, so that the queue stays as it is. A thread that crashed may hold it.
static void wipeSeeds() {
  for (int wait = 0; !ordering.try_lock() && wait < 100; wait++) usleep(1000);
  explicit_bzero(&proofKey, sizeof proofKey), explicit_bzero(&thisOrder.seed, sizeof(Digest));
  for (Order &waits : orders) explicit_bzero(&waits.seed, sizeof(Digest));
}

// With the weights, as far as the cards still answer. No kernel may find its lists wiped.
static bool wipeAll() {
  if (!wiping) return true;
  for (int wait = 0; launching && wait < 10000; wait++) usleep(1000);
  const bool still = !launching;
  bool all = still;
  for (size_t k = 0; k < devices.size() && still; k++)
    cudaSetDevice(devices[k]), cudaDeviceSynchronize(), arenas[k] && (clearHollow(arenas[k], false), cudaMemset(arenas[k], 0, program.arenaBytes)),
        wipeAllocated(devices[k]), all &= !cudaDeviceSynchronize();
  wipeAtExit(), wipeSeeds();
  if (!all) fputs("not all wiped\n", stderr);
  return all;
}

static const char *nextStep(int code) {
  if (runInstead && code != WRONG_CALL && code != NOT_WIPED) return "The writer has stopped. Replies that had ended are written.";
  switch (code) {
    case WRONG_CALL: return "Nothing has run.";
    case SUM_DOES_NOT_FIT: return "No proof was written. Check sums fit whatever the texts, so this is a fault. Prove the batch again, and run prove --test-cards if it comes again.";
    case CHECK_FAILS: return "The proof is withheld. Prove the batch again, alone. If that fails too, run prove --test-cards.";
    case HEAP_IS_FULL: return "No proof was written. Prove the batch again with --host-heap 64.";
#ifdef CHAIN
    case ROW_REFUSED: return "No proof was written. The total program proves this request.";
#endif
    case NO_ROOM: return "No proof was written. Start again when other programs have given that back.";
    case TAILS_ARE_USED: return "No proof was written. Make a new copy and link it (plan/link.py), then prove the batch again.";
    case KEY_IN_DOUBT: return "Nothing was shown under this key. Prove no more with it until you know why; a new copy with a link (plan/link.py) is the safe way on.";
    case NOT_WIPED: return "The cards may still hold secrets. Run prove --test-cards, or reset them, before anyone else uses them.";
    case STOPPED: return "No proof was written for this batch. Prove it again.";
    case DRAWS_DIFFER: return "The proof is withheld. A card or the memory is at fault, so run prove --test-cards.";
    default: return "No proof was written for this batch. If the line above names a file or an option, mend that. Otherwise start once more, and run prove --test-cards if it comes again.";
  }
}

void fail(const char *format, ...) {
  mayLaunch(false);
  if (fault && failCode == 1 && cudaPeekAtLastError() == cudaErrorMemoryAllocation) failCode = NO_ROOM;
  if (failed.exchange(true))
    for (;;) pause();
  const bool open = !loaded || talks() || !strchr(format, '%') || !strncmp(format, "%s:%d:", 6) || !strncmp(format, "a ", 2);  // These hold fixed words.
  va_list args;
  va_start(args, format);
  static char said[1 << 14];
  const int at = currentLine && talks() ? snprintf(said, 99, "line %d (%.60s): ", currentLine->number, currentLine->op.c_str()) : 0;
  open ? vsnprintf(said + at, sizeof said - 100, format, args) : snprintf(said + at, sizeof said - 100, "%s (--verbose fills this in)", format);
  for (char *p = said; !open && (p = strchr(p, '%')); *p = '?') {
    const char *rest = p + strcspn(p, "cdfsu") + 1;
    memmove(p + 1, rest, strlen(rest) + 1);
  }
  std::replace_if(said, said + strlen(said), [](u8 x) { return (x < 32 && x != '\n') || x > 126; }, '?');
  pollfd error{2, POLLOUT};
  const bool heard = poll(&error, 1, 0) && write(2, said, std::min<size_t>(strlen(strcat(said, "\n")), PIPE_BUF)) > 0;  // The wipe waits for no reader.
  const u32 code = !fault ? 0 : *fault == ~1u && heapFills[1].peak() ? HEAP_IS_FULL : *fault % 256;  // A card that spills falls behind.
  if (fault) {
    *fault = ~0u;  // releases kernels that wait
    std::thread([] { sleep(120), wipeSeeds(), fputs("this takes long; only the seeds are wiped so far\n", stderr); }).detach();
    usleep(100000);
    for (int device : devices) cudaSetDevice(device), cudaDeviceSynchronize();
  }
  const bool wiped = wipeAll();
  fflush(nullptr);
  if (!heard || strlen(said) > PIPE_BUF) fprintf(stderr, "%s\n", said);
  const int told = !wiped ? NOT_WIPED : failCode == DRAWS_DIFFER ? failCode : code == SUM_DOES_NOT_FIT || code == CHECK_FAILS || code == HEAP_IS_FULL || code == ROW_REFUSED ? code : failCode;
  fprintf(stderr, "%s\n", nextStep(told));
  Pinning::unwanted = true, releaseRooms(true);
  _exit(stopPinners() ? told : NOT_WIPED);
}

Marks *marks;
int lastDropped = -1;
static std::vector<std::string> windowed;
static bool dropped;

u32 markFor(const std::string &buffer) {
  static std::mutex turn;
  std::lock_guard lock(turn);
  windowed.push_back(buffer);
  return windowed.size();
}

// Clears the marks, and lists them as card:span:buffer.
static std::string takeMarks() {
  std::string list;
  for (int card = 0; card < program.cards; card++)
    for (int span = 0; span < Marks::SPANS; span++)
      if (u32 mark = marks->spans[card][span]) list += " " + std::to_string(card) + ":" + std::to_string(span) + ":" + windowed[mark - 1];
  memset((void *)marks, 0, sizeof *marks);
  return list;
}

void checkDeadline() {
  static const time_t deadline = getenv("PROVE_DEADLINE") ? atol(getenv("PROVE_DEADLINE")) : 0;
  if (deadline && time(nullptr) > deadline) fail("PROVE_DEADLINE has passed");
}

static void checkFault() {
  checkDeadline();
  if (!*fault) return;
  if (*fault == SUM_DOES_NOT_FIT) fail("a check sum doesn't fit");
  if (const u32 code = *fault; code % 256 == HEAP_IS_FULL && code / 256 < heapUsers.size())
    fail("so many numbers are long that the call that writes %s needs a larger --heap", heapUsers[code / 256].c_str());
  if (*fault == CHECK_FAILS) fail("the verifier would refuse this proof");
#ifdef CHAIN
  if (*fault == ROW_REFUSED) fail("this program refuses a row (functions/far/FUNCTION.md, section 2)");
  if (*fault == 0x22 || *fault == 0x24) fail("a card rounds otherwise than an H100, or is at fault, so it proves no long request in bf16 (prover/chain/CUTLASS.md)");
#endif
  if (*fault == ~1u) fail("a card has waited too long at a barrier, at this line or an earlier one");
  if (*fault == 0x701) fail("a card's check sums waited a second for a copy; a checker, or another program on that card, can cause this");
  fail("a kernel stopped the prover with code %u, at this line or an earlier one", *fault);
}

void checkHealth(Card &c, double since) {
  checkFault();
  if (cudaError_t e = cudaStreamQuery(c.stream); e != cudaErrorNotReady) CUDA(e);
  if (now() - since > (c.batch < 0 ? 1800 : c.mayWait ? 120 * patience() : 1800)) {
    if (heapFills[1].peak()) *fault = ~1u;  // as for a barrier
    fail("card %d has waited too long", c.id);
  }
}

std::string Card::option(const std::string &name, const std::string &missing) const {
  auto found = options.find(name);
  return found == options.end() ? missing : found->second;
}

std::string Card::path(const std::string &name) const {
  std::string value = option(name);
  size_t mark = value.find('%');
  return mark == value.npos ? value : value.replace(mark, 1, std::to_string(batch));
}

std::pair<int, int> Card::life(const Buffer *b) const {
  const Block &block = b ? *static_cast<const Block *>(b) : currentLine->ownScratch();
  return {block.first, block.last};
}

void Card::atEnd(std::function<void()> join) { endings.push_back(std::move(join)); }

void Card::hostBarrier() {
  static struct alignas(64) {
    std::atomic<u64> count;
  } arrived[MAX_CARDS];
  u64 mine = arrived[id].count + 1;
  arrived[id].count.store(mine, std::memory_order_release);
  for (int k = 0; k < cards; k++) spinUntil(*this, [&] { return arrived[k].count >= mine; });
}

static Digest newKey(u8 testByte) {
  Digest key;
  memset(&key, testByte, sizeof key);
  if (!given("test-keys")) REQUIRE(getrandom(&key, sizeof key, 0) == sizeof key);
  return key;
}

// Setup and proofs share this key, so it stays beside the commitments.
static Digest weightsKey(const std::string &folder, const char *keep = "keep") {
  const Digest key = newKey(2 + (given(keep) && std::filesystem::exists(options[keep] + folder + "/master")));
  if (given("test-keys") || !given(keep)) return key;
  makeFolder(options[keep]);
  return openKey(options[keep] + folder + "/key", key);
}

static const Digest &lasting(const Card &c, const Digest &key) {
  Digest *kept = new Digest(key);
  lockInMemory(kept, sizeof key), wipeOnHost(c, kept, sizeof key, false);
  return *kept;
}

const Order &order() { return thisOrder; }

static Order readAhead;

std::shared_ptr<const Octets> requestsOf(const Card &c) {
  if (thisOrder.batch == c.batch && thisOrder.requests) return thisOrder.requests;
  static std::mutex reading;
  const Waiting waiting;
  const std::lock_guard lock(reading);
  if (readAhead.batch != c.batch || !readAhead.requests) readAhead = {.batch = c.batch, .requests = std::make_shared<const Octets>(given("requests") ? File(c.path("requests")).all() : "")};
  return readAhead.requests;
}

Octets keyMaterial(const Card &c, const Order &order, const Digest &weights, const Digest &second, const Digest &requests) {
  return octets(order.seed) + octets(weights) + octets(second) + octets(requests) + program.plan + "0";
}

static void unused(const std::string &path, int code = WRONG_CALL) {
  if (struct stat x; !getenv("PROVE_REPLACES") && !lstat(path.c_str(), &x) && S_ISREG(x.st_mode) && x.st_size)
    failCode = code, fail("a file is there already: %s", path.c_str());
}

// The same seed gives the same proof again, but only on the same copy, plan and requests.
static void takeOrder(const Card &c) {
  for (auto name : {"proof", "receipts", "openings", "layout"})
    if (c.path(name) != c.option(name)) unused(c.path(name), c.batch ? 1 : WRONG_CALL);
  thisOrder = {};
  if (std::lock_guard lock(ordering); orders.size()) thisOrder = orders.front(), explicit_bzero(&orders.front().seed, sizeof(Digest)), orders.pop_front();
  if (!memcmp(&thisOrder.seed, (char *)&thisOrder.seed + 1, sizeof(Digest) - 1)) thisOrder.seed = newKey(1);
  if (given("test-keys")) thisOrder.seed = newKey(1);
  thisOrder.requests = requestsOf(c), thisOrder.batch = c.batch, readAhead = {};
  const Digest second = given("second") ? c.key("weights2") : Digest{};
  proofKey = given("test-keys") ? thisOrder.seed : digestOf(keyMaterial(c, thisOrder, c.key("weights"), second, digestOf(*thisOrder.requests)), TAG_NAME);
}

Digest Card::key(std::string_view name) const {
  const Waiting waiting;  // for a card that opens the key, and may fail
  if (name.ends_with('2')) {
    auto secret = [](const Digest &key) {
      const Digest known = digestOf("published", TAG_FILE);
      if (!memcmp(&key, &known, sizeof key) && !isToy() && !program.header["safeguard"].text.starts_with("root: ")) fail("the published key hides no safeguard");
      return key;
    };
    if (!given("second")) return secret(key(name.substr(0, name.size() - 1)));
    static const Digest *second[] = {&lasting(*this, weightsKey("", "second")), &lasting(*this, weightsKey("/master", "second"))};
    static const bool apart = given("test-keys") || [&] {
      Digest all[] = {*second[0], *second[1], key("weights"), {}};
      if (const std::string path = keyPath("master"); std::filesystem::exists(path)) File(path).read(all + 3, sizeof(Digest), 0);
      bool differ = true;
      for (int i : {0, 1})
        for (int k = i + 1; k < 4; k++) differ &= memcmp(all + i, all + k, sizeof(Digest)) != 0;
      return explicit_bzero(all, sizeof all), differ;
    }();
    if (!apart) fail("the second folder has another's key");
    return secret(*second[name == "master2"]);
  }
  if (name == "weights") {
    static const Digest &key = lasting(*this, weightsKey(""));
    return key;
  }
  if (name == "master") {
    static const Digest &key = lasting(*this, weightsKey("/master"));
    const Digest own = this->key("weights");
    if (!given("test-keys") && !memcmp(&key, &own, sizeof key)) fail("this folder has its master's key; run the setup in an empty one");
    return key;
  }
  if (name != "proof" || batch < 0) fail("the keys are \"weights\", \"master\" and, in a step only, \"proof\"");
  return proofKey;
}

bool keyed(std::string_view name) {
  auto says = [](const std::string &folder, const char *keep = "keep") {
    const std::string path = options[keep] + folder + "/key";
    return std::filesystem::exists(path) ? saysKeyed(path) : !given("test-keys");
  };
  static const bool own = given("keep") && says(""), master = given("keep") && says(std::filesystem::exists(options["keep"] + "/master") ? "/master" : "");
  if (static const bool apart = given("second"), second[] = {apart && says("", "second"), apart && says("/master", "second")};
      apart && name.ends_with('2'))
    return second[name == "master2"];
  return name.starts_with("weights") ? own : name.starts_with("master") ? master : true;
}

Secrets Card::secrets(std::string_view name, u64 label, u64 card) const {
  const Digest k = key(name);
  return {keyed(name) ? Secrets::behind(k) : Blake{{k.w[0], k.w[1], k.w[2], k.w[3]}}, label, card, keyed(name)};
}

Step prepareOp(Card &c, const std::string &op, const Json &j) {
  if (!registry().count(op)) fail("unknown instruction %s", op.c_str());
  const auto &kinds = registry().at(op);
  if (kinds.count(FOR_HYBRID) && c.hybrid()) return kinds.at(FOR_HYBRID)(c, j);
#ifdef CHAIN
  if (const Json &out = j[j.has("r") ? "r" : "out"]; kinds.count(IN_G) && c.buffer(out).kind == Buffer::G127) return kinds.at(IN_G)(c, j);
#endif
  if (!j.has("prime") || op == "spread" || op.starts_with("call ")) return kinds.begin()->second(c, j);
  if (!kinds.count(MODULO_Q)) fail("%s can't be late", op.c_str());
  return kinds.at(MODULO_Q)(c, j);
}

static Steps prepare(Card &c, bool sizing) {
  c.sizing = sizing;
  Steps steps, ahead;
  std::function<void(bool)> pass;
  Step join;
  size_t opening = 0;
  char *host = nullptr;
  if (!sizing && program.parkedBytes) host = pinnedRoom(c, program.parkedBytes);
  for (Line &line : program.lines) {
    currentLine = &line, c.scratchUsed = c.apartUsed = 0;
    checkDeadline();
    bool replay = given("replay") && line.op.starts_with("call ") && line.op != "call noise" && line.op != "call fetch" && line.op != "call await" && !line.op.ends_with("park");
#ifdef LONG
    const bool mayReplay = replay;
#endif
    if (given("live") && registry().count(line.op)) replay = false;
    const int index = &line - program.lines.data();
    Step step = replay ? replayed(c, line) : prepareOp(c, line.op, line.json);
    const std::vector<Step> repeats = fillRepeats(c, line, &step);
    if (given("trace")) step = sequence({step, sequence(fillRepeats(c, line))});
    checkFault();
    if (sizing) continue;
    auto move = [&](const Block *b, char *from, char *to) {
      static Line move{.op = "move"};
      const cudaStream_t mainTrack = c.stream;  // What other tracks use never moves.
      if (!from) from = c.arenas[c.id] + b->offsetAt(line.scratch.first - 1);
      if (!to) to = c.arenas[c.id] + b->offsetAt(line.scratch.first);
      steps.emplace_back(&move, [=, &c] {
        CUDA(cudaMemcpyAsync(to, from, roundUp(b->bytes, 256), cudaMemcpyDefault, mainTrack));
      });
    };
    static Line rest{.op = "move"};
    auto start = [&](const Stay *stay, bool down) {
      char *card = c.arenas[c.id] + stay->buffer->offsetAt(line.scratch.first), *there = host + stay->copy->offset;
      steps.emplace_back(&rest, carry(c, stay, down, down ? there : card, down ? card : there, roundUp(stay->buffer->bytes, 256)));
    };
    auto wait = [&](const Stay *stay) { steps.emplace_back(&rest, awaitCarried(c, stay)); };
    if (given("rest")) {
      for (const Stay *stay : line.freed) wait(stay);
    } else {
#ifdef CHAIN  // a stay may use an earlier one's bytes on the host
      for (const Stay *stay : line.sent) move(stay->buffer, nullptr, host + stay->copy->offset);
#else
      for (const Stay *stay : line.sent) move(stay->buffer, nullptr, host + stay->offset);
#endif
    }
    for (const Block *b : line.moved) move(b, nullptr, nullptr);
    if (given("rest")) {
      for (const Stay *stay : line.called) start(stay, false);
      for (const Stay *stay : line.sent) start(stay, true);
      for (const Stay *stay : line.back) wait(stay);
    } else {
#ifdef CHAIN  // a stay may use an earlier one's bytes on the host
      for (const Stay *stay : line.called) move(stay->buffer, host + stay->copy->offset, nullptr);
#else
      for (const Stay *stay : line.called) move(stay->buffer, host + stay->offset, nullptr);
#endif
    }
#ifdef LONG
    auto soil = [&](const Block &b) {
      static Line soil{.op = "soil"};
      if (!b.hollow && b.bytes && b.first && b.first == line.scratch.first && !b.fixed && !line.aside)
        steps.emplace_back(&soil, [at = c.arenas[c.id] + b.offset, n = b.bytes, &c] { c.barrier(), CUDA(cudaMemsetAsync(at, 165, n, c.stream)), c.barrier(); });
    };
    if (given("soil")) {
      for (const Block *b : line.uses) soil(*b);
      for (const Block &b : line.apart) soil(b);
      soil(line.scratch);
    }
#endif
    if (line.op == "call fetch" && line.writes[0]->first < 0) step = nullptr;  // --resident has this file already.
    if (line.op == "call fetch" && step && line.writes[0]->upload != Block::Now) {
      const bool again = line.writes[0]->upload == Block::Ahead;
      if (again) ahead.emplace_back(&line, [step] { another ? step() : void(); });
      step = [step, again] { fresh || (again && !foreseen) ? step() : void(); };
    }
    if (index == program.aheadFrom) steps.insert(steps.end(), ahead.begin(), ahead.end());
    static Line begin{.op = "begin"};
    if (index == program.opening) opening = steps.size();
    if (index == program.opened && program.passFrom > 0) {
      pass = [&c, all = fuse(c, {steps.begin() + opening, steps.end()})](bool early) {
        for (auto &[line, step] : all) currentLine = line, step(), early && line == all[0].first ? wipeUnused(c) : void();
      };
      steps.resize(opening), steps.emplace_back(&begin, [pass] { fresh || !foreseen ? pass(false) : void(); }), join = step;
    }
    if (index == program.passFrom) steps.emplace_back(&begin, [&c, pass] {
      if (another) c.fetch(nullptr, 0, false), c.batch++, pass(true), c.batch--;
    });
    static Line repeat{.op = "repeat"};
    for (const Step &fill : repeats) steps.emplace_back(&repeat, fill);
    spare(c, line, step);
    Step after = given("defer") && given("check") ? postpone(c, line, step) : nullptr;
    if (given("trace") || given("dump")) step = traced(c, line, step);
#ifdef LONG
    if (given("mend") && mayReplay && !replay) step = sequence({step, replayed(c, line)});
#endif
    if (step || line.op != "const") steps.emplace_back(&line, step ? std::move(step) : [] {});  // the same list on all cards
    static Line save{.op = "save"};
    if (after) steps.emplace_back(&save, after);
    if (Step care = careAfter(c, line)) steps.emplace_back(&save, care);
  }
  static Line care{.op = "care"};
  if (join && wipes()) steps.emplace_back(&care, join);
  if (!sizing) steps.emplace_back(&care, careAtEnd(c));
  currentLine = nullptr;
  return steps;
}

// How long this thread has been kept from its CPU, in ms.
static double timeStolen() {
  double running = 0, waiting = 0;
  std::ifstream("/proc/thread-self/schedstat") >> running >> waiting;
  return waiting / 1e6;
}

static void dropProof(const Card &c, const std::string &places) {
  if (saving.valid()) saving.get();
  Waiting{}, drawnAgain(c)();  // It reads the proof.
  SAY("dropped a proof, for values outside their windows at%s\n", places.c_str());
  if (wiping && !(given("defer") && another)) explicit_bzero((char *)proofSoFar().data(), proofSoFar().size());
  dropped = true;
}

// A helper ends the proof's check and writes it during the next batch, which can't end before that.
static void saveProof(Card &c, const std::string &path, std::string_view bytes, bool trial, Step check) {
  if (saving.valid()) saving.get();
  saving = std::async(std::launch::async, [=, &c, start = now()] {
    c.pinHelper();
    check(), checkFault();
    if (!(std::ofstream(anew(path), std::ios::binary) << (trial ? hex(tagged(Octets(bytes), TAG_FILE)) : bytes) << std::flush))
      fail("can't write %s", path.c_str());
    if (wiping) explicit_bzero((char *)bytes.data(), bytes.size());
    SAY("wrote %s\n", path.c_str());
    return now() - start;
  });
}

static void prove(Card &c, const Steps &steps, bool profile) {
  static std::atomic<double> stolen;
  double stolenBefore = timeStolen(), start = now(), clock = start;
  restartTranscript(c), careBefore(c);
  for (auto &[line, step] : steps) {
    currentLine = line;
    step();
    if (c.id == 0 && !profile) clock += line->hostTime = now() - clock;
    if (cudaError_t e = cudaGetLastError(); e != cudaErrorNotReady) CUDA(e);
    checkFault();
  }
  currentLine = nullptr;
  CUDA(cudaStreamSynchronize(c.stream));
  clock = now();
  mayLaunch(false);  // A helper that has failed never ends.
  for (auto &join : endings) join();
  mayLaunch(true);
  endings.clear();
  checkFault();
  stolen += timeStolen() - stolenBefore;
  drawAgain(c), c.hostBarrier(), wipe(c, another), mayLaunch(false);
  if (c.id) return;
  if (wiping && !another) explicit_bzero(&proofKey, sizeof proofKey), explicit_bzero(&thisOrder.seed, sizeof(Digest)), thisOrder.requests = nullptr;
  static std::function<void()> saveDeferred;
  if (saveDeferred) saveDeferred();
  saveDeferred = [&c, path = c.path("proof"), bytes = proofSoFar(), check = given("thin-check") ? thinCheck(c) : takePostponed(), drawn = drawnAgain(c), trial = thisOrder.trial] {
    saveProof(c, path, bytes, trial, [=] { drawn(), check(); });
  };
  if (marks->any) dropProof(c, takeMarks()), saveDeferred = nullptr, lastDropped = c.batch;
  if (saveDeferred && !c.deferring) saveDeferred(), saveDeferred = nullptr;
  SAY("batch %d: %.3f ms, %zu bytes (%.1f ms after the last line; the cards' threads lost their CPUs for %.1f ms)\n", c.batch,
         (now() - start) * 1e3, proofSoFar().size(), (now() - clock) * 1e3, stolen.exchange(0));
}

static void drive(int id) try {
  double start = now();
  pinDriver(id);
  CUDA(cudaSetDevice(devices[id]));
  Card &c = *new Card{.id = id, .cards = program.cards, .mayWait = !given("no-wait"), .batch = -1, .fault = fault};
  int least, greatest;
  CUDA(cudaDeviceGetAttribute(&c.sms, cudaDevAttrMultiProcessorCount, devices[id]));
  CUDA(cudaDeviceGetStreamPriorityRange(&least, &greatest));
  CUDA(cudaStreamCreateWithPriority(&c.stream, cudaStreamNonBlocking, greatest));
  for (const std::set all(devices.begin(), devices.end()); int other : all)
    if (id < std::ssize(all) && other != devices[id]) CUDA(cudaDeviceEnablePeerAccess(other, 0));

  // Between two barriers, on card 0 alone.
  auto once = [&](auto action) {
    c.hostBarrier();
    if (id == 0) action(), Waiting{}, fflush(nullptr);
    c.hostBarrier();
  };

  static std::atomic<bool> ready;
  if (!id && given("watch-load")) watchLoad(std::set(devices.begin(), devices.end()).size(), ready);
  std::ranges::fill(c.arenas, (char *)(1ull << 62));
  prepare(c, true);
#ifdef LONG
  if (!given("memory")) pinGarage(c);
#endif
  if (!given("memory") && given("pin")) pinWeights(c);
  std::erase_if(c.slots, [](auto &slot) { return slot.first.first; });
  CUDA(cudaDeviceSynchronize());
  static size_t arenaBytes;
  static std::atomic<bool> planned;  // The search may be long, so the others sleep.
  c.hostBarrier();
  if (id) planned.wait(false);
  else program.planMemory(given("memory")), planned = true, planned.notify_all();
  once([&] {
    arenaBytes = program.arenaBytes;
    TELL("%zu instructions, %.2f GB a card\n", program.lines.size(), program.arenaBytes / 1e9);
    if (now() > start + 5) printf("placed after %.1f s\n", now() - start);
  });
#ifdef LONG
  placed(c);
#endif
  if (given("memory")) return;
  size_t free = 0, total;
  if (given("late")) {
    Pinning::await();
    once([&] { printf("ready in %.1f s\n", now() - start); });
    while (moreMayCome && !batches) usleep(1000);
    if (!batches) return;
    start = now();
  }
  auto takeArena = [&] {
    size_t wanted = arenaBytes + hollowBytes * !given("fit");
#ifdef LONG
    wanted += neededBeside(c);
#endif
    free = given("late") ? 0 : wanted;
    for (double since = now(); free < wanted && now() < since + 60; usleep(10000), checkFault()) CUDA(cudaMemGetInfo(&free, &total));  // Another program may be leaving.
    for (double since = now(); !doorsOpen() && program.cards <= std::ssize(std::set(devices.begin(), devices.end())) && cardIsShared(); usleep(10000), checkFault())
      if (now() > since + 60) fail("a card is in use by another program; see PROVE_BESIDE");
    if (free < wanted) failCode = NO_ROOM, fail("a card has only %.1f GB free", free / 1e9);
    mapped[id].beyond = hollowAddresses;
    if (given("sleeps") || (hollowAddresses && pinsAreReal)) arenas[id] = mapped[id].take(devices[id], arenaBytes, {devices.begin(), devices.end()});
    else CUDA(cudaMalloc(&arenas[id], arenaBytes + hollowBytes));
    mapHollow(devices[id], arenas[id], {devices.begin(), devices.end()});
  };
  auto clearArena = [&] { CUDA(cudaMemsetAsync(c.arenas[id], 0, arenaBytes, c.stream)), CUDA(cudaDeviceSynchronize()); };
  takeArena();
  c.hostBarrier();
  CUDA(cudaMemsetAsync(arenas[id], given("last-sums") ? 0x5a : 0, arenaBytes, c.stream));
  CUDA(cudaMemsetAsync(arenas[id], 0, CONTROL_BYTES, c.stream));
  CUDA(cudaStreamSynchronize(c.stream));
  openTranscript(c);
  c.hostBarrier();
  std::ranges::copy(arenas, c.arenas);
  auto arranged = [&](Steps &all) -> Steps & { return *new Steps(given("no-fuse") || given("trace") || given("dump") ? all : fuse(c, all)); };
  Steps &steps = *new Steps(prepare(c, false)), &early = *new Steps(given("defer") ? steps : Steps());
  std::erase_if(early, [](auto &step) { return step.first->json["late"].flag(); });
  Steps &whole = arranged(steps), &prompt = arranged(early);
  const std::vector<Step> fills = std::exchange(c.fills, {});
#ifdef LONG
  pinGarage(c), awaitGarage(c);
#endif
  awaitRooms();
  CUDA(cudaDeviceSynchronize());
  CUDA(cudaMemGetInfo(&free, &total));
#ifdef LONG
  allLoaded(c, free);
#endif
  once([&] { printf("loaded in %.1f s", now() - start), TELL(", %.2f GB are left", free / 1e9), managedBytes ? TELL(", of which folds may take %.2f", managedBytes / 1e9) : void(), puts(""), startSearchers(), ready = true; });
  if (runInstead) {
    once([] { fresh = true; });
    for (const Step &fill : fills) fill();
    return mayLaunch(true), runInstead(c, steps), (void)mayLaunch(false);
  }

  for (c.batch = 0;; c.batch++) {
    static bool profile, waits;
    while (moreMayCome && c.batch == batches && c.batch != sleepAt) usleep(1000);
    const bool sleeps = c.batch == sleepAt;
    if (sleeps) {
      start = now(), mayLaunch(true);
      CUDA(cudaDeviceSynchronize());
      once([] { Waiting{}, saving.valid() ? saving.wait() : void(); });
      clearArena(), clearHollow(std::exchange(arenas[id], nullptr), true);
      if (given("pin")) hideArena(c);
      mapped[id].release(), mayLaunch(false);
      once([&] { SAY("asleep after %.1f s\n", now() - start); });
    }
    while (moreMayCome && c.batch == batches) usleep(1000);
    if (c.batch == batches) break;
    if (c.batch == 1 || (!c.batch && given("pin-first"))) Pinning::await(), once([&] { SAY("all is pinned after %.1f s\n", now() - start); });
    if (sleeps) {
      start = now(), mayLaunch(true);
      takeArena(), clearArena();
      if (given("pin")) showArena(c);
      once([&] { SAY("awake after %.1f s\n", now() - start); });
    }
    once([&] {
      if ((fresh = !c.batch || sleeps)) lastWoken = c.batch;
      takeOrder(c), waits = c.batch + 1 < batches && c.batch + 1 != sleepAt, foreseen = another, another = waits;
      profile = given("profile") && c.batch == std::max(batches - 1 - given("defer"), 0);
      if (profile) startProfile();
    });
    mayLaunch(true), checkFault();
    if (fresh) {
      for (const Step &fill : fills) fill();
      CUDA(cudaStreamSynchronize(c.stream)), c.hostBarrier();
    }
    c.deferring = given("defer") && waits;
    prove(c, c.deferring ? prompt : whole, profile);
    if (const HeapFill *h = heapFills; !id && h[0].room + h[1].room)
      TELL("the fullest heap held %u of %u MB on a card, and %u of %u MB on the host\n", h[0].peak(), h[0].room, h[1].peak(), h[1].room);
    if (profile) once([] { endProfile(options["profile"]); });
  }
  tellCarried(c);
  if (given("last-sums")) traceAll(c);
  if (id) return;
  if (saving.valid()) printf("the last proof took %.1f ms more to write\n", saving.get() * 1e3);
} catch (const std::exception &e) {
  fail("%s", e.what());
}

static void countBatches() {
  std::string line;
  for (char letter; read(0, &letter, 1) > 0;) {
    if (letter != '\n') {
      line += letter;
      continue;
    }
    if (line == "sleep" && given("sleeps")) {
      sleepAt = +batches, line.clear();
      continue;
    }
    Order o{};
    o.trial = line.size() == 70 && line.ends_with(" trial");
    if (line.size() != (o.trial ? 70 : 64) * !line.empty() || std::min<size_t>(line.find_first_not_of("0123456789abcdef"), line.size()) != 64 * !line.empty())
      fail("a line of the input is neither empty nor a seed");
    for (size_t i = 0; i < 32 * !line.empty(); i++) ((u8 *)&o.seed)[i] = std::stoi(line.substr(2 * i, 2), nullptr, 16);
    if (line.size() && !memcmp(&o.seed, (char *)&o.seed + 1, 31) && !given("test-keys")) fail("a seed's bytes are all equal");
    explicit_bzero(line.data(), line.size()), line.clear();
    std::lock_guard lock(ordering);
    orders.push_back(o), lockInMemory(&orders.back(), sizeof o), explicit_bzero(&o.seed, sizeof o.seed), batches++;
  }
  moreMayCome = false;
}

static void refuseTools() {
  for (char **variable = environ; *variable; variable++) {
    const std::string_view all = *variable, name = all.substr(0, all.find('='));
    auto begins = [&](auto words) { return std::ranges::any_of(words, [&](const char *word) { return name.starts_with(word); }); };
    if (begins(std::array{"CUDA_", "CUBLAS_LOG", "CUBLASLT_LOG", "CUDBG", "CUPTI", "LD_PRELOAD", "LD_AUDIT", "NSYS_", "NV_SANITIZER", "NV_COMPUTE_PROFILER", "NVTX_INJECTION"}) &&
        !begins(std::array{"CUDA_VISIBLE_DEVICES", "CUDA_DEVICE_ORDER", "CUDA_DEVICE_MAX_CONNECTIONS", "CUDA_MODULE_LOADING", "CUDA_HOME", "CUDA_PATH", "CUDA_VERSION", "CUDA_CACHE_"}))
      fail("a variable lets tools read this program's memory: %.*s", int(name.size()), name.data());
  }
}

static void checkOptions() {
  lockInMemory(&proofKey, sizeof proofKey), lockInMemory(&thisOrder, sizeof thisOrder);
  for (auto name : {"proof", "receipts", "openings", "layout", "memory", "lives", "dry", "trace", "last-sums", "profile"})
    if (given(name) && name + options[name] != "memory1") unused(options[name]);
  if (given("profile")) unused(options["profile"] + ".lines"), unused(options["profile"] + ".spans");
  auto real = [](auto name) { return given(name) && (holdsRealKey(options[name]) || holdsRealKey(options[name] + "/master")); };
  if (given("test-keys") && (!isToy() || real("keep") || real("second"))) fail("the test keys hide nothing, so they serve only toys");
  if (testBuild()) fputs("This is a test build. Never serve with it.\n", stderr);
  if (testBuild() && given("strict")) failCode = WRONG_CALL, fail("a test build can't be strict");
  if (refusesMarked() && marksKeys()) failCode = WRONG_CALL, fail("a test build marks no real key");
  if (given("second") && !given("keep")) failCode = WRONG_CALL, fail("--second needs --keep");
  auto reads = [](const char *stack) { return std::ranges::any_of(program.lines, [=](const Line &line) { return line.json["stack"].text.ends_with(stack); }); };
  if (given("keep") && !given("second") && !isToy() && reads("weights") && reads("safeguard")) failCode = WRONG_CALL, fail("this program takes --second");
  if (!(given("index") || given("dry") || given("memory") || isToy()) && (reads("index") || program.header.has("index") && program.header["link"].flag())) failCode = WRONG_CALL, fail("this program takes --index");
  if (doorsOpen()) return;
  const std::string_view usage = USAGE, open = usage.substr(0, usage.find("For toys"));
  for (const auto &[name, value] : options) {
    bool known = name == "program" || name == "proof" || name == "thin-check";
    known |= runInstead && usage.find("--" + name, open.size()) == usage.npos;
    for (size_t at = 0; (at = open.find("--" + name, at)) != open.npos; at++)
      known |= !isalpha(open[at + 2 + name.size()]) && open[at + 2 + name.size()] != '-';
    if (!known) failCode = WRONG_CALL, fail("--%s is unknown, or serves tests alone", name.c_str());
  }
  if (program.header["uncertified"].flag() && !isToy()) fail("this program has failed its audit, so its proofs may not hide");
  refuseTools();
  std::ifstream swaps("/proc/swaps");
  if (std::string line; getline(swaps, line) && getline(swaps, line)) {
    if (!given("swap")) fail("this machine has swap, where secrets would stay; see --swap");
    fputs("Nothing has checked that the swap is encrypted.\n", stderr);
  }
}

int main(int argc, char **argv) {
  if (argc > 1 && argv[1] == std::string_view("--version")) return puts(VERSION) < 0;
  const double start = now();
  const bool test = argc > 1 && argv[1] == std::string_view("--test-cards");
  if (argc < 3 && !test) failCode = WRONG_CALL, fail("%s", USAGE);
  if (test) options["test-cards"] = "1";
  else options["program"] = argv[1], options["proof"] = argv[2];
  umask(077);
  auto isOption = [&](int i) { return std::string_view(argv[i]).starts_with("--"); };
  for (int i = 3 - test; i < argc; i++) {
    if (!isOption(i)) failCode = WRONG_CALL, fail("%s", USAGE);
    std::string &value = options[argv[i] + 2];
    value = i + 1 < argc && !isOption(i + 1) ? argv[++i] : "1";
  }
  guardProcess();
  if (given("strict")) refuseTools();  // ahead of the driver
  if (int gpus; test) {
    CUDA(cudaGetDeviceCount(&gpus));
    return testCards(std::min(gpus, given("gpus") ? std::stoi(options["gpus"]) : MAX_CARDS), given("room") ? std::stod(options["room"]) : 1e4);
  }
#ifdef LONG
  readFit();
#endif
  if (given("pin") && !given("ask")) startPinners(), pinnerBytes = 4.5e8;
  setenv("CUDA_MODULE_LOADING", "LAZY", 0);  // All kernels at once would take the cards' memory.
  setenv("CUDA_DEVICE_MAX_CONNECTIONS", "32", 0);
  watchSignals();  // the first thread

  // These tools run one kernel at a time.
  for (char **variable = environ; *variable; variable++)
    if (std::string_view v = *variable; v.starts_with("NV_SANITIZER") || v.starts_with("NV_COMPUTE_PROFILER")) options["no-wait"] = "1";
  // The cards wake up while the program is read.
  int gpus;
  const int most = given("gpus") ? std::stoi(options["gpus"]) : MAX_CARDS;
  std::thread waking([&] {
    std::string header;
    if (std::filesystem::is_regular_file(argv[1])) std::getline(std::ifstream(argv[1]), header);
    const size_t at = header.find("\"cards\":");
    CUDA(cudaGetDeviceCount(&gpus));
    gpus = std::min(gpus, most);
    std::vector<std::jthread> threads;
    for (int k = 0; k < std::min(gpus, at == header.npos ? 0 : atoi(&header[at + 8])); k++) threads.emplace_back([k] { CUDA(cudaInitDevice(k, 0, 0)); });
  });
  moreMayCome = given("batches") && options["batches"] == "-";
  batches = moreMayCome || given("dry") ? 0 : given("batches") ? std::stoi(options["batches"]) : 1;
  if (moreMayCome) std::thread(countBatches).detach();
#ifdef LONG
  if (given("ask")) waking.join(), checkCards(gpus);
#endif
  program.read(argv[1]);
  checkOptions(), loaded = true, wiping = wipes() || runInstead;
  if (given("park") || given("rest")) program.parkOver = std::stod(options[given("rest") ? "rest" : "park"]) * 1e9;

  setlinebuf(stdout);
  const double read = now();
  waking.join();
  const double awake = now();
#ifdef LONG
  checkCards(gpus);
#endif
  if (gpus < program.cards) options["no-wait"] = "1";
  for (int k = 0, shift = given("shift") ? std::stoi(options["shift"]) : 0; k < program.cards; k++)
    devices.push_back((k + shift) % std::min(gpus, program.cards));
  for (int device : devices)
    if (int on; !doorsOpen() && (cudaDeviceGetAttribute(&on, cudaDevAttrEccEnabled, device) || !on)) fail("a card has ECC off");
  if (!given("dry")) dealCpus(devices);
  CUDA(cudaHostAlloc((void **)&fault, 4, cudaHostAllocPortable));
  CUDA(cudaHostAlloc(&heapFills, sizeof(HeapFill[2]), cudaHostAllocPortable)), memset((void *)heapFills, 0, sizeof(HeapFill[2]));
  CUDA(cudaHostAlloc((void **)&marks, sizeof *marks, cudaHostAllocPortable));
  *fault = 0, memset((void *)marks, 0, sizeof *marks);

  std::vector<std::thread> threads;
  for (int k = 0; k < program.cards; k++) threads.emplace_back(drive, k);
  for (std::thread &thread : threads) thread.join();
  const bool wiped = wipeAll();
  const double done = now();
  Pinning::unwanted = true, Pinning::await();
  if (const bool gone = dismissPinners(); releaseRooms(false), !gone) fflush(nullptr), _exit(NOT_WIPED);
  threads.clear();
  for (int k = 0; k < program.cards; k++) threads.emplace_back([k] { cudaSetDevice(devices[k]), cudaDeviceSynchronize(), hollowAddresses || cudaFree(arenas[k]); });
  for (std::thread &thread : threads) thread.join();
  const double reset = now();
  const bool stopped = stopPinners();
  if (now() > start + 20) printf("read after %.1f s, awake %.1f, done %.1f, cards given back %.1f, pinners gone %.1f\n", read - start, awake - start, done - start, reset - start, now() - start);
  return !wiped || !stopped ? NOT_WIPED : dropped ? 5 : 0;
}
