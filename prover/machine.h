// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// What an instruction sees of the machine (spec/MACHINE.md).
//
// One thread drives each card, and all threads run the same program. An instruction is a function that does its
// thinking once, at load, and returns the step to run in every batch:
//
//   INSTRUCTION(eq) {                                   // has Card &c and const Json &j
//     Fe *out = c.at<Fe>(j["out"]), *r = c.at<Fe>(j["r"]);
//     i64 n = j["n"].num();
//     return [=, &c] { eqKernel<<<ceilDiv(n, 256), 256, 0, c.stream>>>(out, r, n); };
//   }
//
// Loading goes through the program twice, in order. The first pass (c.sizing) only collects the requests for memory:
// its addresses are aligned like the real ones but lead nowhere, and its steps are dropped.
#pragma once
#include <cuda_runtime.h>

#include <algorithm>
#include <functional>
#include <map>
#include <memory>
#include <typeindex>

#include "bf16.h"
#include "field.h"
#include "hash.h"
#include "json.h"

constexpr int MAX_CARDS = 8, TRACKS = 4;

// Prints the message and the current line of the program, lets the cards drain, and exits.
[[noreturn]] void fail(const char *format, ...) __attribute__((format(printf, 1, 2)));
// A condition on the program, its files, the options or the machine.
#define REQUIRE(x) ((x) ? (void)0 : fail("%s:%d: this prover needs %s, which doesn't hold here", __FILE__, __LINE__, #x))
#define CUDA(...) checkCuda((__VA_ARGS__), __FILE__, __LINE__)
inline void checkCuda(cudaError_t e, const char *file, int line) {
  if (e != cudaSuccess) fail("%s:%d: %s", file, line, cudaGetErrorString(e));
}

HD constexpr i64 ceilDiv(i64 a, i64 b) { return (a + b - 1) / b; }
HD constexpr i64 roundUp(i64 a, i64 b) { return ceilDiv(a, b) * b; }
HD constexpr int ceilLog2(i64 n) {
  int bits = 0;
  while ((1ll << bits) < n) bits++;
  return bits;
}

// Every card holds its own copy of a shared buffer. Buffers start and end on multiples of 256 bytes.
struct Buffer {
  enum Kind { Field, Int, Planes, List, Bits, Ext, G127, Raw, Tree, Matrix } kind;
  std::string name;
  i64 n;
  int digits;
  bool each;
  size_t bytes, offset;
  Bf16 bf16;  // with it, digits is 1
  bool sloped;  // a summand with "slopes" reads it
  const Json *leavesOf = nullptr;  // a line "trees" whose leaves these are; they aren't written, but read by their wires
  std::shared_ptr<const struct Units> units;  // With these, n counts only the entries that are held.

  int entryBytes() const { return kind == Field || kind == G127 || kind == Bits ? 16 : kind == Ext ? 8 : kind == Planes || kind == List ? 4 : bf16 ? 2 : 1; }
};

struct View {
  const Buffer *b;
  i64 o, c, ls;
  std::vector<i64> s;       // may be shorter than the dims
  std::shared_ptr<View> l;  // null without a list
  void *p;                  // entry o + c * card on this card (an int's lowest digit, a column of bits)
  const Json *form = nullptr;  // if the buffer is lazy, its line "values" or its entry of "coded"; p then leads nowhere

  i64 stride(size_t dim) const { return dim < s.size() ? s[dim] : 0; }
  bool dependsOnCard() const { return b->each || c || (l && l->dependsOnCard()); }
};

// One address on every card.
template <class T> struct Peers {
  T *p[MAX_CARDS];
};

// The quick way from a kernel to the host: write data, then post.
struct Mail {
  static constexpr int CAPACITY = 4096;
  Fe *data;  // in host memory
  volatile u64 *flag;
  u64 ticket;

#ifdef __CUDACC__
  // One thread calls this, after the writes (and after a __syncthreads, if other threads made them).
  __device__ void post() const {
    __threadfence_system();
    *flag = ticket;
  }
#endif
};

// Codes for Card::fault that are also the prover's exit codes.
constexpr u32 SUM_DOES_NOT_FIT = 3, CHECK_FAILS = 4, HEAP_IS_FULL = 8, ROW_REFUSED = 9;
inline std::vector<std::string> heapUsers;  // A kernel's HEAP_IS_FULL has one's number in its upper bytes.

// Of the heaps' rings on the cards, and on the host. In MB, for this batch.
inline struct HeapFill {
  volatile u32 room, peaks[MAX_CARDS];

  u32 peak() const { return *std::max_element(peaks, peaks + MAX_CARDS); }
} *heapFills;
// A kernel marks the span of 32 tokens that has a refused row. The batch then runs to its end, which
// finds all such spans and finishes a deferred proof, but its own proof is dropped.
struct Marks {
  static constexpr int SPANS = 1 << 13;
  volatile u32 any, spans[MAX_CARDS][SPANS];
};
extern Marks *marks;                     // in host memory
extern int lastDropped;                  // a batch
u32 markFor(const std::string &buffer);  // never 0

// A call may attach this to an int buffer: the entries and 0 differ by less than 2^bits.
struct EntryRange {
  int bits = 128;
};

struct Card {
  int id, cards;        // this card, and their number
  int sms;              // its multiprocessors
  bool sizing;          // true in the first pass of loading
  bool mayWait;         // whether a kernel may wait for the host or a peer (not on a shared GPU or under a sanitizer)
  int batch;            // counts from 0; -1 while loading
  bool deferring;       // this batch skips the late lines, and the next one finishes its late opens
  int track;            // 0, but for lines that run aside
  cudaStream_t stream;  // that track's, for all its kernels
  volatile u32 *fault;  // a kernel stops the prover by writing a non-zero code here

  const Json &config() const;                                                       // from line 1
  bool toy() const;
  bool hybrid() const { return config().has("sigmoid_keys"); }                       // kinds of layers in bf16
  bool parks() const;
  bool unread(const Json &where) const;  // No later line names this buffer.
  std::string option(const std::string &name, const std::string &missing = "") const;  // --name value
  std::string path(const std::string &name) const;  // an option's value, with the batch's number in place of a %
  void pinHelper() const;  // a helper thread calls this to move to the spare CPUs near this card

  // ---- While loading. "where" is a buffer's name, a spot, a part or a view.
  const Buffer &buffer(const Json &where) const;
  View view(const Json &where) const;
  std::pair<int, int> life(const Buffer *b) const;  // its first and last instruction; for null, those of scratch memory
  template <class T> T *at(const Json &where) const { return (T *)view(where).p; }

  // Memory of this instruction alone, undefined at its start. All cards ask for the same sizes.
  template <class T> T *scratch(size_t n) { return (T *)scratchBytes(n * sizeof(T)); }
  // The same, but not next to the rest. A few gigabytes find room more easily in pieces.
  void *scratchApart(size_t bytes);
  // The kernel may start as soon as the one before allows it, and has to wait for that one by itself.
  void launchEarly(auto kernel, dim3 blocks, dim3 threads, size_t sharedBytes, const auto &...args) const {
    cudaLaunchAttribute early{cudaLaunchAttributeProgrammaticStreamSerialization};
    early.val.programmaticStreamSerializationAllowed = 1;
    cudaLaunchConfig_t config{blocks, threads, sharedBytes, stream, &early, 1};
    CUDA(cudaLaunchKernelEx(&config, kernel, args...));
  }
  // The step's launches as one.
  std::function<void()> recorded(const std::function<void()> &step);
  // Gives a tree or matrix its memory, which lives as long as the buffer. Later instructions find it by at().
  void *hold(const Json &where, size_t bytes);
  // Pinned host memory that kernels can reach, for good.
  void *hostRoom(size_t bytes) const;
  // A read-only copy on the card, for good. Equal contents share one copy.
  template <class T> const T *constant(const T *data, size_t n) { return (const T *)constantBytes(data, n * sizeof(T)); }
  template <class T> const T *constant(const std::vector<T> &v) { return constant(v.data(), v.size()); }
  // For what a block reads once, at its start. In a long program the later ones lie on the host.
  template <class T> const T *jobs(const std::vector<T> &v) { return (const T *)jobBytes(v.data(), v.size() * sizeof(T)); }
  // This card's one T (library handles, tables of roots, pinned memory), made at first use and kept for good.
  // It may call cudaMalloc while loading, in either pass; steps never do.
  template <class T> T &state() { return slot<T>(nullptr); }
  // This card's T that belongs to a buffer, such as the shape of a tree. It is made anew in each pass.
  template <class T> T &attached(const Json &where) { return slot<T>(&buffer(where)); }
  template <class T> T &attached(const Buffer &b) { return slot<T>(&b); }

  // ---- Any time. Buffers and scratch memory lie at the same offsets on all cards, and kernels can reach them.
  template <class T> T *peer(T *p, int card) const { return (T *)((char *)p + (arenas[card] - arenas[id])); }
  template <class T> Peers<T> peers(T *p) const {
    Peers<T> all{};
    for (int k = 0; k < cards; k++) all.p[k] = peer(p, k);
    return all;
  }

  // In a step. The vector is free again at once.
  template <class T> void upload(T *to, const std::vector<T> &from) {
    CUDA(cudaMemcpyAsync(to, from.data(), from.size() * sizeof(T), cudaMemcpyHostToDevice, stream));
  }

  // ---- In a step, together: all cards make the same calls in the same order.
  // Later work on this stream waits for earlier work on all cards' streams; the host goes on. A step that reads
  // or writes its peers' memory needs one before and one after.
  void barrier();
  void hostBarrier();
  // out[i] = the total over all cards of in[i]. Has its barriers; out and in don't overlap.
  void sumOverCards(Fe *out, const Fe *in, i64 n, u128 modulus = fieldSize());
  // The next of a ring of 64 mailboxes, to pass to a kernel.
  Mail mail();
  // Spins until that card has posted. Any thread may wait for any card.
  const Fe *await(const Mail &m, int card);
  // out[i] = the total of data[i] over all cards' mail.
  // Brings bytes to the host after the stream's earlier work: card after card if each, else one copy.
  // Good until the next fetch.
  const u8 *fetch(const void *device, size_t bytes, bool each);

  // ---- The transcript and the proof, also together and with equal bytes. Every thread keeps its own.
  Transcript transcript;
  u64 fillers;  // elements of filler sent so far (spec/HIDING.md)
  void absorb(const void *bytes, size_t n) { transcript.pending.append((const char *)bytes, n); }
  void write(const void *bytes, size_t n);
  void send(const void *bytes, size_t n) { write(bytes, n), absorb(bytes, n); }
  void work(int bits);
  // Skips n bytes of the proof and returns their place in pinned memory, the same for all cards.
  // Threads, kernels or copies may fill them until the batch ends.
  u8 *reserve(size_t n);
  void atEnd(std::function<void()> join);  // runs on this thread when the batch ends; not together
  void help(std::function<void()> job);    // runs on another thread, and is done by then

  Stream coins(u64 first = 0) const { return {transcript.seed, first}; }
  Digest key(std::string_view name) const;  // "proof" (new in every batch) or "weights"
  Secrets secrets(std::string_view name, u64 label = 0, u64 card = 0) const;

  // ---- The runtime's own.
  char *arenas[MAX_CARDS];
  size_t scratchUsed, apartUsed;
  std::vector<std::function<void()>> fills;  // of the buffers that nothing overwrites
  std::map<std::pair<const Buffer *, std::type_index>, std::shared_ptr<void>> slots;
  void *scratchBytes(size_t bytes);
  const void *constantBytes(const void *data, size_t bytes);
  const void *jobBytes(const void *data, size_t bytes);
  template <class T> T &slot(const Buffer *b) {
    auto &p = slots[{b, typeid(T)}];
    if (!p) p = std::make_shared<T>();
    return *(T *)p.get();
  }
};

using Step = std::function<void()>;  // may be empty
std::string folderOf(const Card &c, const std::string &name);  // of a stack's file, with its slash
// Secrets outside the buffers that "random" fills (secrets.cpp). The first and the last are called while loading.
void drawnOnCard(Card &c, const void *bytes, size_t size, u64 label);  // by this line
void drawnOnHost(Card &c, const void *bytes, size_t size, u64 label, u64 first);
Fe nextFiller(Card &c);
void alsoWipe(const Card &c, void *bytes, size_t size, bool ofPass = false);  // after each proof, or before an early pass

using Prepare = Step (*)(Card &, const Json &);
enum Domain { MODULO_P, MODULO_Q, IN_G, FOR_HYBRID };
#ifdef HYBRID
bool registerInstruction(const std::string &name, Prepare prepare, Domain domain = FOR_HYBRID);
#elif defined MOD_G
bool registerInstruction(const std::string &name, Prepare prepare, Domain domain = IN_G);
#else
bool registerInstruction(const std::string &name, Prepare prepare, Domain domain = Domain(DRAWN_PRIME));
#endif

// CALL(rope) serves {"op": "call", "name": "rope", "args": {...}, "bufs": {...}}. A dot in a name is written _.
#define INSTRUCTION(name) REGISTER(prepare_##name, #name)
#define CALL(name) REGISTER(prepare_call_##name, "call " #name)
#define REGISTER(function, name)                                     \
  static Step function(Card &, const Json &);                        \
  static bool known_##function = registerInstruction(name, function); \
  static Step function([[maybe_unused]] Card &c, [[maybe_unused]] const Json &j)

// A function's own ways to do some piece of work, such as a sum. Each may decline, by returning nothing.
template <class Result, class Work> struct Offers {
  static auto &all() {
    static std::vector<Result (*)(Card &, Work)> list;
    return list;
  }
  static Result first(Card &c, Work work) {
    for (auto offer : all())
      if (Result result = offer(c, work)) return result;
    return {};
  }
};
#define OFFER(Result, function, Work, work)                                          \
  static Result function(Card &, Work);                                              \
  static bool known_##function = Offers<Result, Work>::all().emplace_back(function); \
  static Result function(Card &c, Work work)
