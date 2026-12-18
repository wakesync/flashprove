// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The neurons of a layer.
//
// Tables stay on their token's card. A routed token's row visits a card that works its expert, and that card's
// products write their sums straight back.
//
// Without tables, ints_neurons keeps the gates' sums, and ints_activate lays the tables later.
#include <numeric>
#include <utility>

#include "linear.cuh"
#include "update.cuh"

namespace ints::neurons {

constexpr int MAX_EXPERTS = 1152, SHELF = 8;  // In the wide frame an expert is known by the address of its first block.
constexpr int DROPPED = 8;                    // the low planes of a narrow expert's gate, which are laid apart

// ---- From the sums to s, h and the planes

// A cell of a group's curve (settings.py, Steps). A gate's size plus "planes" is what is left of it, with the stages' bits above.
struct alignas(16) Cell {
  int lagAndLift, slope;
  u32 planes[2];
};

template <bool PLANES> DEVICE Cell loadCell(const Cell *p) {
  uint4 w{};
  if (PLANES) w = __ldg((const uint4 *)p);
  else (uint2 &)w = __ldg((const uint2 *)p);
  return {(int)w.x, (int)w.y, {w.z, w.w}};
}

struct alignas(16) Group {
  int gate, cut, half, base;
  int odd, fine, finer, spare;  // fine is what the first bit under the cut adds, and finer has a byte for each of the next four
};

struct Neurons {
  Digits a, b, s, u, h, gateSums;
  u32 *table;
  const Group *groups;
  const Cell *cells;
  int tokens, pitch, groupCount, cellCount, rows, width, left, low, shift;

  // Some of the groups, in rows as long as before.
  Neurons part(int first, int count) const {
    Neurons n = *this;
    for (Digits *x : {&n.a, &n.b, &n.s, &n.u, &n.h, &n.gateSums}) x->p += x->count ? first * GROUP : 0;
    n.table += (i64)first * tokens * rows, n.groups += first, n.cells += first * cellCount, n.groupCount = count;
    return n;
  }
};

// What follows from 16 pairs of sums in one group. The digits' words have BIAS added.
template <bool PLANES, bool NARROW = false> struct Activation {
  u32 h[16], forms[16], s[16], words[2][16];

  template <class Cells> DEVICE Activation(const Neurons &n, Group group, Cells cells, const i32 (&gate)[16], const i32 (&up)[16]) {
    const u64 unit = 1ull << (n.width - n.shift), rounding = (2ull * BIAS + 1) << (n.shift - 1);  // The first is the remainder's lowest plane.
    UNROLL for (int i = 0; i < 16; i++) {
      int x = NARROW ? (i64)gate[i] * group.gate >> DROPPED : gate[i] * group.gate, negative = x >> 31, sign = negative | 1;
      u32 size = x ^ negative;
      const Cell cell = cells(size >> n.low);
      int whole = size >> group.cut, a = (short)(whole - cell.lagAndLift);
      int slope = cell.slope + (negative & group.odd), under = x >> max(group.cut - 5, 0);
      int value = a * slope + sign * (group.half * whole + (cell.lagAndLift >> 16)) + group.base + (under >> 4 & 1) * group.fine;
      value = __dp4a(int((under & 15) * 0x204081 & 0x01010101), group.finer, value);
      u64 product = (i64)value * up[i] + rounding;
      h[i] = __funnelshift_r(product, product >> 32, n.shift), s[i] = value + BIAS, forms[i] = sign * (a + 65536 * slope) + BIAS;
      words[0][i] = (((size + cell.planes[0]) ^ negative) & u32(unit - 1)) + (u32)product * (u32)unit;
      words[1][i] = ((cell.planes[1] ^ negative) & u32((unit - 1) >> 32)) + __funnelshift_rc(product, 0, max(32 + n.shift - n.width, 0)) * max(u32(unit >> 32), 1);
    }
  }
};

// The epilogue of one product for gate and up. The sums go to their rows' homes, where with ADDING they have a plain
// part already, and h stays.
template <bool ADDING, bool NARROW = false> struct Activate {
  static constexpr int RADIX = NARROW ? 128 : 0;
  static constexpr bool TWO_MATRICES = true;
  Neurons n;
  Rows homes;
  Digits h;
  int pitch;  // of h
  bool gateFirst;

  DEVICE auto tile(u32 line, u32 thread) const {
    __shared__ int2 cells[256];
    cells[thread] = __ldg((const int2 *)(n.cells + line / GROUP * n.cellCount + min(thread, n.cellCount - 1)));
    const Group group = n.groups[line / GROUP];
    meetInEpilogue();
    auto cell = [](u32 i) { return Cell{cells[min(i, 255)].x, cells[min(i, 255)].y}; };
    return [=, this](const i32 (&sums)[2][16], const Turn &turn) { some(group, cell, sums, turn); };
  }

  template <class Cells> DEVICE void some(Group group, Cells cells, const i32 (&sums)[2][16], const Turn &turn) const {
    i32 gate[16], up[16];
    UNROLL for (int i = 0; i < 16; i++) gate[i] = gateFirst ? sums[0][i] : sums[1][i], up[i] = gateFirst ? sums[1][i] : sums[0][i];
    const i64 home = (turn.live ? homes.offset(turn.token, n.pitch) : 0) + turn.line, own = (i64)turn.token * pitch + turn.line;
    auto place = [&](int d) { return (uint4 *)(d < 6 ? (d < 3 ? n.gateSums.p : n.u.p) + d % 3 * n.u.n + home : h.p + d % 3 * h.n + own); };
    if constexpr (ADDING) {
      uint4 plain[6] = {};
      UNROLL for (int d = 0; d < 6 && turn.live; d++) plain[d] = __ldcs(place(d));
      turn.back(plain);
      UNROLL for (int i = 0; i < 96; i++) (i < 48 ? gate : up)[i % 16] += (i8)((&plain[i / 16].x)[i / 4 % 4] >> i % 4 * 8) * (1 << i / 16 % 3 * 8);
    }
    uint4 digits[9];
    toThreeDigits(Activation<false, NARROW>(n, group, cells, gate, up).h, digits + 6), toThreeDigits(gate, digits), toThreeDigits(up, digits + 3);
    turn.forth(digits);
    UNROLL for (int d = 0; d < 9; d++) {
      if (turn.live && (d < 6 || h.count)) __stcs(place(d), digits[d]);
    }
    if constexpr (NARROW) {
      u32 tops[16];
      UNROLL for (int i = 0; i < 16; i++) tops[i] = __byte_perm(gate[i] + BIAS, up[i] + BIAS, 0x73);
      toThreeDigits(tops, digits);
      uint4 two[] = {digits[0], digits[1]};
      turn.forth(two);
      if (turn.live) __stcs((uint4 *)(n.gateSums.p + 3 * n.u.n + home), two[0]), __stcs((uint4 *)(n.u.p + 3 * n.u.n + home), two[1]);
    }
  }
};

// Writes the table, and those of a, b, s and h that the call has. A warp takes one group for four tokens.
template <bool PLANES, bool NARROW = false> __global__ void __launch_bounds__(128, 4) activateStored(Neurons n) {
  u32 warp = 4 * blockIdx.x + threadIdx.x / 32, group = warp % n.groupCount, g[16], u[16];
  int token = warp / n.groupCount * 4 + threadIdx.x / 8 % 4;
  i64 at = (i64)token * n.pitch + group * GROUP + threadIdx.x % 8 * 16;
  i32 gate[16], up[16];
  loadBytes(n.gateSums.p + at, n.u.n, 3 + NARROW, g), loadBytes(n.u.p + at, n.u.n, PLANES || n.h.count ? 3 + NARROW : 0, u);
  UNROLL for (int i = 0; i < 16; i++) gate[i] = g[i] - BIAS, up[i] = u[i] - BIAS;
  const u32 firstCell = group * n.cellCount, lastCell = firstCell + n.cellCount - 1;
  __shared__ __align__(16) u32 memory[4][4][264 + NARROW * 4 * DROPPED];
  const int width = n.width + NARROW * DROPPED;
  u32 lane = threadIdx.x % 32, *place = memory[threadIdx.x / 32][lane / 8], *run = place + lane / 2 % 4 * width;
  if constexpr (PLANES && NARROW) {
    UNROLL for (int i = 0; i < 16; i++) g[i] = u8((u32)gate[i] * n.groups[group].gate);
    layRun(run, DROPPED, g), run += DROPPED;
  }
  Activation<PLANES, NARROW> made(n, n.groups[group], [&](u32 i) { return loadCell<PLANES>(n.cells + min(firstCell + i, lastCell)); }, gate, up);

  uint4 digits[4];
  toDigits(made.forms, digits);
  if (n.a.count) __stcs((uint4 *)(n.a.p + at), digits[0]), __stcs((uint4 *)(n.a.p + n.a.n + at), digits[1]);
  if (n.b.count) __stcs((uint4 *)(n.b.p + at), digits[2]);
  storeBytes(n.s.p + at, n.s.n, n.s.count, made.s), storeBytes(n.h.p + at, n.h.n, n.h.count, made.h);
  if (!PLANES) return;

  place[4 * width + lane % 8] = 0;
  layRun(run, n.width, made.words[0]), layRun(run + 32, n.width - 32, made.words[1]);
  sendPlaces(lane % 8 == 0, n.table + ((i64)group * n.tokens + token) * n.rows, place, n.rows);
}

#ifdef LONG
// The same at a copy's places, without the table.
__global__ void __launch_bounds__(128) activateDrawn(Neurons n, const u32 *places) {
  const u32 to = (128 * blockIdx.x + threadIdx.x) * 16;
  if (to >= n.h.n) return;
  u32 group = places[to / GROUP] / n.tokens, g[16], u[16];
  const i64 at = i64(places[to / GROUP] % n.tokens) * n.pitch + group * GROUP + to % GROUP;
  i32 gate[16], up[16];
  loadBytes(n.gateSums.p + at, n.u.n, 3, g), loadBytes(n.u.p + at, n.u.n, 3, u);
  UNROLL for (int i = 0; i < 16; i++) gate[i] = g[i] - BIAS, up[i] = u[i] - BIAS;
  Activation<false> made(n, n.groups[group], [&](u32 i) { return loadCell<false>(n.cells + group * n.cellCount + min(i, n.cellCount - 1)); }, gate, up);

  uint4 digits[4];
  toDigits(made.forms, digits);
  UNROLL for (int d = 0; d < 3; d++) *(uint4 *)((d < 2 ? n.a.p + d * n.a.n : n.b.p) + to) = digits[d];
  storeBytes(n.s.p + to, n.s.n, 3, made.s), storeBytes(n.h.p + to, n.h.n, 3, made.h);
}

#endif
void fromSums(Card &c, const Neurons &n) {
  if (!(n.width || n.a.count || n.b.count || n.s.count || n.h.count)) return;
  auto kernel = n.width ? activateStored<true> : activateStored<false>;
  if (n.u.count == 4) kernel = n.width ? activateStored<true, true> : activateStored<false, true>;
  kernel<<<n.tokens / 16 * n.groupCount, 128, 0, c.stream>>>(n);
}

Neurons describe(Card &c, const Json &j, const Json &half, const std::string &name) {
  Table table(c, j, name + "table");
  auto digits = [&](const char *role) { return Digits(c, j, name + role); };
  Neurons n{digits("a"), digits("b"), digits("s"), digits("u"), digits("h"), digits("gate_sums"), table.p};
  if (!n.gateSums.count) n.gateSums = n.h;
  n.tokens = tokensOf(c), n.groupCount = half["groups"].size(), n.pitch = n.groupCount * GROUP, n.rows = table.rows, n.width = table.width;
  n.left = table.width ? fieldOf(j, name + "table", "left").planes : 0, n.low = half["stages"].items[0].nums()[1], n.shift = half["shift"].num();

  std::vector<int> steps;  // each cell's start and bits
  int planes = 0;
  for (const Json &stage : half["stages"]) {
    int bits = stage.nums()[0], length = 1 << (stage.nums()[1] - n.low);
    for (int i = 1; i < 1 << bits; i++) steps.insert(steps.end(), length, 256 * ((i << planes) - 1) + steps.size());
    planes += bits;
  }
  steps.push_back(256 * ((1 << planes) - 1) + steps.size());
  const int dropped = n.u.count == 4 ? DROPPED : 0;
  n.low -= dropped;
  if (n.width) n.width -= dropped, n.left -= dropped;
  REQUIRE(steps.size() <= 256 && planes <= 16 && n.left < 32 && n.shift < 32 && n.width <= 64);
  n.cellCount = steps.size();
  if (c.sizing) return n;

  std::vector<Group> groups;
  std::vector<Cell> cells;
  for (const Json &group : half["groups"]) {
    std::vector<i64> line = group["line"].nums(), lag = group["lag"].nums(), slope = group["slope"].nums(), lift = group["lift"].nums();
    REQUIRE(group["cut"].num() >= dropped);
    groups.push_back({(int)group["gate"].num(), (int)group["cut"].num() - dropped, (int)line[0], (int)line[1]});
    if (line.size() == 8) {
      REQUIRE(!dropped && group["cut"].num() >= 5);
      groups.back().odd = line[2], groups.back().fine = line[3];
      for (int i = 0; i < 4; i++) groups.back().finer |= u32(line[7 - i] & 255) << 8 * i;
    }
    for (u32 step : steps) {
      auto at = [&](const std::vector<i64> &form) { return (u32)Curve::apply(form, step >> 8); };
      REQUIRE(at(lift) + 32768 < 65536);
      const u64 stages = u64(step >> 8) << (n.left + 1);
      cells.push_back({int(at(lag) % 65536 + 65536 * at(lift)), (i8)at(slope), {(u32)stages - (step % 256 << n.low), u32(stages >> 32)}});
    }
  }
  n.groups = c.constant(groups), n.cells = c.constant(cells);
  return n;
}

// ---- Routing

// Some rows that a card works for one expert.
struct Visit {
  int expert, first, count;
  const i8 *gate, *up;  // on this card
  Chains down;
};

// All cards' tokens stand in one queue, by expert and card. Pieces of it go to the rows of the cards.
struct Queue {
  int start[MAX_EXPERTS];  // of this card's tokens
  struct Piece {
    int begin, end, card, row;
  } pieces[MAX_EXPERTS + MAX_CARDS];
};

// A column of the tokens' experts, and of their shares if there are any.
struct Choice {
  const u32 *experts;
  Digits shares;
  int column, columns;

  DEVICE int operator[](int token) const { return experts[token * columns + column]; }
  DEVICE u32 share(int token) const { return shares.count ? shares[token * columns + column] : 1; }
};

__global__ void countTokens(Choice experts, u32 *counts, u32 *ranks) {
  int token = blockIdx.x * blockDim.x + threadIdx.x;
  ranks[token] = atomicAdd(counts + experts[token], 1);
}

// Turns each token's rank into the number of its row, and tells that row its home and its share.
__global__ void placeTokens(Queue queue, Choice experts, u32 *away, u32 *homes, u32 *shares, const i64 *distances, int card) {
  int token = blockIdx.x * blockDim.x + threadIdx.x, piece = experts[token], place = queue.start[piece] + away[token];
  while (piece < MAX_EXPERTS + MAX_CARDS - 1 && place >= queue.pieces[piece].end) piece++;
  // Dealing the piece out mixes the cards' rows, so that a product doesn't write to one card at a time.
  Queue::Piece p = queue.pieces[piece];
  int i = place - p.begin, hand = (p.end - p.begin) / MAX_CARDS;
  int row = p.row + (i < hand * MAX_CARDS ? i % hand * MAX_CARDS + i / hand : i);
  away[token] = MAX_CARDS * row + p.card, homes[distances[p.card] / 4 + row] = MAX_CARDS * token + card;
  shares[distances[p.card] / 4 + row] = experts.share(token);
}

__global__ void __launch_bounds__(128) sendRows(const i8 *in, int pitch, i8 *out, int length, Rows rows) {
  in += (i64)blockIdx.x * pitch, out += rows.offset(blockIdx.x, length);
#pragma unroll 4
  for (int i = threadIdx.x; i < length / 16; i += 128) ((uint4 *)out)[i] = __ldg((const uint4 *)in + i);
}

struct Routing {
  int experts, tokens;
  u32 *counts, *away, *homes, *shares;
  const i64 *distances;

  Routing(Card &c, int experts) : experts(experts), tokens(tokensOf(c)) {
    REQUIRE(experts <= MAX_EXPERTS);
    counts = c.scratch<u32>(experts), away = c.scratch<u32>(tokens), homes = c.scratch<u32>(tokens), shares = c.scratch<u32>(tokens);
    std::vector<i64> all;
    for (int k = 0; k < c.cards; k++) all.push_back((char *)c.peer(counts, k) - (char *)counts);
    distances = c.constant(all);
  }

  // Gives every card equally many rows: those of its own experts first, then what busier cards shed of their
  // busiest experts. Fills away and the peers' homes.
  std::vector<Visit> share(Card &c, const Choice &choice) const {
    CUDA(cudaMemsetAsync(counts, 0, 4 * experts, c.stream));
    countTokens<<<tokens / 32, 32, 0, c.stream>>>(choice, counts, away);
    const int *all = (const int *)c.fetch(counts, 4 * experts, true);
    int each = experts / c.cards;
    std::vector<int> kept(experts), load(c.cards), filled(c.cards);
    Queue queue;
    for (int e = 0, place = 0; e < experts; e++) {
      for (int k = 0; k < c.cards; k++) {
        if (k == c.id) queue.start[e] = place;
        int n = all[k * experts + e];
        place += n, kept[e] += n, load[e / each] += n;
      }
    }
    std::vector<std::vector<std::pair<int, int>>> parts(experts);  // card and count
    for (int giver = 0, taker = 0; giver < c.cards; giver++) {
      while (load[giver] > tokens) {
        while (load[taker] >= tokens) taker++;
        int e = std::max_element(&kept[giver * each], &kept[giver * each] + each) - kept.data();
        int n = std::min({kept[e], load[giver] - tokens, tokens - load[taker]});
        parts[e].push_back({taker, n}), kept[e] -= n, load[giver] -= n, load[taker] += n;
      }
    }
    std::vector<Visit> visits;
    for (int e = 0, place = 0, piece = 0; e < experts; e++) {
      if (kept[e] || parts[e].empty()) parts[e].push_back({e / each, kept[e]});
      for (auto [card, n] : parts[e]) {
        if (card == c.id && n) visits.push_back({e, filled[card], n});
        queue.pieces[piece++] = {place, place + n, card, filled[card]};
        place += n, filled[card] += n;
      }
    }
    c.barrier();
    placeTokens<<<tokens / 32, 32, 0, c.stream>>>(queue, choice, away, homes, shares, distances, c.id);
    return visits;
  }
};

// ---- The call

// Some neighbouring groups of neurons, with the plain matrices or with the experts'.
struct Stretch {
  Neurons neurons;
  Digits features, gate, up, down, out;
  std::vector<i64> counts;  // how often each group's output is added
  int tokens, length, lines, width;
  int block, pitch;    // the lines between two experts of gate and up, and the entries in a line of down
  int used, channels;  // of the inputs and of the outputs, without the last spare ones
  Choice choice{};

  Stretch(Card &c, const Json &j, const Json &half, const Neurons &neurons, const std::string &name)
      : neurons(neurons), features(c, j, name + "features"), gate(c, j, name + "gate"), up(c, j, name + "up"), down(c, j, name + "down"),
        out(c, j, "out"), counts(half["counts"].nums()), tokens(tokensOf(c)), length(features.n / tokens), lines(neurons.pitch),
        width(out.n / tokens), block(lines), pitch(lines), used(roundUp(length - spareOf(c, j["bufs"]["gate"], 1), 16)),
        channels(std::min<int>(width, roundUp(width - spareOf(c, j["bufs"]["down"], 0), Chains::CHANNELS))) {
    if (counts.empty()) counts.assign(lines / GROUP, half["weight"].num()), counts.back() *= half["loud"].num(1);
  }

  Stretch part(int first, int count) const {
    Stretch s = *this;
    s.neurons = neurons.part(first / GROUP, count / GROUP), s.lines = count;
    s.counts.erase(s.counts.begin(), s.counts.begin() + first / GROUP);
    return s;
  }

  // The loud group is worked apart, or else the last, so the work is the same whatever the counts are.
  Update counted(Update add) const {
    while (add.loudGroup + 1 < lines / GROUP && counts[add.loudGroup] == counts[0]) add.loudGroup++;
    add.weight = counts[0], add.loud = add.loudGroup ? counts[add.loudGroup] / counts[0] : 0;
    return add;
  }

  // With a table, h is left to fromSums.
  void plain(Card &c) const {
    linear(c, {features.p, std::min(gate.p, up.p), tokens, lines, used, length, std::abs(up.p - gate.p)},
           Activate<false>{neurons, {}, neurons.width ? Digits{} : neurons.h, neurons.pitch, gate.p < up.p});
  }

  // "guests" has the visiting rows' features and h. "spare" has a visit's chains, and its matrices if they come from another card.
  size_t guestBytes() const { return features.n + 3ll * tokens * lines; }
  bool narrow() const { return neurons.u.count == 4; }
  size_t spareBytes() const { return 2ll * lines * (length >> narrow()) + Chains{nullptr, channels, lines}.bytes(); }

  void routed(Card &c, const Routing &routing, i8 *guests, i8 *spare, bool adding, Digits before) const {
    std::vector<Visit> visits = routing.share(c, choice);
    sendRows<<<tokens, 128, 0, c.stream>>>(features.p, length, guests, length, {routing.away, routing.distances});
    c.barrier();
    for (Visit &v : visits) bring(c, routing, v, spare), visit(c, routing, v, guests, adding, before);
    c.barrier();
    if (neurons.width || adding || !c.option("trace").empty()) fromSums(c, neurons);
  }

  void bring(Card &c, const Routing &routing, Visit &v, i8 *free) const {
    const i64 each = routing.experts / c.cards, owner = v.expert / each, first = v.expert % each * block;
    const int length = this->length >> narrow();
    auto matrix = [&](const Digits &w) {
      i8 *p = c.peer(w.p, owner) + first * length;
      if (owner == c.id) return p;
      // A kernel copies, so that no copy queues behind a later barrier.
      sendRows<<<lines, 128, 0, c.stream>>>(p, length, free, length, {});
      return std::exchange(free, free + (i64)lines * length);
    };
    Digits back = down;
    back.p = c.peer(down.p, owner) + first / pitch * pitch * width + first % pitch;
    v.gate = matrix(gate), v.up = matrix(up), v.down = {free, channels, lines};
    v.down.fill(c, back, pitch);
  }

  void visit(Card &c, const Routing &routing, const Visit &v, i8 *guests, bool adding, Digits before) const {
    const Rows homes{routing.homes + v.first, routing.distances};
    Digits h;
    h.count = 3, h.n = (i64)tokens * lines, h.p = guests + features.n + (i64)v.first * lines;
    Operands both{guests + (i64)v.first * length, std::min(v.gate, v.up), v.count, lines, used >> narrow(), length >> narrow(), std::abs(v.up - v.gate),
                  length, length / 2};
    if (narrow()) linear(c, both, Activate<false, true>{neurons, homes, h, lines, v.gate < v.up});
    else if (adding) linear(c, both, Activate<true>{neurons, homes, h, lines, v.gate < v.up});
    else linear(c, both, Activate<false>{neurons, homes, h, lines, v.gate < v.up});
    counted({out, before, {}, width, 1, homes, {1, routing.shares + v.first}})(c, h, v.count, lines, v.down);
  }
};

// A token's end without its neurons, from some channel on.
__global__ void beginEnd(Digits out, Digits before, i64 keep, Digits aside, i64 times, int first, int width) {
  for (int channel = first + 4 * threadIdx.x; channel < width; channel += 4 * blockDim.x) {
    i64 at = (i64)blockIdx.x * width + channel, v[4], more[4];
    before.load(at, v), aside.load(at, more);
    UNROLL for (int i = 0; i < 4; i++) v[i] = keep * v[i] + times * more[i];
    out.store(at, v);
  }
}

// The second half, or in the wide frame the runs of blocks that serve one expert.
std::vector<Stretch> routedStretches(Card &c, const Json &j, const Neurons &neurons) {
  const Json &halves = j["args"]["halves"];
  int block = c.config()["block"].num();
  const bool apart = !block || c.config().has("shelf");  // Routed neurons are a half of their own.
  if (apart && halves.size() == 1) return {};
  Stretch all(c, j, halves.items.back(), apart ? describe(c, j, halves[1], "routed_") : neurons, "routed_");
  all.choice = {c.at<u32>(j["bufs"][block ? "addresses" : "experts"]), {c, j, "shares"}, 0, block ? all.lines / block : 1};
  if (!block) return {all};

  std::vector<Stretch> runs;
  all.block = block, all.pitch = c.config()["shelf"].num(SHELF) * block;
  auto add = [&](int first, int count) { runs.push_back(all.part(first, count)), runs.back().choice.column = first / block; };
  if (skipsPadding(c) && !apart) {
    for (const Json &run : j["args"]["runs"]) add(run["first"].num(), run["count"].num());
  } else {
    for (int first = 0; first < all.lines; first += block) add(first, block);
  }
  return runs;
}

CALL(ints_neurons) {
  const Json &args = j["args"], &half = args["halves"].items[0];
  const Stretch all(c, j, half, describe(c, j, half, ""), "");
  const Stretch plain = all.part(0, skipsPadding(c) ? args["dense"].num(all.lines) : all.lines);
  const std::vector<Stretch> runs = routedStretches(c, j, all.neurons);
  const bool overlap = args.has("dense") && !skipsPadding(c);
  const Digits before(c, j, "before"), aside(c, j, "aside"), second(c, j, "second_down"), secondSums(c, j, "second_sums"), out = all.out;
  const int keep = args["keep"].num(), times = args["aside"].num(), tokens = all.tokens;

  std::vector<Neurons> idle;
  size_t guestBytes = 0, spareBytes = Chains{nullptr, all.width, plain.lines}.bytes();
  int end = plain.lines;
  auto idleUntil = [&](int first) {
    if (end < first && !c.config().has("shelf")) idle.push_back(all.part(end, first - end).neurons);
  };
  for (const Stretch &run : runs) {
    idleUntil(run.choice.column * run.block);
    end = std::max(end, run.choice.column * run.block + run.lines), guestBytes = std::max(guestBytes, run.guestBytes());
    spareBytes = std::max(spareBytes, run.spareBytes());
  }
  idleUntil(all.lines);

  // The plain neurons' table is still empty while the routed ones are worked.
  const bool roomy = !overlap && plain.neurons.width && guestBytes <= 4ull * plain.neurons.groupCount * tokens * plain.neurons.rows;
  i8 *guests = roomy ? (i8 *)plain.neurons.table : c.scratch<i8>(guestBytes), *spare = c.scratch<i8>(spareBytes);
  const Routing routing(c, runs.empty() ? 0 : c.cards * (runs[0].gate.n / (runs[0].length >> runs[0].narrow()) / runs[0].block));
  const bool plainSum = !second.count || !plain.lines || isSkipped(c, j["bufs"]["second_down"]);
  const auto norm = normFactors(c, j, "down", secondSums, 1, plainSum);

  return [=, &c] {
    for (auto [w, sums] : {std::pair{all.gate, all.neurons.gateSums}, {all.up, all.neurons.u}}) {
      if (overlap) linear(c, {all.features.p, w.p, tokens, all.lines, all.length}, StoreSums{sums.p, sums.n, all.lines});
    }
    const bool begun = overlap || times || !plain.lines;
    if (int first = begun ? 0 : all.channels; first < all.width) beginEnd<<<tokens, 64, 0, c.stream>>>(out, before, keep, aside, times, first, all.width);
    Digits soFar = begun ? out : Digits{};
    for (const Stretch &run : runs) run.routed(c, routing, guests, spare, overlap, std::exchange(soFar, out));
    for (const Neurons &n : idle) {
      for (const Digits &sums : {n.gateSums, n.u}) CUDA(cudaMemset2DAsync(sums.p, n.pitch, 0, n.groupCount * GROUP, 3 * tokens, c.stream));
      fromSums(c, n);
    }
    if (plain.lines && !overlap) plain.plain(c);
    if (plain.lines && !overlap && plain.neurons.width) fromSums(c, plain.neurons);

    const Chains whole{spare, all.width, plain.lines}, down{spare, all.channels, plain.lines};
    const u32 last = plain.lines / GROUP - 1;
    if (plainSum) clear(c, secondSums);
    else whole.fill(c, second, all.lines), Update{.out = secondSums, .width = all.width, .loudGroup = last, .loud = last > 0}(c, all.neurons.h, tokens, all.lines, whole);
    norm.second();
    if (!plain.lines) return;
    down.fill(c, all.down, all.lines);
    plain.counted({out, begun ? Digits{} : before, soFar, all.width, (u32)keep, {}, norm.first})(c, all.neurons.h, tokens, all.lines, down);
  };
}

CALL(ints_activate) {
  std::vector<Neurons> halves;
  for (const Json &half : j["args"]["halves"]) halves.push_back(describe(c, j, half, halves.empty() ? "" : "routed_"));
#ifdef LONG
  if (j["bufs"].has("places"))
    return [&c, n = halves[0], places = c.at<u32>(j["bufs"]["places"])] { activateDrawn<<<ceilDiv(n.h.n, 2048), 128, 0, c.stream>>>(n, places); };
#endif
  return [=, &c] { for (const Neurons &half : halves) fromSums(c, half); };
}

}  // namespace ints::neurons
