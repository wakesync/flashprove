// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The binary equation (spec/MACHINE.md, section 11): bitfold, coins and unpack.
//
// Places that are 32 apart lie in the same rows. So a term on a table first adds up their whole columns, under the places'
// weights. What is left is short, and joins the dense terms in an ordinary sum-check.
#include <numeric>

#include <ranges>

#include "binary.h"
#include "runtime.h"
#ifdef CHAIN
#include "chain/units.h"
#endif

namespace binary {
namespace {

constexpr int THREADS = 256, PERIOD = 32;

struct Term {
  const Pair *table;
  const u32 *list, *b, *c, *d;
  Exts scale, folded;  // the folded row's weights, from the table's first column on
  Ext *onPlace;
  i64 pairs;  // in the whole table
  u32 width, A, J2, from, count, first;  // words a place; ...; the first column of its period among all terms'
  u32 depth, reach;                      // periods for one block; columns that a place may touch
  u32 period = PERIOD;                   // With islands, it is the number of places in a long place, and "folded" starts at 0.
  const Islands *islands = nullptr;
  Cut cut;
  u32 chunkWidth = 0;                    // If set, the chunks of one a count as one long place.
  const u32 *b2 = nullptr;
  u32 run = 0, c0 = 0;
  const u32 *c1 = nullptr;
  u32 card = 0;
  u32 live = 0;                          // The places from here on touch only zeros.
  Message message;

  ON_CARD u32 place(u32 q) const { return list ? list[q] : q; }
  // Places of one kind have the same weights on their columns' rows. A narrow slice lies in one of several slots of its column.
  HD u32 kinds() const { return period << 6 - cut.bits; }
  ON_CARD u32 kind(u32 place) const { return cut.bits == 6 ? place % period : (cut.word(place / period, 0) % ROWS >> cut.bits) * period + place % period; }
  ON_CARD int shift(u32 kind) const { return cut.bits == 6 ? kind * width % ROWS : (kind / period << cut.bits) + kind % period * width - cut.first; }
  ON_CARD bool holds(u32 kind, u32 word) const { return word < width && (!islands || kind % period * width + word - cut.first < cut.end - cut.first); }
  ON_CARD bool touches(u32 kind, u32 column) const {
    if (cut.bits < 6) return (kind % period + 1) * width > cut.first && kind % period * width < cut.end;
    return holds(kind, max(int(column * ROWS) - shift(kind), 0));
  }
  ON_CARD u32 columnOf(u32 place, u32 column) const {
    if (!islands) return (u64)place * width / ROWS + column;
    return islands->past(cut.word(place / period, cut.bits == 6 ? place % period * width / ROWS + column : 0) / ROWS);
  }
  ON_CARD Pair wordsOf(u32 place, u32 pair) const {
    const u32 column = columnOf(place, 0);
    const u64 page = message.find(column / PAGE);
    return page ? message.at(page, column % PAGE)[pair] : Pair{};
  }
};

// A launch for all terms: each block's term, and its number there.
struct Blocks {
  const Term *terms;
  const uint2 *blocks;
  u32 count;
  ON_CARD const Term &term() const { return terms[blocks[blockIdx.x].x]; }
  ON_CARD u32 number() const { return blocks[blockIdx.x].y; }
};

Blocks blocksFor(Card &c, const std::vector<Term> &terms, auto count) {
  std::vector<uint2> blocks;
  for (u32 k = 0; k < terms.size(); k++)
    for (u32 i = 0; i < count(terms[k]); i++) blocks.push_back({k, i});
  return {c.constant(terms), c.constant(blocks), (u32)blocks.size()};
}

ON_CARD Ext columnOf(const u32 *bits, u32 j) {
  u32 w[4] = {};
#pragma unroll
  for (int k = 0; k < 32; k++) {
    const uint4 four = __ldg((const uint4 *)bits + j / 32 * 32 + k);
    for (u32 x : {four.x, four.y, four.z, four.w}) w[k / 8] = __funnelshift_r(w[k / 8], x >> j % 32, 1);
  }
  return {w[0] | (u64)w[1] << 32, w[2] | (u64)w[3] << 32};
}

ON_CARD Ext onA(const Term &term, u32 a) { return columnOf(term.b, a % term.run) * columnOf(term.b2, a / term.run); }
ON_CARD Ext onCard(const Term &term) { return term.c1 ? term.scale[0] * columnOf(term.c1, term.card) : term.scale[0]; }

__global__ void __launch_bounds__(THREADS) weighPlaces(Blocks blocks, Dense periods) {
  const Term &term = blocks.term();
  const u32 i = blocks.number() * THREADS + threadIdx.x, line = (term.from + i) / term.J2, chunk = line / term.A * term.J2 + (term.from + i) % term.J2;
  if (i < term.count) term.onPlace[i] = onCard(term) * (onA(term, line % term.A) * (term.chunkWidth ? Ext{1} : columnOf(term.c, term.c0 + chunk)));
  if (i >= term.kinds() * term.reach * ROWS) return;
  const u32 kind = i / (term.reach * ROWS), word = i % (term.reach * ROWS) - term.shift(kind);
  Ext weight{};
  if (term.holds(kind, word)) weight = term.chunkWidth ? columnOf(term.c, term.c0 + word / term.chunkWidth) * columnOf(term.d, word % term.chunkWidth) : columnOf(term.d, word);
  periods.values.set(term.first * ROWS + i, {}), periods.weights.set(term.first * ROWS + i, weight);
}

// A warp takes one column of the places that are a period apart.
__global__ void __launch_bounds__(THREADS, 3) addPlaces(Blocks blocks, Exts periods) {
  const Term &term = blocks.term();
  const u32 pair = threadIdx.x % 32, warp = (blocks.number() * THREADS + threadIdx.x) / 32, column = warp % term.reach, i = warp / term.reach;
  const u32 period = term.kinds(), first = i / period * period * term.depth + i % period, end = min(first + period * term.depth, term.live);
  if (first >= end) return;
  u32 kind = term.kind(term.place(first));
  const bool alike = !term.list && term.cut.bits == 6;
  if (!term.list && !term.touches(kind, column)) return;
  Sum sums[2 * WORDS];
  auto pairOf = [&](u32 place) { return ((i64)place * term.width - term.shift(kind)) / 2 + column * 32 + pair; };
  auto add = [&, onPlace = term.onPlace](Pair x, u32 q) {
    for (int k = 0; k < 2 * WORDS; k++) sums[k].add(k % 2 ? x.b : x.a, __ldg(onPlace[q].w + k / 2));
  };
  auto flush = [&] {
    for (int k = 0; k < 2 * WORDS; k++) addAtomically(periods.p[k / 2 * periods.n + (term.first + kind * term.reach + column) * ROWS + 2 * pair + k % 2], sums[k].value()), sums[k] = {};
  };
  u32 q = first;
  const Pair *from = term.table + pairOf(q);
  for (const u32 step = period * term.width / 2, last = min(end + period, term.live - min(term.live, 64)); alike && q + 8 * period < last; q += 8 * period, from += 8l * step) {
    Pair x[8];
#pragma unroll
    for (int k = 0; k < 8; k++) x[k] = read(from + k * step);
#pragma unroll
    for (int k = 0; k < 8; k++) add(x[k], q + k * period);
  }
#pragma unroll 1
  for (; q < end; q += period) {
    const u32 place = term.place(q);
    if (const u32 own = term.kind(place); own != kind) flush(), kind = own;
    if (term.cut.bits < 6 && !term.message.find(term.columnOf(place, 0) / PAGE)) continue;
    if (!term.list && !alike && q + 3 * period < end && term.kind(q + 3 * period) == kind && q / term.period / term.cut.A == (q + 3 * period) / term.period / term.cut.A) {
      Pair x[4];
#pragma unroll
      for (int k = 0; k < 4; k++) x[k] = term.wordsOf(q + k * period, pair);
#pragma unroll
      for (int k = 0; k < 4; k++) add(x[k], q + k * period);
      q += 3 * period;
      continue;
    }
    if (!term.touches(kind, column)) continue;
    if (term.cut.bits < 6) add(term.wordsOf(place, pair), q);  // The rounds need the column's other words too.
    else if (pairOf(place) < term.pairs) add(read(term.table + pairOf(place)), q);
  }
  flush();
}

constexpr int POINTS = 27, PRODUCT = 13;  // A block of three variables has 27 coefficients; that of their product isn't sent.

struct Masks {
  Ext of[2][POINTS], phi;
};

struct Round {
  Ext at[POINTS];
  Masks masks;
};

struct Totals {
  u64 words[WORDS * POINTS];
  u32 blocks;
};

struct Coins {
  Ext r[3];
};

// Four elements from 4 i on.
ON_CARD void readFour(Exts in, i64 i, Ext (&x)[4]) {
#pragma unroll
  for (int k = 0; k < 2 * WORDS; k++) {
    const Pair two = ((const Pair *)(in.p + k / 2 * in.n))[2 * i + k % 2];
    x[k % 2 * 2].w[k / 2] ^= two.a, x[k % 2 * 2 + 1].w[k / 2] ^= two.b;
  }
}

// The sums of products at the points of {0, 1, infinity}^3. A block takes one value of the last variable.
// The last block mails the totals, with the masks and phi.
__global__ void __launch_bounds__(THREADS) sumBlock(const Dense *in, int count, Totals *totals, Exts masks, Exts phi, Mail mail) {
  __shared__ u64 ofBlock[9 * WORDS];
  __shared__ bool last;
  const u32 t = threadIdx.x, upper = blockIdx.x % 3;
  if (t < 9 * WORDS) ofBlock[t] = 0;
  Ext sums[9] = {};
  for (i64 k = 0, done = 0, i = blockIdx.x / 3 * THREADS + t; k < count; k++) {
    const Dense part = in[k];
    const i64 end = done + part.weights.n / 8;
    for (; i < end; i += gridDim.x / 3 * THREADS) {
      Ext v[4] = {}, w[4] = {};
      if (upper != 1) readFour(part.values, 2 * (i - done), v), readFour(part.weights, 2 * (i - done), w);
      if (upper != 0) readFour(part.values, 2 * (i - done) + 1, v), readFour(part.weights, 2 * (i - done) + 1, w);
      auto at = [](const Ext(&x)[4], int e) {
        const Ext a = e / 3 == 2 ? x[0] + x[2] : x[e / 3 * 2], b = e / 3 == 2 ? x[1] + x[3] : x[e / 3 * 2 + 1];
        return e % 3 == 2 ? a + b : e % 3 ? b : a;
      };
#pragma unroll
      for (int e = 0; e < 9; e++) sums[e] += at(v, e) * at(w, e);
    }
    done = end;
  }
  __syncthreads();
#pragma unroll
  for (int k = 0; k < 9 * WORDS; k++)
    if (u64 total = warpTotal(sums[k / WORDS].w[k % WORDS]); t % 32 == 0) addInShared(ofBlock[k], total);
  __syncthreads();
  if (t < 9 * WORDS) addAtomically(totals->words[9 * WORDS * upper + t], ofBlock[t]), __threadfence();
  __syncthreads();
  if (t == 0) last = atomicInc(&totals->blocks, gridDim.x - 1) == gridDim.x - 1, __threadfence();
  __syncthreads();
  Round &round = *(Round *)mail.data;
  if (last && t < WORDS * POINTS) ((u64 *)&round)[t] = atomicExch((unsigned long long *)totals->words + t, 0);
  if (last && masks.p && t < 2 * POINTS) round.masks.of[t / POINTS][t % POINTS] = masks[t], round.masks.phi = phi.p ? phi[0] : Ext{};
  __syncthreads();
  if (last && t == 0) mail.post();
}

// Binds three variables of all parts. A block takes values or weights.
__global__ void __launch_bounds__(THREADS) bindEight(const Dense *in, int count, const Coins coins, Dense out) {
  for (i64 k = 0, done = 0, i = blockIdx.x * THREADS + threadIdx.x; k < count; k++) {
    const Exts from = blockIdx.y ? in[k].values : in[k].weights;
    const i64 end = done + from.n / 8;
    for (; i < end; i += gridDim.x * THREADS) {
      Ext x[2][4] = {}, y[2];
      readFour(from, 2 * (i - done), x[0]), readFour(from, 2 * (i - done) + 1, x[1]);
      auto line = [](Ext a, Ext b, Ext r) { return a + (a + b) * r; };
#pragma unroll
      for (int h = 0; h < 2; h++) y[h] = line(line(x[h][0], x[h][1], coins.r[0]), line(x[h][2], x[h][3], coins.r[0]), coins.r[1]);
      (blockIdx.y ? out.values : out.weights).set(i, line(y[0], y[1], coins.r[2]));
    }
    done = end;
  }
}

__global__ void setMasks(const Masks masks, Exts weights, Exts phi) {
  weights.set(threadIdx.x, masks.of[threadIdx.x / POINTS][threadIdx.x % POINTS]);
  if (phi.p && threadIdx.x == 0) phi.set(0, masks.phi);
}

__global__ void __launch_bounds__(THREADS) spreadPlaces(Blocks blocks, Bound bound) {
  const Term &term = blocks.term();
  for (u32 i = threadIdx.x; i < THREADS * term.reach; i += THREADS) {
    const u32 q = blocks.number() * THREADS + i / term.reach, column = i % term.reach;
    if (q >= term.count) return;
    const u32 place = term.place(q);
    const u32 kind = term.kind(place);
    const Ext w = term.onPlace[q] * bound[term.first + kind * term.reach + column];
    for (int h = 0; h < WORDS && term.touches(kind, column); h++) addAtomically(term.folded.p[h * term.folded.n + term.columnOf(place, column)], w.w[h]);
  }
}

__global__ void spreadDense(Bound bound, i64 n, Exts folded, i64 apart) {
  const i64 i = blockIdx.x * THREADS + threadIdx.x;
  if (i >= n) return;
  Ext w = bound[i];
  for (int h = 0; h < WORDS; h++, w = timesY(w)) folded.set(h * apart + i, folded[h * apart + i] + w);
}

// Eight threads take two columns. It also clears the weights.
__global__ void __launch_bounds__(THREADS, 2) foldRows(Message message, const Mix mix, u64 *out, u64 *weights) {
  __shared__ Ext staged[ROWS];
  const u32 r = threadIdx.x % 8, column = threadIdx.x / 8 * 2, pages = message.len / PAGE;
  if (threadIdx.x < ROWS) staged[threadIdx.x] = mix[threadIdx.x];
  __syncthreads();
  Ext w[GROUPS][2];
  for (int i = 0; i < 2 * GROUPS; i++) w[i / 2][i % 2] = staged[i / 2 * 16 + 2 * r + i % 2];
  u64 next = message.find(blockIdx.x);
  for (u32 page = blockIdx.x; page < pages; page += gridDim.x) {
    Pair x[2][GROUPS] = {};
#pragma unroll
    for (int i = 0; i < 2 * GROUPS; i++)
      if (next) x[i / GROUPS][i % GROUPS] = message.at(next, column + i / GROUPS)[i % GROUPS * 8 + r];
    next = message.find(page + gridDim.x);
#pragma unroll
    for (int h = 0; h < WORDS; h++) {
      Sum sums[2];
#pragma unroll
      for (int i = 0; i < 2 * GROUPS; i++) sums[i % 2].add(x[i % 2][i / 2].a, w[i / 2][0].w[h]).add(x[i % 2][i / 2].b, w[i / 2][1].w[h]);
      const u64 a = sums[0].value(), b = sums[1].value();
      u64 total = (r % 2 ? b : a) ^ __shfl_xor_sync(~0u, r % 2 ? a : b, 1);
      total ^= __shfl_xor_sync(~0u, total, 2), total ^= __shfl_xor_sync(~0u, total, 4);
      if (r < 4) (r < 2 ? out : weights)[h * message.len + page * PAGE + column + r % 2] = r < 2 ? total : 0;
    }
  }
}

__global__ void coinsKernel(Stream strings, Exts out) { out.set(blockIdx.x, coinOf(strings.string(blockIdx.x))); }

// A warp takes an element.
__global__ void liftBits(Fe *out, Exts in, const Fe *w, u32 n) {
  const u32 i = blockIdx.x * 8 + threadIdx.x / 32;
  if (i >= n) return;
  Fe sum{};
  for (u32 j = threadIdx.x % 32; j < 64 * WORDS; j += 32) sum += in[i].w[j / 64] >> j % 64 & 1 ? w[j] : Fe{};
  if (sum = warpSum(sum); threadIdx.x % 32 == 0) out[i] = sum;
}

__global__ void unpackKernel(Fe *out, Exts in) { out[128l * blockIdx.x + threadIdx.x] = Fe{in.p[threadIdx.x / 64 * in.n + blockIdx.x] >> threadIdx.x % 64 & 1}; }

Ext inverse(Ext a) {
  const Ext others{a.w[0] ^ a.w[1], a.w[1]};  // y to y + 1
  u64 norm = (a * others).w[0], over = 1;
  for (int i = 1; i < 64; i++) norm = times(norm, norm), over = times(over, norm);
  return others * Ext{over};
}

// The piece that begins at this column. A switched term may begin inside one.
View pieceAt(const Card &c, const Json &root, const Json &term) {
  i64 column = term["at"].num() - root["tails"].num();
  for (const Json &name : root["pieces"]) {
    View piece = c.view(name);
    if (column == 0 && piece.b->n) return piece;
    const i64 end = 8 * ROWS * (column + term["count"].num()), bytes = ((const Block *)piece.b)->whole * piece.b->digits * piece.b->entryBytes();
    if (term.has("eta") && end <= bytes) return piece.p = (u64 *)piece.p + ROWS * column, piece;
    column -= roundUp(ceilDiv(bytes, 8 * ROWS), PAGE);
  }
  fail("a term begins at no piece");
}

View slicedAt(const Card &c, const Json &root, const Json &term) {
  auto at = term["at"].nums();
  for (i64 &x : at) x *= term.has("words") ? 1 : ROWS;
  for (const Json &cut : root["cuts"])
    if (const auto x = cut.nums(); std::ranges::equal(x | std::views::drop(6), at)) return c.view(root["pieces"].items[x[0]]);
  fail("a term begins at no piece");
}

Term termOf(Card &c, const Json &term, Exts folded, i64 &periodWords, const Islands *islands = nullptr) {
  auto number = [&](const char *key) { return (u32)term[key].num(); };
  const u32 *list = term.has("places") ? c.at<u32>(term["places"]) : nullptr, A = number("A"), J2 = number("J2");
  const u32 joined = !list && !number("from") && number("count") == A * J2 && (islands || A >= 128 * PERIOD) ? J2 : 1, width = number("R") / 2 * joined, count = number("count") / joined;
  const u32 period = islands ? term["shape"].nums()[1] / joined : PERIOD, bits = term["bits"].num(6);
  const u32 reach = bits < 6 ? 1 : ceilDiv(width - std::gcd(width, ROWS), ROWS) + 1, first = periodWords / ROWS;
  const auto ends = term.has("words") ? term["words"].nums() : std::vector<i64>{0, period * width};
  const Cut cut = islands ? Cut(period * width, term["shape"].nums()[0], ends[0], ends[1], bits, term["at"].nums(), term.has("words") ? 1 : ROWS) : Cut();
  REQUIRE(width && number("R") % 4 == 0 && (bits == 6 || cut.slices() == 1));
  periodWords += (period << 6 - bits) * reach * ROWS;
  return {nullptr, list, c.at<u32>(term["b"]), c.at<u32>(term["c"]), c.at<u32>(term["d"]), extsAt(c, term["scale"]), folded, c.scratch<Ext>(count),
          0, width, A, J2 / joined, number("from"), count, first, list ? 4u : bits < 6 ? 32u : 128u, reach, period, islands, cut, joined > 1 ? width / joined : 0,
          c.at<u32>(term["b2"]), number("run"), number("c0"), term.has("c1") ? c.at<u32>(term["c1"]) : nullptr, (u32)c.id};
}

__global__ void addKernel(Exts to, Ext x) { to.set(0, to[0] + x); }

// From the values at 0, 1 and infinity.
void toCoefficients(std::array<Ext, POINTS> &h) {
  for (int step = 1; step < POINTS; step *= 3)
    for (int e = 0; e < POINTS; e++)
      if (e / step % 3 == 1) h[e] += h[e - step] + h[e + step];
}

// The verifier's side of the two rounds.
struct Rounds {
  Ext eps, claim, monomials[2][POINTS];
  Coins coins[2];
  Mix mix{Ext{1}};

  static bool counts(int e) { return e % 3 && e / 3 % 3 && e / 9; }  // in the sum over the cube
  static Ext overCube(const Ext *h) {
    Ext sum{};
    for (int e = 0; e < POINTS; e++) sum += counts(e) ? h[e] : Ext{};
    return sum;
  }
  Ext pi(int a) const { return monomials[a][PRODUCT]; }

  // h has all coefficients but one. The toss has been made.
  void take(Card &c, int a, std::array<Ext, POINTS> h) {
    h[PRODUCT] = claim;
    for (int e = 0; e < POINTS; e++) h[PRODUCT] += e != PRODUCT && counts(e) ? h[e] : Ext{};
    for (int i = 0; i < 3; i++) {
      const Ext r = coins[a].r[i] = coinOf(c.coins().string(i));
      for (int k = 0, size = 1 << 3 * a + i; k < size; k++) mix[k] += mix[k + size] = mix[k] * r;
    }
    claim = {};
    for (int e = 0; e < POINTS; e++) {
      Ext &x = monomials[a][e] = Ext{1};
      for (int i = 0, rest = e; i < 3; i++, rest /= 3)
        for (int k = 0; k < rest % 3; k++) x = x * coins[a].r[i];
      claim += h[e] * x;
    }
  }
  Masks weights() const {
    const Ext unit = inverse(eps * mix.back());
    Masks w{.phi = claim * unit};
    for (int i = 0; i < 2 * POINTS; i++) w.of[i / POINTS][i % POINTS] = monomials[i / POINTS][i % POINTS] * (i < POINTS ? pi(1) * unit : unit);
    return w;
  }
};

}  // namespace

void add(Card &c, Exts to, Ext x) { addKernel<<<1, 1, 0, c.stream>>>(to, x); }

INSTRUCTION(bitfold) {
  struct Closing {
    Root *root;
    std::pair<Message, Step> message;
    Exts out, weights;
  };
  std::vector<Closing> roots;
  std::vector<Term> terms;
  std::vector<Dense> dense;
  std::vector<Step> fills;
  std::vector<std::function<void(const Bound &)>> spreads;
  i64 periodWords = 0, size = 0;
  for (const Json &root : j["roots"]) {
    const Exts weights = extsAt(c, root["weights"]), out = extsAt(c, root["out"]);
    REQUIRE(weights.n == root["len"].num() && out.n == weights.n);
    roots.push_back({&c.attached<Root>(root["tree"]), prepareMessage(c, root), out, weights});
    const Islands *islands = root.has("islands") ? c.constant(std::vector{Islands(root)}) : nullptr;
    for (const Json &term : root["terms"]) {
      auto number = [&](const char *key) { return (u32)term[key].num(); };
      if (islands && term.has("w")) {
        const auto at = term["at"].nums();
        const i64 k = std::ranges::find(root["islands"], at, [](const Json &x) { return x["at"].nums(); }) - root["islands"].begin();
        const Exts w = extsAt(c, term["w"]), row = extsAt(c, root["pieces"].items.end()[k - std::ssize(root["islands"].items)]);
        REQUIRE(w.n == row.n && w.n % ROWS == 0);
        dense.push_back({row, w}), size += w.n;
        spreads.push_back([=, &c, n = w.n / ROWS](const Bound &bound) { spreadDense<<<ceilDiv(n, THREADS), THREADS, 0, c.stream>>>(bound, n, {weights.p + at[0], weights.n}, at[1] - at[0]); });
        continue;
      }
      const View piece = islands ? slicedAt(c, root, term) : pieceAt(c, root, term);
      const Exts folded{weights.p + (islands ? 0 : number("at")), weights.n};
      if (term.has("w")) {
        const Exts w = extsAt(c, term["w"]);
        REQUIRE(w.n > 0 && w.n % ROWS == 0 && w.n * sizeof(Ext) <= piece.b->bytes);
        dense.push_back({{(u64 *)piece.p, w.n}, w}), size += w.n;
        spreads.push_back([=, &c, n = w.n / ROWS](const Bound &bound) { spreadDense<<<ceilDiv(n, THREADS), THREADS, 0, c.stream>>>(bound, n, folded, n); });
#ifdef CHAIN
      } else if (term.has("folds") || term.has("eta")) {
        const u32 S = islands ? term["shape"].nums()[1] * number("R") / 2 : 0;
        REQUIRE(term["bits"].num(6) == 6 && (!term.has("words") || term["words"].nums() == std::vector<i64>{0, S}));
        const Columns places{islands, islands ? Cut(S, term["shape"].nums()[0], 0, S, 6, term["at"].nums(), term.has("words") ? 1 : ROWS) : Cut(), number("start")};
        REQUIRE(islands ? term.has("eta") || !places.start : !places.start);
        const ShortTerm made = term.has("eta") ? prepareSwitched(c, term, (const Pair *)piece.p + 32l * places.start, folded, places) : prepareFolds(c, term, piece, folded, places);
        dense.push_back(made.columns), size += made.columns.weights.n, fills.push_back(made.fill), spreads.push_back(made.spread);
#endif
      } else if (number("count")) {
        Term &t = terms.emplace_back(termOf(c, term, folded, periodWords, islands));
        REQUIRE(t.list || 2l * t.count * t.width <= ((const Block *)piece.b)->whole);
        t.table = (Pair *)piece.p, t.pairs = ceilDiv(piece.b->n, 4);
        t.message = roots.back().message.first, t.live = t.list || t.cut.bits < 6 ? t.count : std::min<i64>(t.count, ceilDiv(2 * t.pairs + ROWS, t.width));
      }
    }
  }
  auto room = [&](i64 n) { return Dense{{c.scratch<u64>(WORDS * n), n}, {c.scratch<u64>(WORDS * n), n}}; };
  const Dense periods = dense.emplace_back(room(periodWords));
  const int parts = dense.size();
  size += periodWords;
  dense.push_back(room(size / 8)), dense.push_back(room(size / 64));  // all parts, with three and six variables bound
  const Dense *inputs = c.constant(dense);
  const Blocks byPlace = blocksFor(c, terms, [](Term t) { return ceilDiv(std::max(t.count, t.kinds() * t.reach * ROWS), THREADS); });
  const Blocks byWord = blocksFor(c, terms, [](Term t) { return ceilDiv(ceilDiv(t.live, t.kinds() * t.depth) * t.kinds() * t.reach, THREADS / 32); });
  const Exts masks = extsAt(c, j["masks"]), maskWeights = extsAt(c, j["maskw"]), phi = phiOf(c, j);
  Totals *totals = c.scratch<Totals>(1);

  const bool narrow = std::ranges::any_of(terms, [](const Term &t) { return t.cut.bits < 6; });

  return [=, &c, work = j["work"].num()] {
    for (const Step &fill : fills) fill();
    auto lay = [&] {
      for (const Closing &root : roots) root.message.second();
    };
    if (narrow) lay();
    if (byPlace.count) {
      weighPlaces<<<byPlace.count, THREADS, 0, c.stream>>>(byPlace, periods);
      if (byWord.count) addPlaces<<<byWord.count, THREADS, 0, c.stream>>>(byWord, periods.values);
    }
    CUDA(cudaMemsetAsync(totals, 0, sizeof(Totals), c.stream));
    Masks sigma;
    Rounds rounds;
    auto bind = [&](int a) {
      const i64 n = dense[parts + a].weights.n;
      bindEight<<<dim3(std::min<i64>(n / THREADS + 1, 8 * c.sms), 2 - a), THREADS, 0, c.stream>>>(inputs + a * parts, a ? 1 : parts, rounds.coins[a], dense[parts + a]);
    };
    for (int a = 0; a < 2; a++) {
      const Mail mail = c.mail();
      const int blocks = 3 * std::min<i64>((size >> 3 * a + 3) / THREADS + 1, 2 * c.sms);
      sumBlock<<<blocks, THREADS, 0, c.stream>>>(inputs + a * parts, a ? 1 : parts, totals, a ? Exts{} : masks, phi, mail);
      if (a == 0) {
        if (!narrow) lay();
        sigma = ((const Round *)c.await(mail, c.id))->masks;
        const Ext mu = Rounds::overCube(sigma.of[0]);
        c.send(&mu, sizeof mu), c.work(work);
        rounds.eps = coinOf(c.coins().string(0)), rounds.claim = mu + rounds.eps * sigma.phi;
      }
      std::array<Ext, POINTS> h{};
      for (int k = 0; k < c.cards; k++)
        for (int e = 0; const Ext &x : ((const Round *)c.await(mail, k))->at) h[e++] += x;
      toCoefficients(h);
      for (int e = 0; e < POINTS; e++) h[e] = rounds.eps * h[e] + sigma.of[a][e];
      if (a == 0) h[0] += Rounds::overCube(sigma.of[1]);
      c.send(h.data(), PRODUCT * sizeof(Ext)), c.send(h.data() + PRODUCT + 1, PRODUCT * sizeof(Ext)), c.work(work);
      rounds.take(c, a, h), bind(a);
    }

    const Mix &mix = rounds.mix;
    for (const auto &[root, message, out, weights] : roots)
      foldRows<<<std::min<i64>(2 * c.sms, out.n / PAGE), THREADS, 0, c.stream>>>(message.first, root->mix = mix, out.p, weights.p);

    setMasks<<<1, 2 * POINTS, 0, c.stream>>>(rounds.weights(), maskWeights, phi);
    Bound bound{dense.back().weights, inverse(mix.back())};
    for (int k = 0; k + 1 < parts; k++) spreads[k](bound), bound.bound.p += dense[k].weights.n / ROWS;
    if (byPlace.count) spreadPlaces<<<byPlace.count, THREADS, 0, c.stream>>>(byPlace, bound);
  };
}

// The last row is short, so every card's thread runs this sum-check on the host.
INSTRUCTION(bitend) {
  const i64 len = j["len"].num(), step = std::bit_ceil<u64>(len), blocks = j["blocks"].num();
  const Exts out = extsAt(c, j["out"]), weights = extsAt(c, j["weights"]), masks = extsAt(c, j["masks"]), maskWeights = extsAt(c, j["maskw"]), phi = phiOf(c, j);
  REQUIRE(out.n == len && weights.n == len && step * c.cards <= 1 << 3 * blocks);
  return [=, &c, work = j["work"].num()] {
    auto fetch = [&](Exts from, i64 n, i64 size, bool each) {
      std::vector<Ext> all(size);
      for (int h = 0; h < WORDS; h++)
        for (const u64 *words = (const u64 *)c.fetch(from.p + h * from.n, 8 * n, each); i64 i : std::views::iota(0l, n * (each ? c.cards : 1))) all[i / n * step + i % n].w[h] = words[i];
      return all;
    };
    auto put = [&](Exts to, const std::vector<Ext> &values) {
      for (int h = 0; h < WORDS; h++) {
        std::vector<u64> words;
        for (Ext x : values) words.push_back(x.w[h]);
        c.upload(to.p + h * to.n, words);
      }
    };
    std::vector<Ext> M = fetch(out, len, 1 << 3 * blocks, true), W = fetch(weights, len, M.size(), true), sigma = fetch(masks, POINTS * blocks, POINTS * blocks, false), onIndex{Ext{1}};
    Ext claim = Rounds::overCube(&sigma[0]), pi{1};
    c.send(&claim, sizeof claim), c.work(work);
    const Ext eps = coinOf(c.coins().string(0));
    if (phi.p) claim += eps * fetch(phi, 1, 1, false)[0];
    for (i64 a = 0, n = M.size() / 8; a < blocks; a++, n /= 8) {
      std::array<Ext, POINTS> h{};
      for (i64 i = 0; i < n && 8 * i * (M.size() / 8 / n) < step * c.cards; i++)
        for (int e = 0; e < POINTS; e++) {
          Ext x{}, w{};
          for (int k = 0; k < 8; k++)
            if ((e % 3 == 2 || e % 3 == k % 2) && (e / 3 % 3 == 2 || e / 3 % 3 == k / 2 % 2) && (e / 9 == 2 || e / 9 == k / 4)) x += M[8 * i + k], w += W[8 * i + k];
          h[e] += x * w;
        }
      toCoefficients(h);
      for (int e = 0; e < POINTS; e++) h[e] = eps * h[e] + sigma[POINTS * a + e];
      if (a + 1 < blocks) h[0] += Rounds::overCube(&sigma[POINTS * (a + 1)]);
      c.send(h.data(), PRODUCT * sizeof(Ext)), c.send(h.data() + PRODUCT + 1, PRODUCT * sizeof(Ext)), c.work(work);
      Rounds round{.eps = eps, .claim = claim};
      round.take(c, 0, h), claim = round.claim, pi = pi * round.pi(0);
      for (const Ext others = inverse(eps * pi); int e : std::views::iota(0, POINTS)) sigma[POINTS * a + e] = round.monomials[0][e] * others;
      for (auto *v : {&M, &W})
        for (i64 i = 0; i < n; i++) {
          Ext sum{};
          for (int k = 0; k < 8; k++) sum += round.mix[k] * (*v)[8 * i + k];
          (*v)[i] = sum;
        }
      std::vector<Ext> more;
      for (int k = 0; k < 8; k++)
        for (Ext x : onIndex) more.push_back(x * round.mix[k]);
      onIndex = more;
    }
    std::vector<Ext> own(onIndex.begin() + c.id * step, onIndex.begin() + c.id * step + len);
    for (const Ext scale = W[0] * inverse(pi); Ext &x : own) x = x * scale;
    put(weights, own), put(maskWeights, sigma);
    if (phi.p) put(phi, {claim * inverse(eps * pi)});
  };
}

Step prepareCoins(Card &c, const Json &j) {
  const Exts out = extsAt(c, j["out"]);
  const u64 first = j["first"].num() + c.buffer(j["out"]).each * c.id * out.n;
  return [=, &c] { coinsKernel<<<out.n, 1, 0, c.stream>>>(c.coins(first), out); };
}

INSTRUCTION(lift) {
  return [&c, out = c.at<Fe>(j["out"]), in = extsAt(c, j["in"]), w = c.at<Fe>(j["w"]), n = j["n"].num()] { liftBits<<<ceilDiv(n, 8), 256, 0, c.stream>>>(out, in, w, n); };
}

INSTRUCTION(unpack) {
  return [&c, out = c.at<Fe>(j["out"]), in = extsAt(c, j["in"]), n = j["n"].num()] {
    if (n) unpackKernel<<<n, 128, 0, c.stream>>>(out, in);
  };
}

}  // namespace binary
