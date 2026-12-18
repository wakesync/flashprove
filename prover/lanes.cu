// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The instruction "lanes" (spec/MACHINE.md, section 6).
//
// The whole polynomial is taken as a weighted sum of squares. Its linear part is a short sum of products x y of vectors
// on the lanes, the *pairs*, and 4 x y = (x + y)^2 - (x - y)^2 turns that into two more tables, the "sides".
//
// A pass gives the messages of two or three rounds as a *grid*: the sums of squares at the points {0, 1, slope} of each
// variable, the first variable fastest. The passes are: rows (and a grid on lane bits 3 and 4), those bits (and a grid
// on bits 0 to 2), those bits with the exchange between cards, a grid on the cards, and the cards.
//
// Where chunks repeat (padding.h), those that stand for equally many form a table of their own, with their weights added.
//
//
#include "padding.h"
#include "places.h"
#include "rounds.h"
#include "unreduced.cuh"

namespace {

// ---- Grids

constexpr int POINTS = 27;
struct Grid {
  unsigned long long limbs[POINTS][4];  // totals of the elements' 32-bit limbs
};

// One thread's part of a grid on two variables.
struct Squares {
  SquareSum at[9];

  // Also turns the four values into the coefficients of 1, X, Y and X Y.
  // No message has a coefficient of X, so a grid can do without its point (1, 1, ...).
  DEVICE void add(Fe (&f)[4], bool withOnes = true) {
    if (withOnes) at[4].add(f[3]);
    const Fe low = f[1] - f[0], high = f[3] - f[2];
    const Fe points[9] = {f[0], f[1], low, f[2], f[3], high, f[2] - f[0], f[3] - f[1], high - low};
    UNROLL for (int i = 0; i < 9; i++)
      if (i != 4) at[i].add(points[i]);
    f[1] = points[2], f[2] = points[6], f[3] = points[8];
  }

  // The whole warp calls this.
  DEVICE void addTo(Grid *grid, int first, Fe weight) const {
    const int lane = threadIdx.x % 32;
    Fe mine{};
    UNROLL for (int i = 0; i < 9; i++) {
      const Fe total = warpSum(at[i].value());
      if (lane == i) mine = total;
    }
    mine *= weight;
    UNROLL for (int k = 0; k < 4; k++)
      if (lane < 9) atomicAdd(&grid->limbs[first + lane][k], u32(wide(mine) >> 32 * k));
  }
};

__global__ void postGrid(const Grid *grid, Mail mail) {
  Fe total{};
  for (int k = 3; k >= 0; k--) total = mulAdd(total, Fe{1ull << 32}, Fe{grid->limbs[threadIdx.x][k]});
  mail.data[threadIdx.x] = total;
  __syncthreads();
  if (threadIdx.x == 0) mail.post();
}

// ---- The rows
//
// A *team* of eight threads takes a place, and its member l has the lanes l, l + 8, l + 16 and l + 24. A warp's four
// teams take four neighbouring a, a *quad*, through all chunks. The list of all (quad, chunk) is cut into equal shares,
// one for each *crew*: two warps that look f up in turn, and one that collects it.

constexpr int MAX_ROWS = 384;
constexpr int CREWS = 4;  // in a block

// Some distinct chunks of a table, in equal runs with equal gaps. The rank of all others is past them.
struct Part : Distinct {
  u32 repeats = 1, first = 0, reciprocal = 0, gap = 0;  // 2^31 over a run's length

  DEVICE u32 chunk(u32 number) const { return first + number + __umulhi(2 * number, reciprocal) * gap; }  // in place of the list
};

struct Table {
  const uint4 *planes;
  u32 A, J2, chunks, R, groups, quads, share, crews;
  bool balance;  // --balance wants the first round's whole polynomial
  Part part;
  u32 pitch;  // the whole table's J2
  const Fe *singleK, *omega, *v, *mix;
  const std::pair<const Fe *, const Fe *> *claims;  // wa and wl
  Fe *k;
  Shifted *shiftedOmega;
  Fe *f;         // [place][32], or [place][8] if it is read twice
  bool twice;
  const Shifted *bound;  // in its second reading, the weights that bind lane bits 3 and 4
  Fe *weighted;  // [quad + crew][team][32]: a crew's sums of omega f
  Fe *plain;     // [crew][team][32]: its sums of f
};

struct Cursor {
  u32 quad, chunk, j2, row;  // j1 A + the first team's a

  DEVICE Cursor(const Table &t, u32 i) : quad(i / t.chunks), chunk(i % t.chunks), j2(chunk % t.J2), row(chunk / t.J2 * t.A + 4 * quad) {}
  DEVICE void advance(const Table &t) {
    if (++j2 == t.J2) j2 = 0, row += t.A;
    if (++chunk == t.chunks) chunk = 0, row = 4 * ++quad;
  }
};

// One warp puts and another takes, in turn.
struct Handover {
  Fe *slots;
  u32 number;

  enum { EMPTY, FULL };
  DEVICE void wait(int state) const { asm volatile("bar.sync %0, 64;" ::"r"(2 * number + state) : "memory"); }
  DEVICE void signal(int state) const { asm volatile("bar.arrive %0, 64;" ::"r"(2 * number + state) : "memory"); }
  DEVICE void put(const Fe (&f)[4], bool first) const {
    if (!first) wait(EMPTY);
    UNROLL for (int b = 0; b < 4; b++) slots[128 * number + 32 * b + threadIdx.x % 32] = f[b];
    signal(FULL);
  }
  DEVICE void take(Fe (&f)[4], bool last) const {
    __syncwarp();
    wait(FULL);
    UNROLL for (int b = 0; b < 4; b++) f[b] = slots[128 * number + 32 * b + threadIdx.x % 32];
    if (!last) signal(EMPTY);
  }
};

// Rows are looked up in groups of eight. A slab has the sums of lambda for 8, 4, 2 or 1 groups as [byte][8 columns], with
// fewer groups repeated. A team reads eight different columns at once, so that no two members meet in a bank.
struct Slab {
  static constexpr int SIZE = 256 * 8;
  HD static constexpr int count(int allGroups) { return allGroups / 8 + allGroups / 4 % 2 + allGroups / 2 % 2 + allGroups % 2; }
  int first = 0, groups = 0;

  DEVICE Slab(int allGroups, int number) {
    for (int i = 0; i <= number; i++) first += groups, groups = allGroups - first >= 8 ? 8 : allGroups - first >= 4 ? 4 : allGroups - first;
  }
  // A group is four rows from each half of its slab, so that a team's loads have no gaps.
  DEVICE int row(int column, int half) const { return 8 * first + 4 * (half * groups + (column & (groups - 1))); }
};

// For 256 threads.
DEVICE void fillSlabs(const Table &t, Fe *slabs, const Fe *lambda) {
  for (int s = 0; s < Slab::count(t.groups); s++) {
    const Slab slab(t.groups, s);
    Fe sums[8] = {};  // this thread's bytes share their five low bits
    UNROLL for (int bit = 0; bit < 8; bit++) {
      const int row = slab.row(threadIdx.x, bit / 4) + bit % 4, done = (1 << bit) / 32;
      const Fe x = row < t.R ? lambda[row] : Fe{};
      if (threadIdx.x / 8 >> bit & 1) sums[0] += x;
      UNROLL for (int i = 0; i < done; i++) sums[done + i] = sums[i] + x;
    }
    UNROLL for (int i = 0; i < 8; i++) slabs[s * Slab::SIZE + 256 * i + threadIdx.x] = sums[i];
  }
}

// Takes the eight words of this member's group. Gives in x[i] its four lanes' bytes of the group in column l + i.
DEVICE void transpose(u32 (&x)[8], uint4 low, uint4 high, int groups) {
  const u32 l = threadIdx.x % 8, words[8] = {low.x, low.y, low.z, low.w, high.x, high.y, high.z, high.w};
  // Rotate the words, then the columns of bits, and then the words again, at their new owners.
  UNROLL for (int i = 0; i < 8; i++) x[i] = __funnelshift_l(words[i], words[i], i);
  UNROLL for (int bit = 2; bit >= 0; bit--) {
    const u32 pattern = bit == 2 ? 0xf0f0f0f0 : bit ? 0xcccccccc : 0xaaaaaaaa, moves = __funnelshift_l(pattern, pattern, l);
    u32 y[8];
    UNROLL for (int i = 0; i < 8; i++)  // moves ? the other word : this one, bit by bit
      asm("lop3.b32 %0, %1, %2, %3, 0xca;" : "=r"(y[i]) : "r"(moves), "r"(x[(i + (1 << bit)) % 8]), "r"(x[i]));
    UNROLL for (int i = 0; i < 8; i++) x[i] = y[i];
  }
  UNROLL for (int i = 0; i < 8; i++) {
    if (i && i < groups) x[i] = __shfl_sync(~0u, x[i], l + i, 8);
    x[i] = __funnelshift_r(x[i], x[i], l);
  }
}

// Makes f at every second step of a share, for a table whose rows fill more than FEWER groups.
template <int FEWER, int GROUPS> DEVICE void lookUp(const Table &t, const Fe *slabs, Cursor at, Handover out) {
  constexpr int SLABS = Slab::count(GROUPS);
  const u32 l = threadIdx.x % 8, team = threadIdx.x / 8 % 4;
  uint4 words[SLABS][2];
  // Past the last a or the last row, it reads other words, which count for nothing.
  auto load = [&] {
    u32 number = (at.row + team) * t.pitch + t.part.chunk(at.j2) & -u32(4 * at.quad + team < t.A);
    asm("" : "+r"(number));
    const uint4 *place = t.planes + (u64)number * (t.R / 4);
    UNROLL for (int s = 0; s < SLABS; s++)
      UNROLL for (int half = 0; half < 2; half++) {
        const Slab slab(GROUPS, s);
        const u32 i = slab.row(0, half) / 4, mine = l % slab.groups;
        words[s][half] = __ldcs(slab.row(7, half) <= 8 * FEWER ? place + mine + i : place + min(i + mine, t.R / 4 - 1));
      }
  };
  load();
  for (u32 step = 0; step < t.share; step += 2) {
    u32 x[SLABS][8];
    UNROLL for (int s = 0; s < SLABS; s++) transpose(x[s], words[s][0], words[s][1], Slab(GROUPS, s).groups);
    at.advance(t), at.advance(t);
    load();
    __syncwarp();  // behind the loads
    Sum f[4];
    UNROLL for (int s = 0; s < SLABS; s++)
      UNROLL for (int i = 0; i < 8; i++)
        UNROLL for (int b = 0; b < 4; b++) {
          if (i >= Slab(GROUPS, s).groups) continue;
          const Fe entry = *(Fe *)((char *)(slabs + s * Slab::SIZE) + __dp4a(x[s][i], 128u << 8 * b, (l + i) % 8 * 16));
          if (s || i) f[b].add(entry);
          else f[b].low = entry;
        }
    out.put({f[0].value(), f[1].value(), f[2].value(), f[3].value()}, step == 0);
  }
}

// The numbers of groups that have code of their own.
HD constexpr int groupsFor(int R) { return roundUp(R, R <= 128 || R > 352 ? 64 : R > 256 || (R - 1) % 32 >= 8 ? 16 : 8) / 8; }

template <int FEWER = 0> DEVICE void lookUpAny(const Table &t, const Fe *slabs, Cursor at, Handover out) {
  if constexpr (8 * FEWER < MAX_ROWS) {
    constexpr int GROUPS = groupsFor(8 * FEWER + 1);
    if (t.groups == GROUPS) lookUp<FEWER, GROUPS>(t, slabs, at, out);
    else lookUpAny<GROUPS>(t, slabs, at, out);
  }
}

// Stores f and makes its sums.
DEVICE void collect(const Table &t, u32 crew, Fe *slots, Grid *grid) {
  const u32 l = threadIdx.x % 8, team = threadIdx.x / 8 % 4;
  Squares squares;
  Sum plain[4];
  Cursor at(t, crew * t.share);
  for (u32 step = 0; step < t.share;) {
    const u32 quad = at.quad;
    ProductSum weighted[4];
    for (; step < t.share && at.quad == quad; step++, at.advance(t)) {
      const Shifted omega = t.shiftedOmega[at.chunk];
      Fe f[4];
      Handover{slots, crew % CREWS * 2 + step % 2}.take(f, step + 2 >= t.share);
      if (4 * quad + team >= t.A) continue;
      UNROLL for (int b = 0; b < 4; b++) plain[b].add(f[b]), weighted[b].add(f[b], omega);
      squares.add(f, t.balance);
      if (t.twice) continue;
      UNROLL for (int b = 0; b < 4; b++) storeOnce(t.f + 32ull * ((at.row + team) * t.J2 + at.j2) + l + 8 * b, f[b]);
    }
    if (quad >= t.quads) continue;
    UNROLL for (int b = 0; b < 4; b++) t.weighted[128ull * (quad + crew) + 32 * team + l + 8 * b] = weighted[b].value();
  }
  UNROLL for (int b = 0; b < 4; b++) t.plain[128 * crew + 32 * team + l + 8 * b] = plain[b].value();
  squares.addTo(grid, 0, t.k[0]);
}

DEVICE void collectBound(const Table &t, u32 crew, Fe *slots) {
  const u32 l = threadIdx.x % 8, team = threadIdx.x / 8 % 4;
  const Shifted w[3] = {t.bound[1], t.bound[2], t.bound[3]};
  Cursor at(t, crew * t.share);
  for (u32 step = 0; step < t.share; step++, at.advance(t)) {
    Fe f[4];
    Handover{slots, crew % CREWS * 2 + step % 2}.take(f, step + 2 >= t.share);
    ProductSum sum{{f[0]}};
    sum.add(f[1] - f[0], w[0]), sum.add(f[2] - f[0], w[1]), sum.add(f[3] - f[2] - (f[1] - f[0]), w[2]);
    if (4 * at.quad + team < t.A) storeOnce(t.f + 8ull * ((at.row + team) * t.J2 + at.j2) + l, sum.value());
  }
}

constexpr int REGISTERS = 168;  // a thread's at the start; a crew then shares its registers out again

__global__ void __launch_bounds__(96 * CREWS, 1) bindRows(Table t, const Fe *lambda, Grid *grid) {
  extern __shared__ Fe slabs[];
  __shared__ Fe slots[2 * CREWS * 128];
  const u32 warp = __shfl_sync(~0u, threadIdx.x / 32, 0), role = warp / CREWS, crew = blockIdx.x * CREWS + warp % CREWS;
  cudaTriggerProgrammaticLaunchCompletion();  // the next table takes what this one leaves idle
  if (role < 2) fillSlabs(t, slabs, lambda);
  __syncthreads();
  if (role < 2) {
    asm volatile("setmaxnreg.dec.sync.aligned.u32 %0;" ::"n"(REGISTERS - 24));
    lookUpAny(t, slabs, Cursor(t, crew * t.share + role), {slots, crew % CREWS * 2 + role});
  } else {
    asm volatile("setmaxnreg.inc.sync.aligned.u32 %0;" ::"n"(REGISTERS + 48));
    if (t.bound) collectBound(t, crew, slots);
    else collect(t, crew, slots, grid);
    if (crew == 0) cudaGridDependencySynchronize();  // so that the launches end in order
  }
}

__global__ void shiftOmega(const Table *tables) {
  const Table &t = tables[blockIdx.y];
  if (blockIdx.x == 0 && threadIdx.x < 2) t.k[threadIdx.x] = t.singleK[threadIdx.x] * Fe{t.part.repeats};
  const u32 sharers = t.part.repeats > 1 ? 32 : 1;
  for (u32 i = (blockIdx.x * 256 + threadIdx.x) / sharers; i < t.chunks; i += gridDim.x * 256 / sharers) {
    Fe omega = t.omega[t.part[i]], others{};
    if (sharers > 1) {
      for (u32 chunk = t.part[i] + 1 + threadIdx.x % 32; chunk < (i / t.part.count + 1) * t.part.all; chunk += 32)
        if (t.part.rank(chunk) == i) others += t.omega[chunk];
      omega += warpSum(others);
    }
    if (threadIdx.x % sharers == 0) t.shiftedOmega[i] = shifted(omega);
  }
}

// Some pairs. For v there is one for each a, which serves all tables that share it. For a claim, and for the term with
// k[1], there is one for each crew of the table.
struct Pairs {
  enum { PLAIN = -2, V };
  int claim;
  u32 table, tables, n, first;
};

__global__ void __launch_bounds__(256) makeSides(const Table *tables, const Pairs *all, const Fe *cardw, Fe *plus, Fe *minus) {
  const Pairs p = all[blockIdx.y];
  const Table &t = tables[p.table];
  const u32 lane = threadIdx.x % 32;
  for (u32 i = 8 * blockIdx.x + threadIdx.x / 32; i < p.n; i += 8 * gridDim.x) {
    Acc sum;
    Fe y;
    if (p.claim == Pairs::V) {
      y = *cardw * loadOnce(t.v + 32ull * i + lane);
      for (const Table *u = &t; u < &t + p.tables; u++) {
        if (i >= u->A) continue;
        for (u32 start = i / 4 * u->chunks, crew = start / u->share; crew * u->share < start + u->chunks; crew++)
          sum.add(u->weighted[32ull * (i + 4 * crew) + lane], u->mix[0]);
      }
    } else if (p.claim == Pairs::PLAIN) {
      y = t.k[1];
      UNROLL for (int team = 0; team < 4; team++) sum.add(t.plain[128 * i + 32 * team + lane], Fe{1});
    } else {
      const auto [wa, wl] = t.claims[p.claim];
      y = *cardw * t.mix[1 + p.claim] * wl[lane];
      for (u32 quad = i * t.share / t.chunks; quad < t.quads && quad * t.chunks < (i + 1) * t.share; quad++)
        UNROLL for (int team = 0; team < 4; team++)  // past the last a the sums are 0
          sum.add(t.weighted[128ull * (quad + i) + 32 * team + lane], wa[min(4 * quad + team, t.A - 1)]);
    }
    const Fe x = sum.value();
    plus[32ull * (p.first + i) + lane] = x + y, minus[32ull * (p.first + i) + lane] = x - y;
  }
}

// ---- The later passes, on tables and sides alike

struct Piece {
  Fe *f;  // [place][lanes]. The next pass leaves [8][32 places] at the start of every 32 places.
  u32 places, lanes;
  const Fe *weight;
  CardShare share;
  Fe *inbox;  // [card][item]
  Fe *out;    // null for a side
  CardShare all;  // with the chunks that the part lacks
  bool tailed;    // with zeros
  Distinct part;
  Peers<Fe> inboxes;
};

__global__ void __launch_bounds__(128, 3) squareSides(const Piece *sides, bool balance, Grid *grid) {
  const Piece &p = sides[blockIdx.y];
  Squares squares;
  for (u32 i = 16 * blockIdx.x + threadIdx.x / 8; i < p.places; i += 16 * gridDim.x) {
    Fe x[4], *own = p.f + 32ull * i + threadIdx.x % 8;
    UNROLL for (int b = 0; b < 4; b++) x[b] = own[8 * b];
    squares.add(x, balance);
    UNROLL for (int b = 1; b < 4; b++) own[8 * b] = x[b];
  }
  __syncwarp();
  squares.addTo(grid, 0, *p.weight);
}

struct Weights {
  Shifted w[8];
};

// A grid on three variables: lane bits 0 to 2, after binding the other two by the given monomials, or the cards.
// Three warps take one point of the third variable each.
template <bool LANES>
__global__ void __launch_bounds__(128, 3) gridOfEight(const Piece *pieces, Weights monomials, int cards, Grid *grid) {
  __shared__ Fe values[8][33];
  const Piece p = pieces[blockIdx.y];
  const u32 n = LANES ? p.places : p.share.count, l = threadIdx.x % 8, lane = threadIdx.x % 32, warp = threadIdx.x / 32;
  const u32 blocks = min(gridDim.x, (n + 511) / 512);
  if (blockIdx.x >= blocks) return;

  Fe ahead[2][4] = {};
  auto loadAhead = [&](u32 first) {
    UNROLL for (int h = 0; h < 2; h++) {
      const u64 place = first + 16 * h + threadIdx.x / 8;
      if (place >= n) continue;
      if (LANES) {
        UNROLL for (int b = 0; b < 4; b++)
          if (8 * b < p.lanes) ahead[h][b] = loadOnce(p.f + p.lanes * place + 8 * b + l);
      } else if (l < cards) {
        ahead[h][0] = p.inbox[l * p.share.count + place];
      }
    }
  };

  loadAhead(32 * blockIdx.x);
  Squares squares;
  for (u32 first = 32 * blockIdx.x; first < n; first += 32 * blocks) {
    UNROLL for (int h = 0; h < 2; h++) {
      Fe x = ahead[h][0];
      if (LANES) {
        ProductSum sum{{x}};
        UNROLL for (int b = 1; b < 4; b++) sum.add(ahead[h][b], monomials.w[b]);
        x = sum.value();
      }
      values[l][16 * h + threadIdx.x / 8] = x;
    }
    loadAhead(first + 32 * blocks);
    __syncthreads();
    Fe x[4] = {};
    if (warp < 3) {
      UNROLL for (int i = 0; i < 4; i++) x[i] = values[warp ? 4 + i : i][lane];
      UNROLL for (int i = 0; i < 4; i++)
        if (warp == 2) x[i] -= values[i][lane];
    } else if (LANES) {
      UNROLL for (int i = 0; i < 8; i++) storeOnce(p.f + (u64)p.lanes * first + 32 * i + lane, values[i][lane]);
    }
    __syncthreads();
    if (warp < 3 && first + lane < n) squares.add(x);
  }
  if (warp < 3) squares.addTo(grid, 9 * warp, *p.weight);
}

// Binds lane bits 0 to 2 and hands each place to the card that holds it.
__global__ void __launch_bounds__(256) bindLanes(const Piece *pieces, Weights eq, int card, int cards) {
  const Piece p = pieces[blockIdx.y];
  const u32 keeper = blockIdx.x % cards;
  Fe *to = pieces[blockIdx.y].inboxes.p[keeper] + (size_t)card * p.share.count;
  for (u32 item = blockIdx.x / cards * 256 + threadIdx.x; item < p.share.count; item += gridDim.x / cards * 256) {
    const u32 i = p.share.place(keeper, item);
    ProductSum sum;
    if (i != ABSENT) {
      UNROLL for (int l = 0; l < 8; l++) sum.add(loadOnce(p.f + 32ull * p.lanes * (i / 32) + 32 * l + i % 32), eq.w[l]);
    }
    to[item] = sum.value();
  }
}

// Binds all cards, or each half of them for itself.
__global__ void __launch_bounds__(256) bindCards(const Piece *pieces, Weights eq, int cards, u32 outRuns) {
  const Piece p = pieces[blockIdx.y];
  for (u32 item = blockIdx.x * 256 + threadIdx.x; item < p.all.count; item += gridDim.x * 256) {
    const u32 i = p.part.rank(item);
    if (i >= p.share.count && !p.tailed) continue;
    Fe x[MAX_CARDS];
    UNROLL for (int k = 0; k < MAX_CARDS; k++) x[k] = k < cards && i < p.share.count ? loadOnce(p.inbox + (blockIdx.z * cards + k) * p.share.count + i) : Fe{};
    ProductSum sum;
    UNROLL for (int k = 0; k < MAX_CARDS; k++)
      if (k < cards) sum.add(x[k], eq.w[k]);
    p.out[blockIdx.z * outRuns + p.all.entry(item)] = sum.value();
  }
}

// Runs the rounds of a grid's first variables. Returns eq at their coins, or the coins' monomials.
Weights runRounds(Card &c, Rounds &rounds, const Grid *grid, int count, bool monomials = false) {
  Mail mail = c.mail();
  postGrid<<<1, POINTS, 0, c.stream>>>(grid, mail);
  Fe at[POINTS];
  std::copy_n(c.await(mail, c.id), POINTS, at);
  Fe w[8] = {Fe{1}};
  for (int round = 0, rest = POINTS / 3; round < count; round++, rest /= 3) {
    Fe h[3] = {};
    for (int i : {0, 1, 3, 4})  // where the later variables are 0 or 1
      for (int k = 0; k < 3 && i < rest; k++) h[k] += at[3 * i + k];
    const Fe r = rounds.next({h[0], h[1] - h[0] - h[2], h[2]});
    for (int i = 0; i < rest; i++) at[i] = at[3 * i] + r * (at[3 * i + 1] - at[3 * i] + (r - Fe{1}) * at[3 * i + 2]);
    for (int i = 0, n = 1 << round; i < n; i++) {
      w[n + i] = w[i] * r;
      if (!monomials) w[i] -= w[n + i];
    }
  }
  Weights weights;
  for (int i = 0; i < 8; i++) weights.w[i] = shifted(w[i]);
  return weights;
}

std::vector<Part> partsOf(Card &c, const Sources &sources) {
  std::vector<Part> parts(sources.empty());
  std::map<u32, std::vector<u32>> chunks;  // by how many each stands for
  for (u32 i = 0; i < sources.size(); i++)
    if (sources[i] == i) chunks[std::ranges::count(sources, i)].push_back(i);
  for (auto &[repeats, own] : chunks)
    while (own.size()) {
      Part &part = parts.emplace_back();
      std::vector<u32> ranks(sources.size(), 1 << 30);
      u32 run = 1, n = 0;
      while (run < own.size() && !(part.gap = own[run] - own[0] - run)) run++;
      for (; n < own.size() && own[n] == own[0] + n + n / run * part.gap; n++) ranks[own[n]] = n;
      for (u32 i = 0; i < sources.size(); i++) ranks[i] = ranks[sources[i]];
      part.items = c.constant(own), part.ranks = c.constant(ranks), part.count = n, part.all = sources.size();
      part.repeats = repeats, part.first = own[0], part.reciprocal = ceilDiv(1u << 31, run);
      own.erase(own.begin(), own.begin() + n);
    }
  return parts;
}

}  // namespace

INSTRUCTION(lanes) {
  const Fe *lambda = c.at<Fe>(j["lambda"]), *cardw = c.at<Fe>(j["cardw"]) + c.id;
  const Fe quarter = inverse(Fe{4}), *quarters = c.constant(std::vector<Fe>{quarter, -quarter});
  const int halves = j["sides"].num(1), cardBits = ceilLog2(c.cards / halves);
  auto rounds = std::make_shared<Rounds>(c, j, 5 + cardBits, 2);
  Grid *grids = c.scratch<Grid>(3);

  auto slabBytes = [](int groups) { return Slab::count(groups) * Slab::SIZE * sizeof(Fe); };
  cudaFuncAttributes kernel;
  CUDA(cudaFuncGetAttributes(&kernel, bindRows));
  REQUIRE(kernel.numRegs == REGISTERS);
  CUDA(cudaFuncSetAttribute(bindRows, cudaFuncAttributeMaxDynamicSharedMemorySize, slabBytes(groupsFor(MAX_ROWS))));

  std::vector<Table> tables;
  std::vector<Piece> pieces;
  std::vector<Pairs> withV, byCrew;
  const CardShares u(j, c.cards);
  Fe *out = c.at<Fe>(j["out"]);
  u32 pairs = 0, pitch = 1;
  i64 skipped = 0;
  auto shareOf = [&](u32 J1, u32 A, u32 J2) { return CardShare(J1, A, J2, j["block"].num(), c.cards, pitch); };
  auto addPiece = [&](u32 J1, u32 A, u32 J2, const Fe *weight, u32 lanes = 32) {
    pieces.push_back({(Fe *)c.scratchApart(lanes * roundUp(J1 * A * J2, 32) * sizeof(Fe)), J1 * A * J2, lanes, weight, shareOf(J1, A, J2)});
    return pieces.back().f;
  };
  for (const u32 *first = u.firsts.data(); const Json &table : j["tables"]) {
    const i64 J1 = table["J1"].num(), A = table["A"].num(), places = J1 * A * table["J2"].num(), R = table["R"].num();
    REQUIRE(R > 0 && R <= MAX_ROWS && R % 4 == 0 && places > 0 && places < 1 << 30);
    const bool twice = table["twice"].flag() || c.parks();
    const i64 each = twice ? 9 : 33;
    pitch = table["pitch"].num(1);
    skipped += each * places + 33 * A;
    const bool skips = J1 * A % c.cards == 0 && table["J2"].num() > 1 && table["J2"].num() < 1 << 15 && rowsOf(c, c.buffer(table["planes"])) == J1 * A;
    for (const Part &part : partsOf(c, sourcesOf(c, skips * places, {&c.buffer(table["planes"])}))) {
      const i64 J2 = part.among(table["J2"].num()), chunks = J1 * J2;
      Table t{c.at<uint4>(table["planes"]), (u32)A, (u32)J2, (u32)chunks, (u32)R, (u32)groupsFor(R), (u32)ceilDiv(A, 4)};
      REQUIRE((size_t)t.planes % 16 == 0);
      t.share = 2 * ceilDiv(t.quads * chunks, 2 * c.sms * CREWS);
      t.crews = roundUp(ceilDiv(t.quads * chunks, t.share), CREWS);
      t.balance = rounds->balance, t.part = part, t.pitch = table["J2"].num();
      t.singleK = c.at<Fe>(table["k"]), t.omega = c.at<Fe>(table["omega"]), t.v = c.at<Fe>(table["v"]);
      std::vector<std::pair<const Fe *, const Fe *>> claims;
      for (const Json &claim : table["claims"]) claims.emplace_back(c.at<Fe>(claim["wa"]), c.at<Fe>(claim["wl"]));
      t.mix = table.has("mix") ? c.at<Fe>(table["mix"]) : c.constant(std::vector(1 + claims.size(), Fe{1})), t.claims = c.constant(claims);
      t.k = c.scratch<Fe>(2), t.shiftedOmega = c.scratch<Shifted>(chunks);
      t.twice = twice, t.f = addPiece(J1, A, J2, t.k, t.twice ? 8 : 32);
      pieces.back().out = out + *first, pieces.back().all = shareOf(J1, A, t.pitch), pieces.back().part = part;
      t.weighted = c.scratch<Fe>(128ull * (t.quads + t.crews)), t.plain = c.scratch<Fe>(128 * t.crews);
      skipped -= A * (each * chunks + 33);
      const u32 number = tables.size();
      if (!number || tables.back().v != t.v) withV.push_back({Pairs::V, number, 0, 0, 0});
      withV.back().tables++, withV.back().n = std::max(withV.back().n, t.A);
      for (u32 i = 0; i <= claims.size(); i++) byCrew.push_back({i < claims.size() ? (int)i : Pairs::PLAIN, number, 1, t.crews, 0});
      tables.push_back(t);
    }
    first++;
  }
  pitch = 1;
  // Memory is the whole frame's, so that a batch's size tells nothing, but under hollow.
  for (; skipped > 0 && !c.config().has("hollow"); skipped -= 1 << 24) c.scratchApart(std::min<i64>(skipped, 1 << 24) * sizeof(Fe));
  for (auto *list : {&withV, &byCrew})
    for (Pairs &p : *list) p.first = pairs, pairs += p.n;
  Fe *plus = addPiece(1, pairs, 1, quarters), *minus = addPiece(1, pairs, 1, quarters + 1);
  auto sidesOf = [&](const std::vector<Pairs> &list, int blocks) {
    return [=, &c, grid = dim3(blocks, list.size()), tables = c.constant(tables), all = c.constant(list)] {
      makeSides<<<grid, 256, 0, c.stream>>>(tables, all, cardw, plus, minus);
    };
  };
  const Step sides[] = {sidesOf(withV, 32 * c.sms), sidesOf(byCrew, ceilDiv(CREWS * c.sms, 8))};

  i64 runs = 0;
  for (Piece &p : pieces) runs += p.share.count;
  Fe *inbox = c.scratch<Fe>(runs * c.cards);
  for (size_t i = 0, done = 0; i < pieces.size(); done += pieces[i++].share.count) {
    Piece &p = pieces[i];
    p.inbox = inbox + done * c.cards, p.inboxes = c.peers(p.inbox);
  }

  const Table *allTables = c.constant(tables);
  const Piece *allPieces = c.constant(pieces);
  const int n = tables.size();
  Shifted *bound = c.scratch<Shifted>(4);

  return [=, &c] {
    rounds->start();
    CUDA(cudaMemsetAsync(grids, 0, 3 * sizeof(Grid), c.stream));
    shiftOmega<<<dim3(32, n), 256, 0, c.stream>>>(allTables);
    for (const Table &t : tables) {
      if (&t == &tables[0]) bindRows<<<t.crews / CREWS, 96 * CREWS, slabBytes(t.groups), c.stream>>>(t, lambda, grids);
      else c.launchEarly(bindRows, t.crews / CREWS, 96 * CREWS, slabBytes(t.groups), t, lambda, grids);
    }
    for (const Step &step : sides) step();
    squareSides<<<dim3(3 * c.sms / 2, 2), 128, 0, c.stream>>>(allPieces + n, rounds->balance, grids);
    rounds->open();
    Weights w = runRounds(c, *rounds, grids, 2, true);
    for (Table t : tables) {
      if (!t.twice) continue;
      c.upload(bound, std::vector(w.w, w.w + 4)), t.bound = bound;
      bindRows<<<t.crews / CREWS, 96 * CREWS, slabBytes(t.groups), c.stream>>>(t, lambda, grids);
    }

    gridOfEight<true><<<dim3(3 * c.sms, n + 2), 128, 0, c.stream>>>(allPieces, w, c.cards, grids + 1);
    w = runRounds(c, *rounds, grids + 1, 3);

    // Every card has sent messages by now, so its scratch memory is ready.
    bindLanes<<<dim3(8 * c.sms, n + 2), 256, 0, c.stream>>>(allPieces, w, c.id, c.cards);
    c.barrier();
    if (cardBits) gridOfEight<false><<<dim3(3 * c.sms, n + 2), 128, 0, c.stream>>>(allPieces, w, c.cards, grids + 2);
    w = runRounds(c, *rounds, grids + 2, cardBits);

    bindCards<<<dim3(8 * c.sms, n, halves), 256, 0, c.stream>>>(allPieces, w, c.cards / halves, u.pitch);
    u.clearRest(c, out, halves);
    rounds->finish({Fe{1}});
  };
}
