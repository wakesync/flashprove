// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The first rounds of the sum-check on a product of two parts: the passes over their codes.
//
// The entries form rows and columns, and an entry's weight is its row's times its column's. Pass p folds each 4^p
// neighbours into one number. Four such numbers are a *cell*. Its *grid* is the nine products at {first, second, their
// sum}^2, which give two rounds. A thread keeps one cell through a *slice* of the rows, so the columns' weights come
// afterwards. From pass 1 on, the grids' corners follow from the pass before. From pass 2 on, the folds are saved.
// A square's slices lie under one weight each, so its passes weigh nothing.
#pragma once
#include <cuda_pipeline.h>

#include "factors.cuh"

namespace exact {

constexpr int THREADS = 256, ROWS_AT_ONCE = 8;

// Of every "room" items the first "own" are worked. The others are padding, and repeat the last "period" of those.
struct Worked {
  u32 own = 1, room = 1, period = 1;

  Worked in(u32 unit) const { return {own / unit, room / unit, period / unit}; }
  HD u32 among(u32 n) const { return n / room * own; }
  HD u32 operator[](u32 i) const { return i / own * room + i % own; }
  HD u32 sourceOf(u32 item) const { return among(item) + min(item % room, own - period + (item & (period - 1))); }
};

// One product in one pass. A thread reads one run of each row.
struct PassJob {
  AnyCodes codes;
  Worked runs, held;         // those to work, and those that the source has
  u32 count, pitch;          // of these in a row
  u32 width;                 // the threads of a slice. Those past the count repeat others.
  u32 rows, slices, steps;   // The last slice may end with rows that weigh 0.
  u32 rowSize;               // of a row's table
  const Fe *byRow, *tables[2], *aids;
  Fe *grids;                 // by point, slice and cell
  Fe *in[2], *out[2];        // saved folds
};

struct Coins {
  Fe entries[64], last[4];  // eq of up to six first coins, and of the latest two
};

struct Place {
  u32 number, row, run, last, to;

  DEVICE Place(const PassJob &job, u32 block) {
    const u32 thread = block * THREADS + threadIdx.x, column = thread % job.width % job.count, slice = min(thread / job.width, job.slices - 1);
    number = slice * job.count + column, row = slice * job.steps, to = row * job.count + column;
    const u32 source = job.held.sourceOf(job.runs[column]);  // Codes leave room for what they don't hold.
    run = row * job.pitch + (job.in[0] ? source : job.held[source]), last = run + (min(job.steps, job.rows - row) - 1) * job.pitch;
  }
};

// Only A may be boxed, and the aids are B's.
template <class First, class Second> struct Gate {
  using A = First;
  using B = Second;
  static constexpr int READS = A::READS | B::READS, L = A::L;
  static constexpr bool SQUARE = std::is_same_v<A, B>, LONG = READS & WORDS;
  static constexpr bool TWICE = IF_HYBRID(std::is_same_v<B, Root<Part::RATE>> ||) false;  // a square under any weights
};

// A table in shared memory.
template <int N> struct Brought {
  Fe at[N ? N : 1];

  DEVICE void start(const Fe *from, int n = N) {
    UNROLL for (int i = 0; i < N; i += THREADS) {
      if (i + int(threadIdx.x) < n) __pipeline_memcpy_async(at + threadIdx.x + i, from + threadIdx.x + i, sizeof(Fe));
    }
  }
};
DEVICE void awaitTables() { __pipeline_commit(), __pipeline_wait_prior(0), __syncthreads(); }

HD constexpr bool isCorner(int point) { return point % 3 < 2 && point < 6; }

DEVICE void forGrid(const auto (&a)[4], const auto (&b)[4], auto use) {
  UNROLL for (int y = 0; y < 3; y++) {
    const auto a0 = y < 2 ? a[2 * y % 4] : a[0] + a[2], a1 = y < 2 ? a[2 * y % 4 + 1] : a[1] + a[3];
    const auto b0 = y < 2 ? b[2 * y % 4] : b[0] + b[2], b1 = y < 2 ? b[2 * y % 4 + 1] : b[1] + b[3];
    use(3 * y, a0, b0), use(3 * y + 1, a1, b1), use(3 * y + 2, a0 + a1, b0 + b1);
  }
}

// A sum of products of residues, in half the registers of an Acc.
struct TightSum {
  Words<9> sum = wordsOf<9>(0);

  DEVICE void add(const Residue &a, const Residue &b) {
    Words<9> odd = wordsOf<9>(0);
    // A product's two digits name its words of a and b.
    auto chain = [&](u32 *w, u32 &carry, auto... products) {
      const int all[] = {products...};
      UNROLL for (int ij : all) {
        const int i = ij / 10, j = ij % 10;
        if (ij == all[0]) asm volatile("mad.lo.cc.u32 %0, %2, %3, %0; madc.hi.cc.u32 %1, %2, %3, %1;" : "+r"(w[i + j]), "+r"(w[i + j + 1]) : "r"(a.w[i]), "r"(b.w[j]));
        else asm volatile("madc.lo.cc.u32 %0, %2, %3, %0; madc.hi.cc.u32 %1, %2, %3, %1;" : "+r"(w[i + j]), "+r"(w[i + j + 1]) : "r"(a.w[i]), "r"(b.w[j]));
      }
      asm volatile("addc.u32 %0, %0, 0;" : "+r"(carry));
    };
    chain(sum.w, odd.w[6], 11, 22), chain(sum.w, odd.w[6], 20, 31), chain(sum.w, sum.w[8], 0, 2, 13, 33);
    chain(odd.w, odd.w[0], 12), chain(odd.w, odd.w[5], 21), chain(odd.w, odd.w[7], 1, 3, 23), chain(odd.w, odd.w[7], 10, 30, 32);
    asm volatile("add.cc.u32 %0, %0, %1;" : "+r"(sum.w[1]) : "r"(odd.w[1]));
    UNROLL for (int l = 2; l < 9; l++) asm volatile("addc.cc.u32 %0, %0, %1;" : "+r"(sum.w[l]) : "r"(odd.w[l]));
  }
  DEVICE Words<9> whole() const { return sum; }
};

// ---- Pass 0

// Goes through a thread's rows, with SIZE entries of each one's table. A block lies in one slice.
template <class G, int SIZE, int R = (ROWS_AT_ONCE >> G::LONG)> struct Rows {
  static constexpr int BYTES = 4 * G::L * G::LONG + (G::READS & LEVELS) + G::READS / KEYS;  // of an entry
  Brought<G::B::AIDS> aids;
  Brought<R * SIZE> tables[2];
  alignas(16) char rows[2][R][4 * THREADS * BYTES + 32];

  // A row has each array's runs in turn.
  static DEVICE void forArrays(const AnyCodes codes, auto &e, char *row, auto visit) {
    e.forArrays(codes, G::READS, [&]<class T>(T &own, const void *from) { visit(own, (T *)row + threadIdx.x, (const T *)from), row += sizeof(T[THREADS]); });
  }

  DEVICE void visit(const PassJob &job, Place place, const Fe *table, auto use) {
    const AnyCodes codes = job.codes;
    Entries<4, G::L> e{aids.at};
    auto fetch = [&](int turn, u32 pitch, u32 rowSize) {
      forArrays(job.codes, e, rows[turn & 1][0], [&](auto &own, auto *to, auto *from) {
        const u32 first = threadIdx.x % (16 / sizeof own);  // Neighbours fetch 16 bytes for one another.
        UNROLL for (u32 r = 0; r < R; r += 16 / sizeof own)
          __pipeline_memcpy_async((char *)(to - first) + (first + r) * sizeof **rows, from + (min(place.run + (first + r) * pitch, place.last) - first), 16);
      });
      tables[turn & 1].start(table), table += R * rowSize, place.run += R * pitch;
    };
    aids.start(job.aids), fetch(job.steps / R, job.pitch, job.rowSize);
#pragma unroll 1
    for (int turn = job.steps / R; turn; turn--) {
      auto read = [&](int r) { forArrays(codes, e, rows[turn & 1][r], [](auto &own, auto *at, auto *) { own = *at; }); };
      if (awaitTables(), read(0); turn > 1) fetch(turn - 1, job.pitch, job.rowSize);
#pragma unroll 1
      for (int r = 0; r < R; r++) {
        const auto now = e;
        read((r + 1) % R), use(now, tables[turn & 1].at + r * SIZE);
      }
    }
  }
};

DEVICE void putGrid(const PassJob &job, const Place &place, int point, Fe x) { global(job.grids)[point * job.slices * job.count + place.number] = x; }

template <class F> F::AsWord asWord(int);
template <class F> F asWord(...);

// The row's table makes A a weighed residue, which meets B's mantissa.
template <class G> struct FirstPass {
  using A = G::A;
  using B = decltype(asWord<typename G::B>(0));
  static constexpr int BLOCKS = 3 - B::M;
  Rows<G, A::SCALES + A::RAISED> rows;

  DEVICE void run(const PassJob &job, const Place &place, const Coins &) {
    Products<B::M, B::BITS < 20> sum[9];
    Words<5> plain[4] = {};  // the sums of A alone, which take B's raise off
    Residue a[4];
    Words<B::M> b[4];
    auto addGrid = [&] { forGrid(a, b, [&](int point, const auto &x, const auto &y) { sum[point].add(x, y); }); };
    rows.visit(job, place, job.byRow + place.row * job.rowSize, [&](const auto &e, const Fe *table) {
      UNROLL for (int i = 0; i < 4; i++) {
        a[i] = fold<A, 1>(e, i, table), b[i] = B::mantissa(e, i);
        if (B::RAISED) plain[i] = plain[i] + Words<5>{{a[i].w[0], a[i].w[1], a[i].w[2], a[i].w[3], 0}};
      }
      addGrid();
    });
    UNROLL for (int i = 0; i < 4; i++) a[i] = residue(-reduced(plain[i])), b[i] = wordsOf<B::M>(1ll << (B::BITS - 1));
    if (B::RAISED) addGrid();
    UNROLL for (int point = 0; point < 9; point++) putGrid(job, place, point, reduced(sum[point].whole()));
  }
};

template <class G>
  requires(G::TWICE)
struct FirstPass<G> {
  static constexpr int BLOCKS = 2;
  Rows<G, 1> rows;

  DEVICE void run(const PassJob &job, const Place &place, const Coins &) {
    Products<1> sum[9];
    rows.visit(job, place, job.byRow + place.row * job.rowSize, [&](const auto &e, const Fe *table) {
      u32 a[4];
      UNROLL for (int i = 0; i < 4; i++) a[i] = G::A::mantissa(e, i).w[0];
      forGrid(a, a, [&](int point, u32 x, u32) { sum[point].add(residueAt(table), Words<1>{{x * x}}); });
    });
    UNROLL for (int point = 0; point < 9; point++) putGrid(job, place, point, reduced(sum[point].whole()) * twoTo(-32));
  }
};

// A grid by its cross terms. Entry i of A times entry j of B belongs to this one.
HD constexpr int pointOf(int i, int j) { return ((i ^ j) & 1 ? 2 : i & 1) + 3 * ((i ^ j) & 2 ? 2 : i / 2); }

DEVICE void putCrossTerms(const PassJob &job, const Place &place, auto term) {
  Fe x[9];
  UNROLL for (int i = 0; i < 9; i++) x[i] = i % 3 < 2 ? term(i) : term(i) + x[i / 3 * 3] + x[i / 3 * 3 + 1];
  UNROLL for (int i = 0; i < 9; i++) putGrid(job, place, i, i < 6 ? x[i] : x[i] + x[i % 3] + x[i % 3 + 3]);
}

// The table has a scale for each sign and sum of two exponents.
template <> struct FirstPass<Gate<Stored, Stored>> {
  static constexpr int BLOCKS = 2;
  Rows<Gate<Stored, Stored>, 0> rows;
  Brought<1024> table;

  DEVICE void run(const PassJob &job, const Place &place, const Coins &) {
    table.start(job.tables[0]), awaitTables();
    Products<1, true> sum[9];
    rows.visit(job, place, nullptr, [&](const auto &e, const Fe *) {
      auto offset = [&](int i) { return Stored::offset(e, i) + (Stored::offset(e, i) & 4096); };
      UNROLL for (int i = 0; i < 4; i++) {
        UNROLL for (int j = 0; j <= i; j++)
          sum[pointOf(i, j)].add(residueAt(table.at, (offset(i) + offset(j)) % sizeof table), Words<1>{{(Stored::mantissa(e, i).w[0] << (i != j)) * Stored::mantissa(e, j).w[0]}});
      }
    });
    putCrossTerms(job, place, [&](int point) { return reduced(sum[point].whole()); });
  }
};

static __device__ __noinline__ Residue withBoxes(Residue sum, const PassJob &job, i64 first, u32 boxed, int unit) {
  Fe more(0);
  for (; boxed; boxed &= boxed - 1) {
    const int i = __ffs(boxed) - 1;
    more = mulAdd(missing(job.codes, first + i, false), job.tables[0][2 * (i * MOST_LEVELS + job.codes.level(first + i)) + 1], more);
  }
  return residue(mulAdd(more, twoTo(-unit), element(sum)));
}

// Puts the folds of a run right, if it has boxed entries.
template <class A, int N, int COUNT> DEVICE void mend(Residue (&a)[COUNT], const auto &e, const PassJob &job, u32 run, int unit = 32 * A::steps(N)) {
  if (const u32 boxed = boxedAmong<A, N * COUNT>(e, 0)) {
    UNROLL for (int i = 0; i < COUNT; i++) {
      if (const u32 own = boxed >> N * i & ((1 << N) - 1)) a[i] = withBoxes(a[i], job, N * ((i64)COUNT * run + i), own, unit);
    }
  }
}

// Both become residues. The row's table is B's. A counts the unit of one level, so the seven below need only a shift.
template <int L, class Value>
  requires(Value::BITS > 0)
struct FirstPass<Gate<Distance<L>, Value>> {
  using A = Distance<L>;
  static constexpr int BLOCKS = 1;
  Rows<Gate<A, Value>, Value::SCALES> rows;

  DEVICE void run(const PassJob &job, Place place, const Coins &) {
    const int level = __reduce_min_sync(~0u, job.codes.level(4ll * min(place.run + threadIdx.x % 32 * job.pitch, place.last))) + 6;
    const int unit = 10 - 32 * L - job.codes.site.first - 4 * level;
    Products<4> sum[9];
    rows.visit(job, place, job.byRow + place.row * job.rowSize, [&](const auto &e, const Fe *table) {
      Residue a[4], b[4];
      u32 shifts = 0;
      auto shift = [&](int i) { return 4 * (level - (int)e.level(i)); };
      UNROLL for (int i = 0; i < 4; i++) {
        Residue x = e.x(i).template resized<4>(), q = residue(prime().q);
        UNROLL for (int l = 0; l < 4; l++) a[i].w[l] = __funnelshift_l(l ? x.w[l - 1] : 0, x.w[l], shift(i)), q.w[l] &= x.w[3];
        a[i] = a[i] + q, shifts |= x.w[0] | x.w[1] | x.w[2] ? shift(i) : 0;  // A zero counts as an ordinary value.
      }
      if (__builtin_expect(shifts > 31, 0)) {
        UNROLL for (int i = 0; i < 4; i++) {
          const Fe scale = twoTo(shift(i) + 32 * L);
          const Residue own = residue(e.x(i).fill() ? -scale : scale);
          a[i] = trimmed<1>(loweredDot<L, 1>([&](int) { return own; }, [&](int) { return A::mantissa(e, i); }));
        }
      }
      mend<A, 1>(a, e, job, min(place.run, place.last), unit), place.run += job.pitch;
      UNROLL for (int i = 0; i < 4; i++) b[i] = fold<Value, 1>(e, i, table);
      forGrid(a, b, [&](int point, const auto &x, const auto &y) { sum[point].add(x, y); });
    });
    UNROLL for (int point = 0; point < 9; point++) putGrid(job, place, point, reduced(sum[point].whole()) * twoTo(unit - 32 * A::steps(1)));
  }
};

// ---- Pass 1

// x times a row's weight, over 2^64. The row's table has the weight for each of x's words.
DEVICE Residue weighed(const Residue &x, const Fe *row) {
  return loweredDot<2, 4>([&](int l) { return residueAt(row + l); }, [&](int l) { return Words<1>{{x.w[l]}}; });
}

// Calls take(entries, run) and then use() for each row. The next row is read between the two.
template <class G, int N = 16> DEVICE void forRuns(const PassJob &job, Place place, const Fe *aids, auto take, auto use) {
  const u32 pitch = job.pitch;
  Entries<N, G::L> e{aids};
  e.read(job.codes, G::READS, place.run), awaitTables();
#pragma unroll 1
  for (int left = job.steps; left--;) {
    e.prefetch(job.codes, G::READS, min(place.run + (G::LONG || N > 16 ? 1 : 2) * pitch, place.last));
    take(e, place.run);
    e.read(job.codes, G::READS, place.run = min(place.run + pitch, place.last));
    use();
  }
}

HD constexpr int mostSteps(int scales = 1) { return scales > 8 ? 64 : 128; }  // of pass 1, by the scales in a row's table

// In a short product the row's table is B's, weighed. A block lies in one slice.
template <class G, class A = G::A, class B = G::B> struct SecondPass {
  static constexpr int BLOCKS = 2 - G::LONG, WEIGHS = G::LONG, ROW = G::SQUARE ? 0 : WEIGHS ? 4 : 4 * B::SCALES + B::RAISED;
  Brought<4 * A::SCALES + A::RAISED> ofA;
  Brought<4 * B::SCALES * WEIGHS> ofB;
  Brought<B::AIDS> aids;
  Brought<ROW * mostSteps(ROW / 4)> rows;

  DEVICE void run(const PassJob &job, const Place &place, const Coins &) {
    ofA.start(job.tables[0]), ofB.start(job.tables[1]), aids.start(job.aids), rows.start(job.byRow + ROW * place.row, ROW * job.steps);
    const Fe *row = rows.at;
    std::conditional_t<BLOCKS == 1, Products<4>, TightSum> sum[9];
    Residue a[4], b[4];
    auto take = [&](const auto &e, u32 run) {
      UNROLL for (int i = 0; i < 4 * !G::SQUARE; i++) b[i] = WEIGHS ? weighed(fold<B, 4, true>(e, 4 * i, ofB.at), row) : fold<B, 4>(e, 4 * i, row);
      UNROLL for (int i = 0; i < 4; i++) a[i] = fold<A, 4>(e, 4 * i, ofA.at);
      mend<A, 4>(a, e, job, run), row += ROW;
    };
    forRuns<G>(job, place, aids.at, take, [&] {
      forGrid(a, G::SQUARE ? a : b, [&](int point, const auto &x, const auto &y) {
        if (!isCorner(point)) sum[point].add(x, y);
      });
    });
    UNROLL for (int point = 0; point < 9; point++) {
      if (!isCorner(point)) putGrid(job, place, point, reduced(sum[point].whole()));
    }
  }
};

// ---- Later passes. All their slices are whole.

// Four threads have a cell. Each takes the side of the grid that leads to the next corner, and a part of the middle.
struct Corner {
  const int corner = threadIdx.x % 4;
  Acc side, middle;

  static DEVICE Residue plusLane(const Residue &x, int lane) {
    Residue y;
    UNROLL for (int l = 0; l < 4; l++) y.w[l] = __shfl_sync(~0u, x.w[l], lane, 4);
    return x + y;
  }
  DEVICE void add(const Residue &a, const Residue &b) {
    const Residue pair = plusLane(a, 0x2031 >> 4 * corner & 3);
    side.add(joined(pair.w), joined(plusLane(b, 0x2031 >> 4 * corner & 3).w)), middle.add(joined(plusLane(pair, 3 - corner).w), joined(b.w));
  }
  DEVICE void put(const PassJob &job, const Place &place) const {
    const u32 cells = job.slices * job.count / 4;
    Fe all = middle.value(), *grid = global(job.grids) + place.number / 4;
    all += shuffleXor(all, 1), all += shuffleXor(all, 2);
    grid[(0x5672 >> 4 * corner & 7) * cells] = side.value(), grid[8 * cells] = all;
  }
};

using Four = Run<Fe, 4>;

// Two neighbours share a look-up if they have only eight scales. The stride keeps near scales in different banks.
template <class F> struct Pairs : Factor<F::READS, 0, 8 * 11> {
  static DEVICE u32 offset(const auto &e, int i) { return __dp4a(F::indices(e, i / 2), (16u + 16 * 11 * 256) << i % 2 * 16, 0u); }
};

template <class F, int N, int PAIRED = F::SCALES == 8> DEVICE Residue foldMany(const auto &e, int first, const Fe *table) {
  return fold<std::conditional_t<PAIRED, Pairs<F>, F>, (N >> PAIRED)>(e, first >> PAIRED, table);
}

// A factor's table for N entries.
template <class F, int N> struct ForMany : Brought<F::SCALES == 8 ? N / 2 * Pairs<F>::SCALES : N * F::SCALES> {
  DEVICE void start(const Fe *from) {
    if (F::SCALES != 8) ForMany::Brought::start(from);
    else for (int i = threadIdx.x; i < N / 2 * 64; i += THREADS) this->at[i / 8 * 11 + i % 8] = from[i / 64 * 16 + i % 8] + from[i / 64 * 16 + 8 + i / 8 % 8];
  }
};

template <class G, class A = G::A, class B = G::B> struct ThirdPass {
  static constexpr int BLOCKS = 2 - std::is_same_v<B, GateValue>, BRINGS_B = BLOCKS == 1 || !(A::M + B::M);  // Neighbours seldom share a value's scale.
  ForMany<A, 16 * !A::M> ofA;
  ForMany<B, 16 * BRINGS_B> ofB;
  Brought<B::AIDS> aids;

  template <class F> static DEVICE Residue folded(const auto &e, const Coins &coins, const Fe *table) {
    Fe own[17];
    UNROLL for (int i = 0; i < 16; i++) own[i] = coins.entries[i];
    own[16] = narrow(fieldSize() - (u128(1) << F::BITS >> 1));
    return foldMany<F, 16>(e, 0, F::SCALES > 1 ? table : own);
  }

  DEVICE void run(const PassJob &job, Place place, const Coins &coins) {
    ofA.start(job.tables[0]), ofB.start(job.tables[1]), aids.start(job.aids);
    Corner corner;
    Residue a[1], b;
    Four row;
    auto readRow = [&] { row = ((const Four *)global(job.byRow))[min(place.row++, job.rows - 1)]; };
    if (!G::SQUARE && !G::LONG) readRow();
    auto take = [&](const auto &e, u32 run) {
      a[0] = folded<A>(e, coins, A::M ? global(job.tables[0]) : ofA.at), mend<A, 16>(a, e, job, run);
      if (G::LONG) readRow();
      b = G::SQUARE || G::TWICE ? a[0] : folded<B>(e, coins, BRINGS_B ? ofB.at : global(job.tables[1]));
      if (job.out[0]) global(job.out[0])[place.to] = joined(a[0].w);
      if (G::TWICE) b = weighed(b, row.at);
      else if (!G::SQUARE) global(job.out[1])[place.to] = joined(b.w), b = weighed(b, row.at);
      if (!G::SQUARE && !G::LONG) readRow();
    };
    forRuns<G>(job, place, aids.at, take, [&] { corner.add(a[0], b), place.to += job.count; });
    corner.put(job, place);
  }
};

// Where one byte gives both factors, it is read again and not saved. These stand for passes 2 and 3, and fold N entries.
template <class G, int N, class A = G::A, class B = G::B> struct BytePass {
  static constexpr int BLOCKS = 2;
  ForMany<A, N> ofA;
  ForMany<B, N> ofB;

  DEVICE void run(const PassJob &job, Place place, const Coins &) {
    ofA.start(job.tables[0]), ofB.start(job.tables[1]);
    TightSum sum[9];
    Corner corner;
    forRuns<G, 64>(job, place, nullptr, [&](const auto &e, u32) {
      Residue a[4], b[4];
      UNROLL for (int i = 0; i < 64 / N; i++) a[i] = foldMany<A, N>(e, N * i, ofA.at), b[i] = foldMany<B, N>(e, N * i, ofB.at);
      if (N == 64) global(job.out[0])[place.to] = joined(a->w), global(job.out[1])[place.to] = joined(b->w);
      UNROLL for (int i = 0; i < 64 / N; i++) b[i] = weighed(b[i], global(job.byRow) + 4 * place.row);
      N == 64 ? corner.add(*a, *b) : forGrid(a, b, [&](int point, const auto &x, const auto &y) {
        if (!isCorner(point)) sum[point].add(x, y);
      });
    }, [&] { place.row++, place.to += job.count; });
    if (N == 64) corner.put(job, place);
    UNROLL for (int point = 0; point < 9; point++) {
      if (N < 64 && !isCorner(point)) putGrid(job, place, point, reduced(sum[point].whole()));
    }
  }
};

// Folds the saved folds again. A product's last pass makes no grids, and writes its padding too.
struct SavedPass {
  static constexpr int BLOCKS = 2;
  Brought<4> coins[2];

  DEVICE void run(const PassJob &job, Place place, const Coins &) {
    const int factors = job.in[1] ? 2 : 1;
    Corner corner;
    Four in[2], row;
    auto read = [&] {
      UNROLL for (int u = 0; u < 2 && u < factors; u++) in[u] = ((const Four *)global(job.in[u]))[place.run];
    };
    coins[0].start(job.tables[0]), coins[1].start(job.tables[factors - 1]), read(), awaitTables();
#pragma unroll 1
    for (int left = job.steps; left--; place.to += job.count) {
      Residue x[2];
      if (job.byRow) row = ((const Four *)global(job.byRow))[place.row++];
      UNROLL for (int u = 0; u < 2 && u < factors; u++) {
        Acc sum;
        UNROLL for (int i = 0; i < 4; i++) sum.add(in[u].at[i], coins[u].at[i]);
        if (x[u] = residue(sum.value()); job.out[u]) global(job.out[u])[place.to] = joined(x[u].w);
      }
      place.run = min(place.run + job.pitch, place.last), read();
      if (job.grids) corner.add(x[0], job.byRow ? weighed(!MORE || factors > 1 ? x[1] : x[0], row.at) : x[0]);
    }
    if (job.grids) corner.put(job, place);
  }
};

}  // namespace exact
