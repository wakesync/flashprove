// SPDX-License-Identifier: Apache-2.0
// Research-only (issue #237). Not a serving protocol.
//
// The WF range proof (blocks/iop/wf.h) on the weight table of one Gated DeltaNet head, laid out in
// the units of blocks/frame/wf_units.h. The table of research/operators/qwen_m3a1 (matrix M,
// 595 x 8,192, one integer per cell) is stored digit by digit as signed bytes in a matrix N of
// 1,192 x 8,192 cells:
//   unit 0, four digits, rows 0..3     M[0][c] = N[0][c] + 256 N[1][c] + 65,536 N[2][c] + 2^24 N[3][c]
//   unit 1, two digits, rows 4..1,191  M[r][c] = N[3 + r][c] + 256 N[597 + r][c], 1 <= r <= 594
// What WF looks up comes from wf_shape_of_units() and wf_lines() (blocks/frame/wf_units.h,
// blocks/frame/wf_frame.h), unchanged. The session is the committer's one-time session of
// blocks/iop/tests/wf_world.h, unchanged: index-mask message, WF, BATT, LIN under
// TableTest::ONE_TIME (wf_session(), wf_verify_view()). Plans are hand-made and unpriced: no
// soundness level. No existing file is changed.
//
// Usage: qm3a1w.bin <M.i32> shape              sizes and faults only, no proof
//        qm3a1w.bin <M.i32> honest <seed>
//        qm3a1w.bin <M.i32> hostile <H1..H5> <a|b|c>
//        qm3a1w.bin <M.i32> complete <C1..C4>
// Prints one JSON line.
#define BLK_PLANS_BY_HAND_FOR_A_TEST
#define BLK_TESTED_TABLE_FOR_A_TEST
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <memory>
#include <string>
#include <sys/resource.h>
#include <vector>

#include "iop/tests/wf_world.h"
#include "frame/wf_units.h"

using namespace blk;

// The bounds this program states rest on these three constants of blocks/frame/wf_units.h.
static_assert(WF_BYTE_BITS == 8 && WF_WEIGHT_BITS == 13 && WF_SECOND_DIGIT == 256, "the layout assumes bytes, 13-bit weights and the radix 256");

static void need(bool ok, const char *s) { if (!ok) { std::fprintf(stderr, "FAIL: %s\n", s); std::exit(1); } }
static double secs(std::chrono::steady_clock::time_point a) { return std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count(); }
static long rss_kb() { rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_maxrss; }

// ---- public layout ----
constexpr u64 M_ROWS = 595, COLS = 8192, W_ROWS = 594, N_ROWS = 4 + 2 * W_ROWS;  // 1,192
constexpr unsigned KCOL = 13;
constexpr u64 DT_AT = 1665;        // dt_bias: row 0 of M, this column
constexpr unsigned PART_LOG = 8;   // a part reads up to 2^8 rows of N (the role of the line `ranges-part`)
constexpr size_t MULT_ELL = size_t(1) << 17, MULT_MASK_ELL = 1024;  // message lengths of the multiplicities' codes
static u64 low_row(u64 r) { return 3 + r; }     // of M's row r, 1 <= r <= 594
static u64 high_row(u64 r) { return 597 + r; }
static std::vector<WfUnit> units() { return {WfUnit{0, 4, 4}, WfUnit{4, 2 * W_ROWS, 2}}; }

// Balanced digits: each in -128 .. 127, low first.
static long long balanced(long long w) { return ((w + 128) % 256 + 256) % 256 - 128; }
static void digits_of(long long w, unsigned n, long long *d) {
  for (unsigned q = 0; q < n; q++) d[q] = balanced(w), w = (w - d[q]) / 256;
  need(w == 0, "a number does not fit its digits");
}
static void put(std::vector<int32_t> &N, u64 row, u64 column, long long v) { N[row * COLS + column] = (int32_t)v; }
static void put_weight(std::vector<int32_t> &N, u64 r, u64 column, long long w) {  // a number of unit 1
  long long d[2]; digits_of(w, 2, d);
  put(N, low_row(r), column, d[0]), put(N, high_row(r), column, d[1]);
}
static void put_row0(std::vector<int32_t> &N, u64 column, long long w) {  // a number of unit 0
  long long d[4]; digits_of(w, 4, d);
  for (unsigned q = 0; q < 4; q++) put(N, q, column, d[q]);
}
static std::vector<int32_t> relay(const std::vector<int32_t> &M) {
  std::vector<int32_t> N(N_ROWS * COLS, 0);
  for (u64 c = 0; c < COLS; c++) put_row0(N, c, M[c]);
  for (u64 r = 1; r < M_ROWS; r++)
    for (u64 c = 0; c < COLS; c++) put_weight(N, r, c, M[r * COLS + c]);
  // the restatement rule, checked cell by cell: M is that integer combination of N
  for (u64 c = 0; c < COLS; c++) need((long long)M[c] == N[c] + 256LL * N[COLS + c] + 65536LL * N[2 * COLS + c] + 16777216LL * N[3 * COLS + c], "row 0 does not recompose");
  for (u64 r = 1; r < M_ROWS; r++)
    for (u64 c = 0; c < COLS; c++) need((long long)M[r * COLS + c] == N[low_row(r) * COLS + c] + 256LL * N[high_row(r) * COLS + c], "a weight does not recompose");
  return N;
}
static LinMatrix matrix_of(const std::vector<int32_t> &N) {
  LinMatrix m{N_ROWS, COLS, {}};
  m.a.resize(N.size());
  for (size_t i = 0; i < N.size(); i++) m.a[i] = wf_signed(N[i]);
  return m;
}

// ---- the world: lin_world() for N, WF's parameters from the units, the first chain as wf_world() plans it ----
struct World {
  WfWorld w;
  WfCase t;
  const char *units_fault = nullptr, *lines_fault = nullptr, *wf_fault_ = nullptr, *lin_fault_ = nullptr;
  bool plan_refused = false, covers = false;
  size_t index_mask_entries = 0, own_masks = 0;
};
static World world() {
  World W;
  W.units_fault = wf_units_fault(N_ROWS, N_ROWS, units());
  need(!W.units_fault, "the units are refused");
  const WfShape shape = wf_shape_of_units(KCOL, N_ROWS, N_ROWS, units());
  const WfLines lines = wf_lines(shape, GroupLine(), PART_LOG);
  W.lines_fault = lines.fault;
  need(!lines.fault, "the lookups cannot be cut into parts");
  WfPublic x;
  x.lookups = lines.lookups, x.message_id = 1;  // after the index-mask message
  const WfMatrix m{KCOL, N_ROWS};
  W.index_mask_entries = wf_index_mask_entries(x, m);
  //            name                    v k_lo rows   spare ans col bat rate u     om    w     high  req leaves draws ahead tight index_mask_rows
  LinCase lc = {"qwen m3a1w head table", 7, 6, N_ROWS, 0,    1,  24, 1,  2,   4096, 4096, 4096, true, 1,  0,     12,   true, false, 1};
  lc.index_mask_rows = (unsigned)Send::mask_rows_for(W.index_mask_entries, 32, 1);  // 32: lin_world()'s second mask code, used when `ahead`
  need(lc.index_mask_rows > 0, "no number of index-mask rows has room");
  W.t = WfCase{lc, true};
  W.w.lin = lin_world(lc, TableTest::ONE_TIME);
  LinWorld &lw = W.w.lin;
  need(lw.codes.mask[lw.S.own_mask_code].ell == 32, "the index-mask message's code has another length than assumed");
  need(lw.S.k_col() == KCOL && lw.S.matrix_rows == N_ROWS, "LIN's shape is not the matrix's");

  const unsigned draws = lc.draws;
  lw.codes.mask.push_back(toy_code(MULT_MASK_ELL, tail_for_positions(draws), 0));
  lw.codes.base.push_back(toy_code(MULT_ELL, tail_for_positions(draws), lw.codes.mask.back().log_n));
  OracleShape s;
  s.name = "multiplicities", s.code = (CodeId)(lw.codes.base.size() - 1), s.mask_code = (CodeId)(lw.codes.mask.size() - 1);
  s.main_deg = 1, s.answers = 1;
  s.main_rows = (size_t)wf_layout(x, MULT_ELL).back().row + 1;
  W.own_masks = wf_own_masks(x, m);
  s.mask_rows = Send::mask_rows_for(W.own_masks, MULT_MASK_ELL, s.answers);
  need(s.mask_rows > 0, "no number of mask rows has room for the lookups' masks");
  x.message = OracleNotice{s, 0};
  x.stages = lin_stages(lw.codes, s.code, s.mask_code, {s}, draws);
  x.choice.masks_ride = W.t.masks_ride;
  W.w.wf = x;
  for (const WfLookup &l : W.w.wf.lookups) W.w.pending += l.parts.size();

  Plan first = toy_empty_plan();
  lin_plan_send(first, lw.codes, {lw.input});
  wf_toy_plan(first, lw.codes, W.w.wf, wf_matrix_of(lw.S), draws);
  plan_member_rows(first, "rows on the table", W.w.pending, lw.S.k_col());
  lin_plan_send(first, lw.codes, lin_message_w(lw.S));
  lin_plan_seal(first);
  lw.first = first;

  W.wf_fault_ = wf_fault(lw.codes, W.w.wf, wf_matrix_of(lw.S));
  W.lin_fault_ = lin_fault(lw.codes, lw.S);
  W.plan_refused = lw.first->refused();
  W.covers = wf_covers_all_rows(W.w.wf, 0, wf_matrix_of(lw.S));
  return W;
}
static std::string str_or_null(const char *s) { return s ? std::string("\"") + s + "\"" : std::string("null"); }
static std::string sizes_json(const World &W) {
  const LinShape &S = W.w.lin.S;
  const OracleShape &o = W.w.wf.message.shape;
  std::string j = "\"matrix\":[" + std::to_string(N_ROWS) + "," + std::to_string(COLS) + "],\"k_col\":" + std::to_string(KCOL);
  j += ",\"units\":[[0,4,4],[4," + std::to_string(2 * W_ROWS) + ",2]],\"part_log\":" + std::to_string(PART_LOG);
  j += ",\"units_fault\":" + str_or_null(W.units_fault) + ",\"lines_fault\":" + str_or_null(W.lines_fault) + ",\"wf_fault\":" + str_or_null(W.wf_fault_) + ",\"lin_fault\":" + str_or_null(W.lin_fault_);
  j += std::string(",\"first_plan_refused\":") + (W.plan_refused ? "true" : "false") + ",\"bytes_lookup_covers_all_rows\":" + (W.covers ? "true" : "false");
  j += ",\"table_rows\":" + std::to_string(S.fold.index.rows()) + ",\"table_ell\":" + std::to_string(S.fold.index.code.ell) + ",\"table_log_n\":" + std::to_string(S.fold.index.code.log_n);
  j += ",\"lookups\":[";
  for (size_t i = 0; i < W.w.wf.lookups.size(); i++) {
    const WfLookup &l = W.w.wf.lookups[i];
    u64 covered = 0, all = 0;
    for (const WfPart &p : l.parts) covered += p.places() << KCOL, all += u64(1) << (p.log_places + KCOL);
    j += std::string(i ? "," : "") + "{\"name\":\"" + l.name + "\",\"d\":" + std::to_string(l.d) + ",\"digits\":" + std::to_string(l.digit_weight.size()) + ",\"offset\":" + std::to_string(l.offset.v) +
         ",\"mu\":" + std::to_string(l.mu) + ",\"live\":" + std::to_string(l.live) + ",\"parts\":" + std::to_string(l.parts.size()) + ",\"log_places\":" + std::to_string(l.parts[0].log_places) +
         ",\"keys_covered\":" + std::to_string(covered) + ",\"keys_with_padding\":" + std::to_string(all) + "}";
  }
  j += "],\"pending_claims\":" + std::to_string(W.w.pending);
  j += ",\"multiplicities\":{\"main_rows\":" + std::to_string(o.main_rows) + ",\"mask_rows\":" + std::to_string(o.mask_rows) + ",\"ell\":" + std::to_string(MULT_ELL) + ",\"log_n\":" +
       std::to_string(W.w.lin.codes.base[o.code].log_n) + ",\"mask_ell\":" + std::to_string(MULT_MASK_ELL) + ",\"own_masks\":" + std::to_string(W.own_masks) + "}";
  j += ",\"index_mask\":{\"rows\":" + std::to_string(W.t.lin.index_mask_rows) + ",\"entries_taken_on_the_chain\":" + std::to_string(W.index_mask_entries) + "}";
  return j;
}

// Hostile form (c) only. A prover whose lookup keys are read from one matrix (`keys_of`, the
// committed, out-of-range one) and whose multiplicities are those of another (`counts_of`, the
// honest one). WfCpu (blocks/iop/wf.h) cannot be asked for this: it refuses a key outside its
// table. Everything else is WfCpu's and LkpCpu's own code.
class MixedHeavy : public WfHeavy {
 public:
  MixedHeavy(const WfPublic &x, const WfMatrix &m, const LinMatrix *keys_of, const LinMatrix *counts_of)
      : fixed_(wf_lookups(x, m)), keys_(x, m, [keys_of](u64 row, u64 column) { return keys_of->at(row, column); }),
        counts_(x, m, [counts_of](u64 row, u64 column) { return counts_of->at(row, column); }) {}
  bool multiplicities(size_t lookup, std::vector<u64> &count) override { return counts_.multiplicities(lookup, count); }
  LkpProver &prover(size_t lookup) override {
    std::vector<u64> count;
    need(counts_.multiplicities(lookup, count), "form c: the matrix that gives the multiplicities is itself out of range");
    const LkpPublic &p = fixed_[lookup];
    std::vector<E> bits(size_t(1) << (p.mu + p.d), E::zero());
    for (size_t t = 0; t < count.size(); t++)
      for (size_t j = 0; j < p.planes(); j++)
        if ((count[t] >> j) & 1) bits[j + (t << p.mu)] = E::one();
    now_.reset(new LkpCpu(p, keys_.keys(lookup), std::move(bits)));
    return *now_;
  }

 private:
  const std::vector<LkpPublic> fixed_;
  WfCpu keys_, counts_;
  std::unique_ptr<LkpCpu> now_;
};

struct Committed { std::unique_ptr<IndexCpu> index; IndexKey key; };
static Committed commit(const World &W, const LinMatrix &M, u64 coin) {
  Committed c; TestCoins coins(coin);
  c.index.reset(new IndexCpu(W.w.lin.S.fold.index, lin_table_rows(W.w.lin.S, M), coins));
  c.key = c.index->key();
  need(!index_key_fault(c.key), "an honest key is refused");
  return c;
}
// Commits `committed`; the prover computes WF, BATT and LIN's W from `spoken` (honest: the same
// matrix); the verifier holds the committed table's key. counts_of (form c): the multiplicities
// come from this matrix instead of `spoken`.
static void run(const World &W, const char *mode, const std::string &name, const char *form, const LinMatrix &committed, const LinMatrix &spoken, u64 seed,
                const LinMatrix *counts_of = nullptr) {
  EngineCpu engine;
  auto t0 = std::chrono::steady_clock::now();
  Committed c = commit(W, committed, 77 + seed);
  const double commit_s = secs(t0);
  WfSeen p, v;
  auto tp = std::chrono::steady_clock::now();
  const WfHeavyMaker mixed = [counts_of](const WfPublic &x, const WfMatrix &size, const LinMatrix &M) { return std::unique_ptr<WfHeavy>(new MixedHeavy(x, size, &M, counts_of)); };
  const LinView view = counts_of ? wf_session(W.w, *c.index, c.key.rec, spoken, 40 + seed, engine, p, mixed) : wf_session(W.w, *c.index, c.key.rec, spoken, 40 + seed, engine, p);
  const double prove_s = secs(tp);
  bool accepted = false, pending_agree = false;
  const char *why = "not served: wf_prove() returned false, a key of the prover's matrix is in no row of its range table; no proof exists";
  double verify_s = 0;
  if (p.served) {
    auto tv = std::chrono::steady_clock::now();
    accepted = wf_verify_view(W.w, c.key, view, v, &why);
    verify_s = secs(tv);
    if (accepted) why = "accepted";
    pending_agree = p.targets == v.targets && p.psi == v.psi && p.targets.size() == W.w.pending;
  }
  std::printf("{\"mode\":\"%s\",\"case\":\"%s\",\"form\":\"%s\",\"seed\":%llu,\"served\":%s,\"accepted\":%s,\"why\":\"%s\",\"pending_claims_agree\":%s,%s,"
              "\"proof_bytes\":{\"first\":%zu,\"path\":%zu,\"shared\":%zu,\"second\":%zu},\"commit_s\":%.3f,\"prove_s\":%.3f,\"verify_s\":%.3f,\"peak_rss_kb\":%ld}\n",
              mode, name.c_str(), form, (unsigned long long)seed, p.served ? "true" : "false", accepted ? "true" : "false", why, pending_agree ? "true" : "false", sizes_json(W).c_str(),
              view.first.size(), view.path.size(), view.shared.size(), view.second.size(), commit_s, prove_s, verify_s, rss_kb());
  std::fflush(stdout);
}

int main(int argc, char **argv) {
  need(argc >= 3, "usage: qm3a1w.bin <M.i32> shape | honest <seed> | hostile <H1..H5> <a|b|c> | complete <C1..C4>");
  std::ifstream f(argv[1], std::ios::binary); need(bool(f), "open M.i32");
  std::vector<int32_t> M(M_ROWS * COLS); f.read((char *)M.data(), M.size() * 4); need(f.gcount() == (std::streamsize)(M.size() * 4), "M.i32 size");
  const std::vector<int32_t> N = relay(M);
  const World W = world();
  need(!W.wf_fault_ && !W.lin_fault_ && !W.plan_refused && W.covers, W.wf_fault_ ? W.wf_fault_ : W.lin_fault_ ? W.lin_fault_ : "the first chain's plan is refused, or the bytes do not cover every row");
  const std::string mode = argv[2];
  if (mode == "shape") {
    long long wmin = 0, wmax = 0, bmin = 0, bmax = 0, r0min = 0, r0max = 0;
    for (u64 r = 1; r < M_ROWS; r++)
      for (u64 c = 0; c < COLS; c++) wmin = std::min<long long>(wmin, M[r * COLS + c]), wmax = std::max<long long>(wmax, M[r * COLS + c]);
    for (u64 c = 0; c < COLS; c++) r0min = std::min<long long>(r0min, M[c]), r0max = std::max<long long>(r0max, M[c]);
    for (int32_t b : N) bmin = std::min<long long>(bmin, b), bmax = std::max<long long>(bmax, b);
    std::printf("{\"mode\":\"shape\",%s,\"matrix_weight_min\":%lld,\"matrix_weight_max\":%lld,\"row0_min\":%lld,\"row0_max\":%lld,\"byte_min\":%lld,\"byte_max\":%lld,\"peak_rss_kb\":%ld}\n",
                sizes_json(W).c_str(), wmin, wmax, r0min, r0max, bmin, bmax, rss_kb());
    return 0;
  }
  need(argc >= 4, "a seed or a case");
  const std::string arg = argv[3];
  const LinMatrix honest = matrix_of(N);
  if (mode == "honest") {
    const u64 seed = std::strtoull(arg.c_str(), nullptr, 10);
    need(seed >= 1, "seed >= 1");
    run(W, "honest", "honest", "-", honest, honest, seed);
    return 0;
  }
  std::vector<int32_t> X = N;
  if (mode == "hostile") {
    need(argc == 5, "hostile <H1..H5> <a|b|c>");
    const std::string form = argv[4];
    need(form == "a" || form == "b" || form == "c", "form a, b or c");
    std::string name;
    if (arg == "H1") name = "H1-in_proj-weight-4096-in-its-low-cell", put(X, low_row(1), 0, 4096), put(X, high_row(1), 0, 0);
    else if (arg == "H2") name = "H2-out_proj-weight-minus-4097-bytes-in-range", put(X, low_row(515), 0, -1), put(X, high_row(515), 0, -16);
    else if (arg == "H3") {
      name = "H3-byte-cell-128-number-in-range", put(X, low_row(2), 0, 128);
      const long long number = 128 + 256LL * X[high_row(2) * COLS];
      need(number >= -4096 && number <= 4095, "H3: the number left its range, the case would test two things");
    } else if (arg == "H4") name = "H4-high-digit-16-makes-4096-bytes-in-range", put(X, low_row(514), 0, 0), put(X, high_row(514), 0, 16);
    else if (arg == "H5") name = "H5-byte-128-in-the-four-digit-unit", put(X, 2, DT_AT, 128);
    else need(false, "unknown hostile case");
    const LinMatrix bad = matrix_of(X);
    if (form == "a") run(W, "hostile", name, "a", bad, bad, 1);   // honest prover code on the hostile table
    else if (form == "b") run(W, "hostile", name, "b", bad, honest, 1);  // a complete proof that speaks of the honest matrix
    else run(W, "hostile", name, "c", bad, bad, 1, &honest);      // speaks of the hostile table, with the honest matrix's multiplicities
    return 0;
  }
  need(mode == "complete", "mode: shape | honest | hostile | complete");
  std::string name;
  if (arg == "C1") name = "C1-weights-4095-and-minus-4096", put_weight(X, 1, 1, 4095), put_weight(X, 515, 1, -4096);
  else if (arg == "C2") name = "C2-dt-78848", put_row0(X, DT_AT, 78848);
  else if (arg == "C3") name = "C3-dt-minus-23424", put_row0(X, DT_AT, -23424);
  else if (arg == "C4") { name = "C4-control-dt-four-digits-127"; for (unsigned q = 0; q < 4; q++) put(X, q, DT_AT, 127); }
  else need(false, "unknown completeness case");
  const LinMatrix changed = matrix_of(X);
  run(W, "complete", name, "-", changed, changed, 1);
  return 0;
}
