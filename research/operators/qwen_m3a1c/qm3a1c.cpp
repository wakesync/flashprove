// SPDX-License-Identifier: Apache-2.0
// Research-only (issue #229, sub-step (c)). Not a serving protocol.
//
// The in_proj outputs of one Gated DeltaNet head for ONE token, as a linear claim on the committed
// weight table of research/operators/qwen_m3a1 (same table layout and LinCase), with the layer's
// normed input a public.
//   - 514 covered table rows r = 1..514 (q, k, v, z: 128 each; a, b: 1 each), public shift s_r.
//   - Trace (research product oracle, research/operators/qwen_deltanet/product.h): cells x_r and
//     rem_r with exact classes by bits: x_r in [-2^23, 2^23), rem_r in [0, 2^s_r).
//   - Tie: on the trace chain (first query: relations, table name, a) the verifier draws rho
//     (10 elements) and a second point (13 elements); the prover sends v. One claim on the trace:
//     sum_r eq(rho, r) (2^s_r x_r + rem_r - 2^(s_r - 1)) = v. One LIN request on the table
//     (blocks/iop/lin.h) with row weights g[r] = eq(rho, r) on the covered rows, so its message W
//     is g^T M, and ONE CALLER CLAIM on W in the request's own group: sum_{j < 5120} a_j W[j] = v.
//     lin.h, above lin_first_prove_on_shape(): "After this call the caller may add claims of its
//     own to the group LinFirst::own; then it seals the chain."
//   - LIN's own (Eval) claim gets the second point and the prover's value t; it adds nothing.
// No existing file is changed. LIN's chains follow blocks/iop/tests/lin_world.h, with one plan of
// this file's own: the request's second chain batches 6 claims, not 5 (second_plan()).
//
// Usage: qm3a1c.bin <M.i32> <a.i32> <ref.i64> honest <seed>
//        qm3a1c.bin <M.i32> <a.i32> <ref.i64> case <name> <seed>
// Case N6 (a prover that fits W to the caller's claim) was added by amendment A2, after the 16 runs
// registered first; those were made with the program as it stood one commit earlier.
// Prints one JSON line per proof.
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

#include "iop/tests/lin_world.h"
#include "toy/toy_coins.h"
#include "../qwen_deltanet/product.h"

using namespace blk;

static void need(bool ok, const char *s) { if (!ok) { std::fprintf(stderr, "FAIL: %s\n", s); std::exit(1); } }
static F fi(i64 x) { return x >= 0 ? F{u64(x)} : F{P - u64(-x)}; }
static double secs(std::chrono::steady_clock::time_point a) { return std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count(); }
static long rss_kb() { rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_maxrss; }

// ---- public layout ----
constexpr u64 ROWS = 595, COLS = 8192, DM = 5120, NOUT = 514, FIRST_ROW = 1;
constexpr unsigned KCOL = 13, KROW = 10, XBITS = 24;
constexpr i64 A_MAX = 2047, X_OFFSET = i64(1) << 23;
constexpr u64 TIE_LABEL = 0x46504d43ULL;  // "FPMC": this lane's own transcript domain
// Output i is table row 1 + i. Shift = the row's tensor exponent (DESIGN 5.0): in_proj_qkv 13, in_proj_z 14, in_proj_a 14, in_proj_b 16.
static unsigned shift_of(u64 i) { return i < 384 ? 13 : i < 513 ? 14 : 16; }

// Columns of the product oracle: x_i at column i, rem_i at column 514 + i, each (a, b, c) = (value, 0, 0);
// then the bits of every x, then of every rem, each column (b, b, b), so b * b = b once a = b and c = a hold.
struct Layout { std::vector<u64> xbit, rbit; u64 columns = 0; unsigned log_len = 0; };
static Layout layout() {
  Layout L; u64 c = 2 * NOUT;
  for (u64 i = 0; i < NOUT; i++) L.xbit.push_back(c), c += XBITS;
  for (u64 i = 0; i < NOUT; i++) L.rbit.push_back(c), c += shift_of(i);
  L.columns = c; while ((u64(1) << L.log_len) < c) L.log_len++;
  return L;
}
static std::vector<WideRelation> relations(const Layout &L) {
  std::vector<WideRelation> r;
  for (u64 i = 0; i < NOUT; i++) {
    WideRelation a;  // x_i - sum_k 2^k bit_k = -2^23, so x_i is in [-2^23, 2^23)
    a.terms.push_back({0, i, F{1}});
    for (unsigned k = 0; k < XBITS; k++) a.terms.push_back({0, L.xbit[i] + k, fi(-(i64(1) << k))});
    a.target = fi(-X_OFFSET);
    r.push_back(a);
  }
  for (u64 i = 0; i < NOUT; i++) {
    WideRelation a;  // rem_i - sum_k 2^k bit_k = 0, so rem_i is in [0, 2^s_i)
    a.terms.push_back({0, NOUT + i, F{1}});
    for (unsigned k = 0; k < shift_of(i); k++) a.terms.push_back({0, L.rbit[i] + k, fi(-(i64(1) << k))});
    a.target = F{0};
    r.push_back(a);
  }
  for (u64 c = 2 * NOUT; c < L.columns; c++) {
    r.push_back({{{0, c, F{1}}, {1, c, fi(-1)}}, F{0}});
    r.push_back({{{0, c, F{1}}, {2, c, fi(-1)}}, F{0}});
  }
  return r;
}
struct Cells { std::vector<i64> x, rem; };
// Honest decomposition of (value + offset) mod 2^bits: a value out of class gets bits of another
// value, so its class relation is false.
static Table trace_table(const Layout &L, const Cells &c) {
  Table t(1, 3, u64(1) << L.log_len);
  auto bits = [&](u64 first, u64 s, unsigned nb) {
    for (unsigned k = 0; k < nb; k++) { const E b = E::from(F{(s >> k) & 1}); for (int r = 0; r < 3; r++) t.set(r, first + k, b); }
  };
  for (u64 i = 0; i < NOUT; i++) {
    t.set(0, i, E::from(fi(c.x[i])));
    bits(L.xbit[i], u64(c.x[i] + X_OFFSET) & ((u64(1) << XBITS) - 1), XBITS);
    t.set(0, NOUT + i, E::from(fi(c.rem[i])));
    bits(L.rbit[i], u64(c.rem[i]) & ((u64(1) << shift_of(i)) - 1), shift_of(i));
  }
  return t;
}
// The integer outputs: u_i = sum_j a_j M[1 + i][j]; x_i = floor((u_i + 2^(s-1)) / 2^s); rem_i the remainder.
static Cells outputs(const std::vector<i64> &M, const std::vector<i64> &a) {
  Cells c; c.x.resize(NOUT), c.rem.resize(NOUT);
  for (u64 i = 0; i < NOUT; i++) {
    __int128 u = 0;
    for (u64 j = 0; j < DM; j++) u += (__int128)a[j] * M[(FIRST_ROW + i) * COLS + j];
    const unsigned s = shift_of(i);
    const __int128 t = u + (__int128(1) << (s - 1)), two_s = __int128(1) << s;
    const __int128 x = t >= 0 ? t / two_s : -((-t + two_s - 1) / two_s);
    c.x[i] = (i64)x, c.rem[i] = (i64)(t - x * two_s);
  }
  return c;
}
static std::vector<F> to_field(const std::vector<i64> &a) { std::vector<F> f; for (i64 x : a) f.push_back(fi(x)); return f; }
// Admission (DESIGN 6): the verifier's check on the public input, before any relation is built.
static const char *admit(const std::vector<i64> &a) {
  if (a.size() != DM) return "admission: the public input has not 5,120 entries";
  for (i64 x : a)
    if (x < -A_MAX || x > A_MAX) return "admission: a public input value is outside [-2047, 2047]";
  return nullptr;
}

// ---- the trace chain ----
struct TraceRun { ToyRun product; std::vector<WideRelation> relations; IndexName table; std::vector<F> input; explicit TraceRun(const Setting &s) : product(s) {} };
struct TraceBound { ToyPublic product; Public<std::vector<WideRelation>> relations; Public<IndexName> table; Public<std::vector<F>> input; };
struct TieOut { std::vector<E> rho, psi2; E v = E::zero(); };
static TraceBound trace_bind(Binder &b, const TraceRun &run) {
  TraceBound x; x.product = toy_bind_run(b, run.product);
  x.relations = b.statement("in_proj output cell class relations v1", run.relations);
  x.table = b.statement("weight table", run.table);
  x.input = b.statement("the layer's normed input, public", run.input);
  return x;
}
// As trace_size() of research/operators/qwen_m3a1/qm3a1.cpp, with this step's relations, one tie
// row, the two points (10 + 13 draws) and the tie value (1 scalar) before the proximity test.
static TraceRun trace_size(const Setting &set, unsigned log_len, std::vector<WideRelation> rel, const IndexName &table, std::vector<F> input) {
  TraceRun run(set);
  const unsigned log_n = log_len + 1, mask_log_n = log_len + 1;
  const std::vector<StageChoice> further = {{1, 1, log_len, log_len}, {0, 0, log_len, log_len}};
  const u64 rows = toy_rows_batched(set) + rel.size() + 1;
  run.product.shape.text = toy_text("research-qwen-m3a1c-inproj-cells-v1", set, {{"relations", rel.size()}, {"log-length", log_len}, {"log-n", log_n}, {"mask-log-n", mask_log_n}, {"outputs", NOUT}}, further);
  Plan plan(set);
  GroupSize g; g.name = "a, b, c"; g.k = 2, g.h = 0;
  g.main.name = "rows", g.main.log_n = log_n, g.main.ell = u64(1) << log_len;
  const u64 masks = 1 + 2 * u64(log_len) + 2 + 2;
  g.mask.name = "mask row", g.mask.log_n = mask_log_n, g.mask.over_E = true;
  g.mask.ell = pow2_at_least(std::max<u64>(masks + set.samples, 2 * g.k + 1 - g.h));
  u64 t = 0;
  for (int turn = 0; turn < 16; turn++) {
    g.main.r = g.mask.r = tail_for(set, t);
    GroupLoad load; load.cube_bits = stage_cube_bits(g); load.batched_rows = rows;
    g = size_group(set, plan.scope(), g, load);
    if (analysis(set, g).bad()) { plan.refuse("no slack"); run.product.plan = plan.finish(); return run; }
    const u64 more = plan_positions(plan, analysis(set, g).at.agree, Bound(Real::two_to(-(long)set.target - 30)));
    if (more <= t) break;
    t = more;
  }
  const std::vector<Stage> stages = solve_stages(plan, g, t, further);
  if (plan.refused()) { run.product.plan = plan.finish(); return run; }
  run.product.stages = iopp_stages(stages, run.product.shape.codes);
  if (const char *fault = iopp_sized_fault(run.product.shape.codes, run.product.stages, stages)) { plan.refuse(fault); run.product.plan = plan.finish(); return run; }
  plan_chain_start(plan, "trace", true);
  toy_plan_preamble(plan, run.product.shape, run.product.stages, {g});
  plan_join(plan, "in_proj tie points", KROW + KCOL);
  plan_scalars(plan, "in_proj tie value", "in_proj tie", 1);
  plan_iopp(plan, g.name, stages, tree_sizes(run.product.shape.codes, toy_first_message(OracleNotice{run.product.shape.oracle(), 0}, run.product.stages)), rows, 0, true);
  run.product.plan = plan.finish();
  run.relations = std::move(rel); run.table = table; run.input = std::move(input);
  return run;
}
// sum_i eq(rho, 1 + i) (2^s_i x_i + rem_i) = v + sum_i eq(rho, 1 + i) 2^(s_i - 1)
static Row tie_row(OracleId o, const std::vector<E> &rho, const E &v) {
  Row r; r.name = "in_proj outputs at the tie point";
  E c = E::zero();
  for (u64 i = 0; i < NOUT; i++) {
    const E e = eq_index(FIRST_ROW + i, rho.data(), KROW);
    const unsigned s = shift_of(i);
    r.add_unit(o, Part::MAIN, 0 + 4 * i, e * F{u64(1) << s});
    r.add_unit(o, Part::MAIN, 0 + 4 * (NOUT + i), e);
    c += e * F{u64(1) << (s - 1)};
  }
  r.target = v + c; return r;
}
static E row_local(const Row &r, const Table &t) {  // units only (wide rows and the tie row)
  E x = E::zero(); for (const Unit &u : r.units) x += u.coeff * t.at(u.index % 4, u.index / 4); return x;
}
enum class VFrom { TRACE, TABLE };
// u_field: the prover's table rows times its input, in the field (used for VFrom::TABLE).
static Writer trace_prove(const TraceRun &run, const Table &tab, const std::vector<F> &u_field, VFrom vfrom, bool local, u64 seed, TieOut &out) {
  EngineCpu engine; ToyCoins coins(1000 + seed); Writer proof;
  Binder b(TIE_LABEL, run.product.plan); const TraceBound in = trace_bind(b, run);
  ProverRounds ch(b, random_digest(coins), proof, [&](const ChainPrefix &p, unsigned bits) { return engine.search_nonce(p, bits); });
  ProverContext pr(in.product.codes, ch, engine, coins); FoldMask mask;
  const GroupId g = toy_prove_preamble(pr, in.product, tab, mask); const OracleId o = pr.st.group(g).members[0];
  for (const auto &a : ch.get(in.relations)) { Row row = wide_row(o, a); if (local) row.target = row_local(row, tab); pr.st.add_row(g, std::move(row)); }
  std::vector<E> rho(KROW), psi2(KCOL);
  { AlgebraicDraw from = ch.close_algebraic(R_JOIN); for (E &z : rho) z = from.draw(); for (E &z : psi2) z = from.draw(); }
  E v = E::zero();
  if (vfrom == VFrom::TRACE) { const Row zero = tie_row(o, rho, E::zero()); v = row_local(zero, tab) - zero.target; }
  else for (u64 i = 0; i < NOUT; i++) v += eq_index(FIRST_ROW + i, rho.data(), KROW) * u_field[i];
  ch.send(v);
  Row tie = tie_row(o, rho, v); if (local) tie.target = row_local(tie, tab); pr.st.add_row(g, std::move(tie));
  iopp_prove(pr, g, in.product.stages, in.product.choice, std::move(mask)); ch.finish(); pr.st.require_all_tested();
  out.rho = rho, out.psi2 = psi2, out.v = v;
  return proof;
}
static bool trace_decide(VerifierRounds &ch, const TraceBound &in, TieOut &out, Notes *notes) {
  VerifierContext vf(in.product.codes, ch); vf.notes = notes;
  GroupId g = 0; FoldMask mask;
  if (!toy_verify_preamble(vf, in.product, g, mask)) return false;
  const OracleId o = vf.st.group(g).members[0];
  wide_rows(vf.st, g, ch.get(in.relations));
  std::vector<E> rho(KROW), psi2(KCOL);
  { AlgebraicDraw from = ch.close_algebraic(R_JOIN); for (E &z : rho) z = from.draw(); for (E &z : psi2) z = from.draw(); }
  E v; if (!ch.recv(v)) return false;
  vf.st.add_row(g, tie_row(o, rho, v));
  if (!iopp_verify(vf, g, in.product.stages, in.product.choice, std::move(mask))) return false;
  vf.st.require_all_tested();
  out.rho = rho, out.psi2 = psi2, out.v = v; return true;
}

// ---- LIN on the table (chains as blocks/iop/tests/lin_world.h; own first-chain statement, own second plan) ----
static const LinCase LCASE = {"qwen m3a1 head table", 7, 6, ROWS, 0, 1, 24, 1, 2, 4096, 4096, 4096, true, 1, 0, 12, false};
// The request's second chain, as lin_world() lays it, but its own test batches 6 claims:
// (Eval), the caller's claim on W, (Dot), and one sample claim for each of the three members.
static Planned second_plan(const LinWorld &w) {
  need(!w.S.own_split_needed(), "this plan is for W and Omega under one code");
  Plan second = toy_empty_plan();
  toy_plan_iopp(second, w.codes, w.S.test_own, LCASE.draws, w.S.choice, w.S.masks_ahead, 3 + 3);
  return second;
}
struct FirstBound { LinPublic lin; Public<OracleNotice> input; Public<LinBindingShape> binding; Public<std::vector<E>> rho, psi2; Public<E> v; Public<std::vector<F>> a; };
static FirstBound bind_first(Binder &b, const LinWorld &w, const IndexName &table, const TieOut &tie, const std::vector<F> &a) {
  FirstBound x; b.configuration(w.configuration);
  lin_bind_parameters(b, w.codes, w.S, x.lin);
  x.input = b.parameter("a request's mask message", w.input), x.binding = b.parameter("the binding tree", w.binding);
  lin_bind_table(b, table, x.lin);
  x.rho = b.statement("in_proj tie point", tie.rho), x.psi2 = b.statement("in_proj second point", tie.psi2);
  x.v = b.statement("in_proj tie value", tie.v), x.a = b.statement("the layer's normed input, public", a);
  return x;
}
// g[r] = eq(rho, r) for the covered rows 1..514, 0 for every other row; written out.
static std::vector<E> row_weight_values(const std::vector<E> &rho) {
  std::vector<E> g(size_t(1) << KROW, E::zero());
  for (u64 i = 0; i < NOUT; i++) g[FIRST_ROW + i] = eq_index(FIRST_ROW + i, rho.data(), KROW);
  return g;
}
static Tensor row_weights(const LinShape &S, const std::vector<E> &rho) {
  need(S.k_row() == KROW, "the table's row bits");
  Tensor t; t.push_dense(KROW);
  t.set_values(std::make_shared<std::vector<E>>(row_weight_values(rho)), 0);
  return t;
}
// THE CALLER'S CLAIM: sum over j < 5,120 of a_j W[j] = v, on LIN's message W = g^T M.
static Row input_row(const Codes &codes, const LinShape &S, OracleId w, const std::vector<F> &a, const E &v) {
  Row r; r.name = "in_proj: the public input on W";
  const VectorLay lay = vector_lay(codes, S.w, S.w_rows_high);
  for (u64 j = 0; j < a.size(); j++)
    if (a[j].v != 0) r.add_unit(w, Part::MAIN, lay.index(j), E::from(a[j]));
  r.target = v; return r;
}
// fit_w_at: COLS for the honest prover. Otherwise (amendment A2, case N6) a column j with a_j != 0: the prover
// adds to W[j] whatever makes the caller's claim sum_j a_j W[j] = v true for the v of its trace, so W is no
// longer g^T M. Its (Eval) target is then the true value of that W at the second point. Only (Dot) is false.
static LinView lin_prove(const LinWorld &w, IndexCpu &index, const std::vector<i64> &M, const std::vector<F> &a, const TieOut &tie, u64 seed, u64 fit_w_at = COLS) {
  const LinShape &S = w.S; TestCoins coins(5000 + seed); EngineCpu engine; LinView view;
  const IndexName table{index.commitment(), index.record()};
  LinBinding binding(w.binding, w.configuration, coins);
  std::unique_ptr<LinBegun> begun; need(lin_begin(index, S, begun), "LIN: the table's tails cover a batch");
  Writer first_w, second_w, shared_w, path_w;
  Binder b(1, w.first); const FirstBound x = bind_first(b, w, table, tie, a);
  ProverRounds ch(b, toy_random_bytes(seed + 100), first_w);
  ProverContext P(x.lin.codes, ch, engine, coins);
  std::vector<OracleDraft> drafts; drafts.push_back(lin_draft(P, ch.get(x.input).shape, false, ch.get(x.input).leaf_class, {}));
  const OracleId input = send_prove(P, std::move(drafts))[0];
  LinClaim claim; claim.g.push_back(row_weights(S, ch.get(x.rho))); claim.psi = ch.get(x.psi2);
  const std::vector<E> g = row_weight_values(ch.get(x.rho));
  std::vector<E> wc(COLS, E::zero());  // W = g^T M, from the prover's own table
  for (u64 i = 0; i < NOUT; i++)
    for (u64 j = 0; j < COLS; j++) wc[j] += g[FIRST_ROW + i] * fi(M[(FIRST_ROW + i) * COLS + j]);
  if (fit_w_at < COLS) {
    need(fit_w_at < a.size() && a[fit_w_at].v != 0, "fit W at a column with a nonzero public input value");
    E gap = tie.v;
    for (u64 j = 0; j < a.size(); j++) gap = gap - wc[j] * a[j];
    wc[fit_w_at] += gap * inv(a[fit_w_at]);
  }
  claim.target = mle_eval(wc.data(), wc.size(), claim.psi.data(), KCOL);  // t: W at the second point
  claim.add_mask(P.st.masks(input).take(), E::zero());  // joins the request's mask message to its group; no weight
  ch.send(claim.target);
  LinFirst lf = lin_first_prove(P, x.lin, std::move(claim), wc);
  P.st.add_row(lf.own, input_row(P.st.codes(), S, lf.w, ch.get(x.a), ch.get(x.v)));
  Sealed seal; need(ch.seal(R_SEAL, seal), "seal"); ch.finish();
  binding.put(0, seal.digest());
  Binder sb(LIN_LABEL_SHARED, w.shared); sb.configuration(w.configuration);
  const LinPublic sx = lin_bind_shared(sb, w.codes, w.S, table, binding.root());
  ProverRounds sch(sb, Digest{}, shared_w); ProverContext SP(sx.codes, sch, engine, coins);
  LinShared shared; lin_shared_prove(SP, sx, w.test, index, std::move(begun), shared);
  lin_shared_tests_prove(SP, sx, shared);
  Sealed shared_seal; need(sch.seal(R_SEAL, shared_seal), "shared seal"); sch.finish(); SP.st.require_all_tested();
  Binder b2(LIN_LABEL_SECOND, w.second); b2.configuration(w.configuration); lin_bind_second(b2, seal, shared_seal);
  ProverRounds ch2(b2, toy_random_bytes(seed + 200), second_w);
  ProverContext P2 = lin_go_on(std::move(P), ch2);
  const LinSecond second = lin_second_prove(P2, x.lin, lf, SP, shared);
  lin_second_tests_prove(P2, x.lin, lf, second); ch2.finish(); P2.st.require_all_tested();
  binding.write_path(path_w, 0); lin_release(SP, shared);
  view.target = tie.v; view.first = first_w.bytes(), view.path = path_w.bytes(), view.shared = shared_w.bytes(), view.second = second_w.bytes();
  return view;
}
// The verifier's LIN side: rho, the second point and v as its own trace verification produced them, a as it holds it.
static bool lin_check(const LinWorld &w, const IndexKey &key, const TieOut &tie, const std::vector<F> &a, const LinView &view, const char *&reason) {
  const IndexName table{key.commitment(), key.rec};
  const TableRead read(key);  // ONE_TIME: the committer's own test; any reader
  Reader fb(view.first.data(), view.first.size());
  Binder b(1, w.first); const FirstBound x = bind_first(b, w, table, tie, a);
  VerifierSession session; VerifierRounds ch(b, fb, session); VerifierContext V(x.lin.codes, ch);
  std::vector<OracleId> ids;
  if (!send_verify(V, std::vector<OracleNotice>{ch.get(x.input)}, ids)) return reason = "LIN first part: the input message", false;
  LinClaim claim; claim.g.push_back(row_weights(w.S, ch.get(x.rho))); claim.psi = ch.get(x.psi2);
  if (!ch.recv(claim.target)) return reason = "LIN first part: the target", false;
  claim.add_mask(V.st.masks(ids[0]).take(), E::zero());
  LinFirst first;
  if (!lin_first_verify(V, x.lin, std::move(claim), first)) return reason = "LIN first part", false;
  V.st.add_row(first.own, input_row(V.st.codes(), w.S, first.w, ch.get(x.a), ch.get(x.v)));
  Sealed seal; if (!ch.seal(R_SEAL, seal) || !ch.finish()) return reason = "LIN first part: its end", false;
  Reader path(view.path.data(), view.path.size()); LinBindingRoot root;
  if (!lin_binding_root(path, ch.get(x.binding), ch.configuration(), seal.digest(), root) || !path.at_end()) return reason = "LIN path", false;
  Reader sbytes(view.shared.data(), view.shared.size());
  Binder sb(LIN_LABEL_SHARED, w.shared); sb.configuration(w.configuration);
  const LinPublic sx = lin_bind_shared(sb, w.codes, w.S, table, root);
  VerifierRounds sch(sb, sbytes, session); VerifierContext SV(sx.codes, sch); LinShared shared;
  if (!lin_shared_verify(SV, sx, w.test, read, shared)) return reason = "LIN shared part", false;
  if (!lin_shared_tests_verify(SV, sx, shared)) return reason = "LIN shared part: a proximity test", false;
  Sealed shared_seal; if (!sch.seal(R_SEAL, shared_seal) || !sch.finish()) return reason = "LIN shared part: its end", false;
  SV.st.require_all_tested();
  Reader b2bytes(view.second.data(), view.second.size());
  Binder b2(LIN_LABEL_SECOND, w.second); b2.configuration(w.configuration); lin_bind_second(b2, seal, shared_seal);
  VerifierRounds ch2(b2, b2bytes, session); VerifierContext V2 = lin_go_on(std::move(V), ch2); LinSecond second;
  if (!lin_second_verify(V2, x.lin, first, SV, shared, second)) return reason = "LIN second part", false;
  if (!lin_second_tests_verify(V2, x.lin, first, second)) return reason = "LIN second part: the proximity test on the request's own group (Eval, the public input on W, Dot)", false;
  if (!ch2.finish()) return reason = "LIN second part: its end", false;
  V2.st.require_all_tested();
  if (!session.accepted()) return reason = "LIN: the session is not accepted", false;
  reason = "accepted"; return true;
}

// ---- one statement, end to end ----
struct World {
  Layout L; std::vector<WideRelation> rel; LinWorld lw; Setting set;
  World() : lw(lin_world(LCASE, TableTest::ONE_TIME)) {
    L = layout(); rel = relations(L);
    lw.second = second_plan(lw);
    set = setting_goldilocks(); set.hash_block_bytes = HASH_BLOCK_BYTES; set.target = 10; set.set_work(ErrorKind::QUERY, Scope::REQUEST, 6);
    need(!lin_fault(lw.codes, lw.S), "LIN shape");
  }
};
static Table table_rows(const LinShape &S, const std::vector<i64> &M) {
  LinMatrix lm{ROWS, COLS, {}}; lm.a.resize(ROWS * COLS);
  for (u64 i = 0; i < ROWS * COLS; i++) lm.a[i] = fi(M[i]);
  return lin_table_rows(S, lm);
}
struct Committed { std::unique_ptr<IndexCpu> index; IndexKey key; };
static Committed commit(const World &W, const std::vector<i64> &M, u64 coin) {
  Committed c; TestCoins coins(coin);
  c.index.reset(new IndexCpu(W.lw.S.fold.index, table_rows(W.lw.S, M), coins));
  c.key = c.index->key();
  need(!index_key_fault(c.key), "an honest key is refused");
  return c;
}
struct Verdict { bool admitted = false, trace = false, lin = false; const char *admit_why = "admitted", *trace_why = nullptr, *lin_why = "not run"; };
static void emit(const char *mode, const std::string &name, u64 seed, const Verdict &d, const char *ref, const World &W, size_t trace_bytes, size_t lin_bytes, double commit_s, double prove_s, double verify_s) {
  std::printf("{\"mode\":\"%s\",\"case\":\"%s\",\"prover_seed\":%llu,\"accepted\":%s,\"admitted\":%s,\"admit_why\":\"%s\",\"trace_accepted\":%s,\"trace_why\":\"%s\",\"lin_accepted\":%s,\"lin_why\":\"%s\","
              "\"outputs_match_reference\":%s,\"rows_covered\":%llu,\"output_cells\":%llu,\"product_columns_used\":%llu,\"log_length\":%u,\"relations\":%zu,\"table_matrix\":[%llu,%llu],"
              "\"input_length\":%llu,\"lin_own_test_claims\":6,\"trace_proof_bytes\":%zu,\"lin_proof_bytes\":%zu,\"commit_s\":%.3f,\"prove_s\":%.3f,\"verify_s\":%.3f,\"peak_rss_kb\":%ld}\n",
              mode, name.c_str(), (unsigned long long)seed, d.admitted && d.trace && d.lin ? "true" : "false", d.admitted ? "true" : "false", d.admit_why, d.trace ? "true" : "false",
              d.trace_why ? d.trace_why : (d.trace ? "accepted" : "not run"), d.lin ? "true" : "false", d.lin_why, ref,
              (unsigned long long)NOUT, (unsigned long long)(2 * NOUT), (unsigned long long)W.L.columns, W.L.log_len, W.rel.size(), (unsigned long long)ROWS, (unsigned long long)COLS,
              (unsigned long long)DM, trace_bytes, lin_bytes, commit_s, prove_s, verify_s, rss_kb());
  std::fflush(stdout);
}
// The prover: table pM, bound input pa, trace cells `cells`. The verifier: the key of vM (default: the
// prover's table's key) and the input va.
struct Case {
  std::vector<i64> pM, pa; Cells cells; VFrom vfrom = VFrom::TRACE; bool local = false;
  bool other_key = false; std::vector<i64> vM; u64 verify_coin = 0; std::vector<i64> va;
  u64 fit_w_at = COLS;  // see lin_prove()
};
static void run_case(const World &W, const char *mode, const std::string &name, const Case &k, u64 seed, const char *ref) {
  auto t0 = std::chrono::steady_clock::now();
  Committed c = commit(W, k.pM, 77 + seed);
  Committed other; if (k.other_key) other = commit(W, k.vM, k.verify_coin);
  const IndexKey &vkey = k.other_key ? other.key : c.key;
  const double commit_s = secs(t0);
  const Table tab = trace_table(W.L, k.cells);
  std::vector<F> u_field(NOUT, F{0});
  if (k.vfrom == VFrom::TABLE)
    for (u64 i = 0; i < NOUT; i++)
      for (u64 j = 0; j < DM; j++) u_field[i] += fi(k.pa[j]) * fi(k.pM[(FIRST_ROW + i) * COLS + j]);
  auto tp = std::chrono::steady_clock::now();
  const IndexName pname{c.index->commitment(), c.index->record()};
  const std::vector<F> pa = to_field(k.pa);
  TraceRun run = trace_size(W.set, W.L.log_len, W.rel, pname, pa);
  need(run.product.plan->holds(), "trace plan holds");
  TieOut tie; Writer tp_bytes = trace_prove(run, tab, u_field, k.vfrom, k.local, seed, tie);
  LinView view = lin_prove(W.lw, *c.index, k.pM, pa, tie, seed, k.fit_w_at);
  const double prove_s = secs(tp);
  // The verifier: admission, then its own trace run bound to the key and the input it holds, then LIN.
  auto tv = std::chrono::steady_clock::now();
  Verdict d;
  if (const char *why = admit(k.va)) {
    d.admit_why = why, d.trace_why = "not run: the public input was refused at admission", d.lin_why = "not run: the public input was refused at admission";
  } else {
    d.admitted = true;
    const std::vector<F> va = to_field(k.va);
    const IndexName vname{vkey.commitment(), vkey.rec};
    TraceRun vrun = trace_size(W.set, W.L.log_len, W.rel, vname, va);
    TieOut vt;
    d.trace = run_verifier(TIE_LABEL, vrun.product.plan, vrun, trace_bind, trace_decide, tp_bytes.data(), tp_bytes.size(), vt, &d.trace_why);
    d.lin_why = "not run: the trace chain was refused";
    if (d.trace) d.lin = lin_check(W.lw, vkey, vt, va, view, d.lin_why);
  }
  const double verify_s = secs(tv);
  const size_t lin_bytes = view.first.size() + view.path.size() + view.shared.size() + view.second.size();
  emit(mode, name, seed, d, ref, W, tp_bytes.size(), lin_bytes, commit_s, prove_s, verify_s);
}

// p, q with a p + b q = gcd(a, b)
static i64 egcd(i64 a, i64 b, i64 &p, i64 &q) {
  if (b == 0) { p = a >= 0 ? 1 : -1, q = 0; return a >= 0 ? a : -a; }
  i64 p1, q1; const i64 g = egcd(b, a % b, p1, q1);
  p = q1, q = p1 - (a / b) * q1; return g;
}
template <class T> static std::vector<T> read_file(const char *path, size_t count, const char *what) {
  std::ifstream f(path, std::ios::binary); need(bool(f), what);
  std::vector<T> raw(count); f.read((char *)raw.data(), raw.size() * sizeof(T)); need(f.gcount() == (std::streamsize)(raw.size() * sizeof(T)), what);
  return raw;
}

int main(int argc, char **argv) {
  need(argc == 6 || argc == 7, "usage: qm3a1c.bin <M.i32> <a.i32> <ref.i64> honest <seed> | case <name> <seed>");
  const std::vector<int32_t> rawM = read_file<int32_t>(argv[1], ROWS * COLS, "M.i32");
  const std::vector<int32_t> rawa = read_file<int32_t>(argv[2], DM, "a.i32");
  const std::vector<int64_t> ref = read_file<int64_t>(argv[3], 2 * NOUT, "ref.i64");
  const std::vector<i64> M(rawM.begin(), rawM.end()), a(rawa.begin(), rawa.end());
  const std::string mode = argv[4];
  need((mode == "honest" && argc == 6) || (mode == "case" && argc == 7), "mode: honest <seed> | case <name> <seed>");
  const std::string name = mode == "case" ? argv[5] : "honest";
  const u64 seed = std::strtoull(argv[argc - 1], nullptr, 10);
  need(seed >= 1, "seed >= 1");
  World W;
  need(W.L.columns <= (u64(1) << 23), "the product oracle has more than 2^23 columns");
  const Cells honest = outputs(M, a);
  // Registered check 4: this program's integer outputs against the preparation script's (numpy).
  bool same = true;
  for (u64 i = 0; i < NOUT; i++) same = same && honest.x[i] == ref[i] && honest.rem[i] == ref[NOUT + i];
  need(same, "this program's in_proj outputs differ from the preparation script's reference");
  // The entries the negative tests touch: output 0 (table row 1), columns j0 < j1.
  u64 j0 = DM, j1 = DM; i64 bp = 0, bq = 0;
  for (u64 j = 0; j < DM && j0 == DM; j++) if (a[j] != 0) j0 = j;
  need(j0 < DM, "the public input is all zero");
  for (u64 j = j0 + 1; j < DM && j1 == DM; j++) if (a[j] != 0 && egcd(a[j0], a[j], bp, bq) == 1) j1 = j;
  need(j1 < DM && a[j0] * bp + a[j1] * bq == 1, "no coprime pair of public input values");
  const u64 r1 = FIRST_ROW;
  Case k; k.pM = M, k.pa = a, k.va = a, k.cells = honest;
  if (mode == "honest") {
    run_case(W, "honest", "honest", k, seed, "true");
    return 0;
  }
  // A table changed in two entries of row 1 so that the INTEGER equation holds with x_0 = target.
  auto forced = [&](i64 target) {
    std::vector<i64> M2 = M;
    const unsigned s = shift_of(0);
    __int128 u = 0; for (u64 j = 0; j < DM; j++) u += (__int128)a[j] * M[r1 * COLS + j];
    const __int128 delta = (__int128)target * (__int128(1) << s) + honest.rem[0] - (__int128(1) << (s - 1)) - u;
    M2[r1 * COLS + j0] += (i64)(delta * bp), M2[r1 * COLS + j1] += (i64)(delta * bq);
    const Cells c2 = outputs(M2, a);
    need(c2.x[0] == target && c2.rem[0] == honest.rem[0], "the changed table does not give the wanted output");
    return M2;
  };
  if (name == "N1a-output-off-by-one-v-from-trace") {
    k.cells.x[0] += 1;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N1b-output-off-by-one-v-from-table") {
    k.cells.x[0] += 1, k.vfrom = VFrom::TABLE, k.local = true;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N2a-weight-changed-other-key") {
    k.pM[r1 * COLS + j0] += 1, k.cells = outputs(k.pM, a);
    k.other_key = true, k.vM = M, k.verify_coin = 991;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N2b-weight-changed-registered-key") {
    std::vector<i64> M2 = M; M2[r1 * COLS + j0] += 1;
    k.cells = outputs(M2, a);
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N3a-input-changed-after-the-proof") {
    k.va[j0] += a[j0] > 0 ? -1 : 1;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N3b-proof-bound-to-changed-input") {
    k.pa[j0] += a[j0] > 0 ? -1 : 1, k.va = k.pa;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N4a-x-out-of-class-claim-true") {
    k.pM = forced(X_OFFSET), k.cells = outputs(k.pM, a), k.local = true;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N4b-rem-out-of-class-claim-true") {
    k.cells.x[0] -= 1, k.cells.rem[0] += i64(1) << shift_of(0), k.local = true;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N5-input-out-of-class") {
    k.pa[j0] = A_MAX + 1, k.va = k.pa, k.cells = outputs(M, k.pa);
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "N6-output-off-by-one-W-fitted") {
    k.cells.x[0] += 1, k.fit_w_at = j0;
    run_case(W, "negative", name, k, seed, "null");
  } else if (name == "C1-x-at-class-maximum") {
    k.pM = forced(X_OFFSET - 1), k.cells = outputs(k.pM, a);
    run_case(W, "completeness", name, k, seed, "null");
  } else if (name == "C2-x-at-class-minimum") {
    k.pM = forced(-X_OFFSET), k.cells = outputs(k.pM, a);
    run_case(W, "completeness", name, k, seed, "null");
  } else {
    need(false, "unknown case");
  }
  return 0;
}
