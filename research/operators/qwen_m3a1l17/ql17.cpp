// SPDX-License-Identifier: Apache-2.0
// Research-only (issue #238). Not a serving protocol.
//
// The M3a-1 weight-side statement of research/operators/qwen_m3a1/qm3a1.cpp (PR #231), included
// UNCHANGED (its main is renamed by the macro below), with three extra modes for two tables
// (layer 17, V head 0, stock and abliterated):
//   keys   <A.i32> <B.i32> <coin>          commit both tables with the same committer coin; print both roots
//   cross  <A.i32> <B.i32> <name>          honest proof over table A (prover seed 1), checked by a verifier
//                                          that holds table B's key (committed with coin 991, as H1)
//   regrind <A.i32> <B.i32> <name>         X2: a prover that holds table A and the cells of A's row 0, but
//                                          binds every chain to table B's name (root and record): trace
//                                          with v from A's row 0 and local targets, LIN on A's index under
//                                          B's name. Checked by a verifier that holds B's key.
// The regrind prover calls lin_shared_prove_on_shape directly, because lin_shared_prove refuses
// (BLK_REQUIRE) a keeper whose commitment differs from the chain's name; that refusal is a prover-side
// guard, not a verifier check. No verifier code is changed or added: run_verifier, trace_decide and
// lin_check are qm3a1.cpp's.
#define main qm3a1_main
#include "../qwen_m3a1/qm3a1.cpp"
#undef main

static std::vector<i64> load_M(const char *path) {
  std::ifstream f(path, std::ios::binary); need(bool(f), "open M.i32");
  std::vector<int32_t> raw(ROWS * COLS); f.read((char *)raw.data(), raw.size() * 4);
  need(f.gcount() == (std::streamsize)(raw.size() * 4), "M.i32 size");
  std::vector<i64> M(raw.begin(), raw.end());
  for (u64 j = NCELLS; j < COLS; j++) need(M[j] == 0, "row 0 is zero past the cells");
  return M;
}
static std::string hex(const std::vector<u8> &b) {
  static const char *d = "0123456789abcdef"; std::string s;
  for (u8 x : b) s += d[x >> 4], s += d[x & 15];
  return s;
}

// As qm3a1.cpp lin_prove, but the chains name `table` (another table's root and record) while the
// keeper is `index`.
static LinView lin_prove_named(const LinWorld &w, IndexCpu &index, const IndexName &table, const std::vector<F> &row0, const TieOut &tie, u64 seed) {
  const LinShape &S = w.S; TestCoins coins(5000 + seed); EngineCpu engine; LinView view;
  LinBinding binding(w.binding, w.configuration, coins);
  std::unique_ptr<LinBegun> begun; need(lin_begin(index, S, begun), "LIN: the table's tails cover a batch");
  Writer first_w, second_w, shared_w, path_w;
  Binder b(1, w.first); const FirstBound x = bind_first(b, w, table, tie.psi, tie.v);
  ProverRounds ch(b, toy_random_bytes(seed + 100), first_w);
  ProverContext P(x.lin.codes, ch, engine, coins);
  std::vector<OracleDraft> drafts; drafts.push_back(lin_draft(P, ch.get(x.input).shape, false, ch.get(x.input).leaf_class, {}));
  const OracleId input = send_prove(P, std::move(drafts))[0];
  LinClaim claim; claim.g.push_back(row0_weight(S)); claim.psi = ch.get(x.psi);
  std::vector<E> wc(COLS); for (u64 j = 0; j < COLS; j++) wc[j] = E::from(row0[j]);
  claim.target = ch.get(x.v);
  claim.add_mask(P.st.masks(input).take(), E::zero());
  ch.send(claim.target);
  LinFirst lf = lin_first_prove(P, x.lin, std::move(claim), wc);
  Sealed seal; need(ch.seal(R_SEAL, seal), "seal"); ch.finish();
  binding.put(0, seal.digest());
  Binder sb(LIN_LABEL_SHARED, w.shared); sb.configuration(w.configuration);
  const LinPublic sx = lin_bind_shared(sb, w.codes, w.S, table, binding.root());
  ProverRounds sch(sb, Digest{}, shared_w); ProverContext SP(sx.codes, sch, engine, coins);
  LinShared shared; shared.bound = sx;
  lin_shared_prove_on_shape(SP, SP.ch.get(sx.shape), sx.places, w.test, index, table.record, std::move(begun), shared);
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

// Diagnostic only (amendment A2): qm3a1.cpp's lin_check up to the end of LIN's shared part, the same
// steps in the same order, but it returns the shared chain's own first reason (VerifierRounds::why())
// instead of the coarse "LIN shared part". It decides nothing that lin_check does not.
static std::string lin_shared_why(const LinWorld &w, const IndexKey &key, const TieOut &tie, const LinView &view) {
  const IndexName table{key.commitment(), key.rec};
  const TableRead read(key);
  Reader fb(view.first.data(), view.first.size());
  Binder b(1, w.first); const FirstBound x = bind_first(b, w, table, tie.psi, tie.v);
  VerifierSession session; VerifierRounds ch(b, fb, session); VerifierContext V(x.lin.codes, ch);
  std::vector<OracleId> ids;
  if (!send_verify(V, std::vector<OracleNotice>{ch.get(x.input)}, ids)) return "first part: the input message";
  LinClaim claim; claim.g.push_back(row0_weight(w.S)); claim.psi = ch.get(x.psi);
  if (!ch.recv(claim.target)) return "first part: the target";
  if (claim.target != ch.get(x.v)) return "first part: target";
  claim.add_mask(V.st.masks(ids[0]).take(), E::zero());
  LinFirst first;
  if (!lin_first_verify(V, x.lin, std::move(claim), first)) return std::string("first part: ") + (ch.why() ? ch.why() : "?");
  Sealed seal; if (!ch.seal(R_SEAL, seal) || !ch.finish()) return "first part: its end";
  Reader path(view.path.data(), view.path.size()); LinBindingRoot root;
  if (!lin_binding_root(path, ch.get(x.binding), ch.configuration(), seal.digest(), root) || !path.at_end()) return "path";
  Reader sbytes(view.shared.data(), view.shared.size());
  Binder sb(LIN_LABEL_SHARED, w.shared); sb.configuration(w.configuration);
  const LinPublic sx = lin_bind_shared(sb, w.codes, w.S, table, root);
  VerifierRounds sch(sb, sbytes, session); VerifierContext SV(sx.codes, sch); LinShared shared;
  if (!lin_shared_verify(SV, sx, w.test, read, shared)) return std::string("shared part: ") + (sch.why() ? sch.why() : "(no reason recorded)");
  if (!lin_shared_tests_verify(SV, sx, shared)) return std::string("shared part, proximity test: ") + (sch.why() ? sch.why() : "(no reason recorded)");
  return "shared part passed";
}

static void regrind(const World &W, const std::string &name_of_case, const std::vector<i64> &A, const std::vector<i64> &B, u64 seed, bool diagnose = false) {
  auto t0 = std::chrono::steady_clock::now();
  Committed ca = commit(W, A, 77 + seed);
  Committed cb = commit(W, B, 991);
  const double commit_s = secs(t0);
  const IndexName bname{cb.key.commitment(), cb.key.rec};
  std::vector<F> row0(COLS); for (u64 j = 0; j < COLS; j++) row0[j] = fi(A[j]);
  std::vector<i64> cells(A.begin(), A.begin() + NCELLS);
  const Table tab = trace_table(W.L, cells);
  auto tp = std::chrono::steady_clock::now();
  TraceRun run = trace_size(W.set, W.L.log_len, W.rel, bname);
  need(run.product.plan->holds(), "trace plan holds");
  TieOut tie; Writer tp_bytes = trace_prove(run, tab, row0, VFrom::TABLE, true, seed, tie);
  LinView view = lin_prove_named(W.lw, *ca.index, bname, row0, tie, seed);
  const double prove_s = secs(tp);
  auto tv = std::chrono::steady_clock::now();
  TraceRun vrun = trace_size(W.set, W.L.log_len, W.rel, bname);
  TieOut vt; const char *twhy = nullptr;
  const bool tok = run_verifier(TIE_LABEL, vrun.product.plan, vrun, trace_bind, trace_decide, tp_bytes.data(), tp_bytes.size(), vt, &twhy);
  const char *lwhy = "not run: the trace chain was refused"; bool lok = false;
  if (tok) lok = lin_check(W.lw, cb.key, vt, view, lwhy);
  const double verify_s = secs(tv);
  const size_t lin_bytes = view.first.size() + view.path.size() + view.shared.size() + view.second.size();
  emit("hostile", name_of_case, tok, twhy, lok, lwhy, W, tp_bytes.size(), lin_bytes, commit_s, prove_s, verify_s);
  if (diagnose && tok) std::printf("{\"mode\":\"diagnostic\",\"case\":\"%s\",\"lin_shared_why\":\"%s\"}\n", name_of_case.c_str(), lin_shared_why(W.lw, cb.key, vt, view).c_str());
}

int main(int argc, char **argv) {
  if (argc >= 2 && (std::string(argv[1]) == "keys" || std::string(argv[1]) == "cross" || std::string(argv[1]) == "regrind" || std::string(argv[1]) == "regrind-why")) {
    need(argc == 5, "usage: ql17.bin keys|cross|regrind <A.i32> <B.i32> <coin|name>");
    const std::string mode = argv[1];
    const std::vector<i64> A = load_M(argv[2]), B = load_M(argv[3]);
    World W;
    if (mode == "keys") {
      const u64 coin = std::strtoull(argv[4], nullptr, 10);
      Committed ca = commit(W, A, coin), cb = commit(W, B, coin);
      const std::string ra = hex(ca.key.commitment()), rb = hex(cb.key.commitment());
      std::printf("{\"mode\":\"keys\",\"coin\":%llu,\"root_A\":\"%s\",\"root_B\":\"%s\",\"roots_equal\":%s,\"peak_rss_kb\":%ld}\n",
                  (unsigned long long)coin, ra.c_str(), rb.c_str(), ra == rb ? "true" : "false", rss_kb());
      return 0;
    }
    std::vector<i64> cells(A.begin(), A.begin() + NCELLS);
    if (mode == "cross") run_case(W, "hostile", argv[4], cells, A, VFrom::TRACE, false, 1, &B, 991);
    else regrind(W, argv[4], A, B, 1, mode == "regrind-why");
    return 0;
  }
  return qm3a1_main(argc, argv);
}
