// SPDX-License-Identifier: Apache-2.0
// Research-only: issue #301. The Q24 lookup, gain-fused RNE coefficient and packed four-byte output
// handoff of PR #294 as constraints on the bounded affine product oracle
// (research/operators/qwen_deltanet/product.h). Not a production verifier and not a model proof.
// Registration: experiments/20261207-301-qwen-q24-handoff-relation/PREREG.md.
//
// Public per coordinate: z, BF16 gain bits g, w, four raw output bytes. Public per statement: a
// sub-table of (address, word) rows; its SHA-256 is pinned below and checked outside the proof.
// k = 158 - max(1, E), sig = signed BF16 significand. Relation per coordinate:
//   gate (z, P, zP)        row a = public z, row b = sub-table word at public address z + 131072
//   gate (zP, sig, N)      row a = previous c, row b = public sig
//   C + 2^(B-1) in [0, 2^B), B = 56 - k; c0 = bit 0 (the parity of C)
//   A = N - 2^k C + 2^(k-1) - c0 in [0, 2^(k+1)),  D = 2^k - c0 - (N - 2^k C + 2^(k-1)) in [0, 2^(k+1))
//       => c0 <= N - 2^k C + 2^(k-1) <= 2^k - c0, i.e. C = RNE(N / 2^k), ties to even
//   gate (C, w, Cw)        row a = C, row b = public w
//   r in [0, 2^12); d_j + 128 in [0, 2^8), d_j = signed public byte j
//   Cw - r - 4096 (d0 + 2^8 d1 + 2^16 d2 + 2^24 d3) = 0
// No-wrap: |N| < 2^53, |2^k C| < 2^55, A, D < 2^(k+1) <= 2^54, |Cw| < 2^62 (admission bounds w).
#include <array>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <sstream>
#include <string>
#include "engine/engine_cpu.h"
#include "toy/toy_coins.h"
#include "../qwen_deltanet/product.h"
#include "../qwen_handoff/sha256.h"
using namespace blk;
static void need(bool b, const char *msg) { if (!b) throw std::runtime_error(msg); }
static F fi(i64 x) { need(x != std::numeric_limits<i64>::min(), "i64 min"); return x >= 0 ? F{u64(x)} : F{P - u64(-x)}; }
typedef __int128 i128;

// ---- verifier-pinned constants ----
static const char *SUBTABLE_SHA256 = "918aca7430305a3d4b1223a36c1f5281aa8a5f4f977c4a5ad66945f61605dc4a";
constexpr i64 ZMIN = -131072, ZMAX = 131071, RBITS = 12;

struct Coord { i64 z = 0; unsigned bits = 0; i64 w = 0; std::array<int, 4> bytes{}; i64 refC = 0, refR = 0; };
struct Stmt { std::vector<Coord> c; const std::map<i64, i64> *table = nullptr; };
struct Wit { i64 P = 0, sig = 0, N = 0, C = 0, r = 0; std::array<i64, 4> d{}; };

static std::string hex(const std::array<uint8_t, 32> &h) { static const char *x = "0123456789abcdef"; std::string s; for (auto b : h) s += x[b >> 4], s += x[b & 15]; return s; }
static std::string table_digest(const std::map<i64, i64> &t) {
  std::vector<uint8_t> msg = {'f','p','-','q','2','4','-','s','u','b','t','a','b','l','e','-','v','1'};
  for (auto &[a, p] : t) {
    for (int j = 0; j < 4; j++) msg.push_back(uint8_t(u64(a) >> (8 * j)));
    for (int j = 0; j < 4; j++) msg.push_back(uint8_t(u64(p) >> (8 * j)));
  }
  return hex(sha256(msg));
}
static std::map<i64, i64> load_table(const std::string &path) {
  std::ifstream f(path); need(bool(f), "subtable file");
  size_t n; f >> n; std::map<i64, i64> t; i64 prev = -1;
  for (size_t i = 0; i < n; i++) {
    i64 a, p; need(bool(f >> a >> p), "subtable row"); need(a > prev && a <= ZMAX - ZMIN && p >= 0 && p < (i64(1) << 28), "subtable order/class");
    prev = a; t[a] = p;
  }
  need(table_digest(t) == SUBTABLE_SHA256, "subtable digest differs from the pinned digest");
  return t;
}
static i64 sig_of(unsigned bits) { const i64 e8 = (bits >> 7) & 255, s = (e8 ? 128 : 0) + (bits & 127); return (bits >> 15) ? -s : s; }
static int k_of(unsigned bits) { const int e8 = (bits >> 7) & 255; return 158 - std::max(1, e8); }
static int signed_byte(int b) { return b >= 128 ? b - 256 : b; }

// Admission: refused, never clipped. Throws on refusal.
static void admit(const Stmt &st) {
  need(st.table != nullptr && !st.c.empty(), "statement shape");
  need(table_digest(*st.table) == SUBTABLE_SHA256, "admission: sub-table digest differs from the pinned digest");
  for (auto &[a, p] : *st.table) need(a >= 0 && a <= ZMAX - ZMIN && p >= 0 && p < (i64(1) << 28), "admission: sub-table class");
  for (const auto &c : st.c) {
    need(c.z >= ZMIN && c.z <= ZMAX, "admission: z outside the signed 18-bit domain");
    need(st.table->count(c.z - ZMIN) == 1, "admission: address not in the pinned sub-table");
    need(c.bits < 65536, "admission: gain bits");
    const int e8 = (c.bits >> 7) & 255;
    need(e8 >= 105 && e8 <= 157, "admission: gain exponent outside [105, 157]");
    const int k = k_of(c.bits);
    need(std::llabs(c.w) <= (i64(1) << std::min(7 + k, 24)), "admission: w outside its class");
    for (int b : c.bytes) need(b >= 0 && b < 256, "admission: byte");
  }
}

// ---- circuit ----
struct Wire { u64 c; unsigned r; };
struct Circuit {
  bool witness; std::vector<std::array<F, 3>> cols; std::vector<WideRelation> rel;
  explicit Circuit(bool w) : witness(w) {}
  AffineTerm term(Wire x, i64 k = 1) { return {x.r, x.c, fi(k)}; }
  void eq(std::vector<AffineTerm> ts, i64 rhs = 0) { rel.push_back({std::move(ts), fi(rhs)}); }
  Wire cell(i64 x) { if (!witness) x = 0; u64 c = cols.size(); cols.push_back({fi(x), F{0}, F{0}}); return {c, 0}; }
  u64 gate(F a, F b) { if (!witness) a = b = F{0}; u64 c = cols.size(); cols.push_back({a, b, a * b}); return c; }
  Wire bit(i64 v) {
    if (!witness) v = 0;
    u64 c = cols.size(); cols.push_back({fi(v), fi(v), fi(v) * fi(v)});
    eq({{0, c, F{1}}, {1, c, fi(-1)}}); eq({{2, c, F{1}}, {0, c, fi(-1)}});
    return {c, 0};
  }
  // a + offset in [0, 2^bits); returns the bit wires. A hostile value outside gets the low bits of
  // its two's complement, so the bit gates hold and only the reconstruction fails.
  std::vector<Wire> range(Wire a, i128 aval, unsigned bits, i64 offset = 0) {
    const u64 n = witness ? u64(aval + offset) : 0;
    std::vector<AffineTerm> t{term(a)}; std::vector<Wire> out;
    for (unsigned j = 0; j < bits; j++) { Wire b = bit(i64((n >> j) & 1)); out.push_back(b); t.push_back(term(b, -(i64(1) << j))); }
    eq(t, -offset); return out;
  }
};
static F fbig(i128 x) { // exact residue of |x| < 2^100
  const bool neg = x < 0; unsigned __int128 m = neg ? (unsigned __int128)(-x) : (unsigned __int128)x;
  F v = F{u64(m % P)}; return neg ? F{0} - v : v;
}

// All targets and coefficients come from the statement and pinned constants; witness only fills cells.
static Circuit build(const Stmt &st, const std::vector<Wit> *wit) {
  admit(st);
  const bool W = wit != nullptr; Circuit c(W);
  for (size_t i = 0; i < st.c.size(); i++) {
    const Coord &q = st.c[i]; const Wit w = W ? wit->at(i) : Wit();
    const int k = k_of(q.bits), B = 56 - k; const i64 twok = i64(1) << k, half = i64(1) << (k - 1);
    const i64 Ptab = st.table->at(q.z - ZMIN), sig = sig_of(q.bits);
    // lookup gate
    const u64 g1 = c.gate(fi(q.z), fi(w.P));
    c.eq({{0, g1, F{1}}}, q.z);
    c.eq({{1, g1, F{1}}}, Ptab);
    // gain gate
    const u64 g2 = c.gate(fi(q.z) * fi(w.P), fi(w.sig));
    c.eq({{0, g2, F{1}}, {2, g1, fi(-1)}});
    c.eq({{1, g2, F{1}}}, sig);
    // RNE
    Wire Cc = c.cell(w.C);
    auto cb = c.range(Cc, w.C, unsigned(B), i64(1) << (B - 1));
    const Wire c0 = cb[0];
    const i64 c0v = W ? (u64(w.C + (i64(1) << (B - 1))) & 1) : 0;
    const i128 t = i128(w.N) - i128(twok) * w.C + half;
    const i128 A = t - c0v, D = i128(twok) - c0v - t;
    Wire Ac = c.cell(0), Dc = c.cell(0);
    if (W) { c.cols[Ac.c][0] = fbig(A); c.cols[Dc.c][0] = fbig(D); }
    c.range(Ac, A, unsigned(k + 1));
    c.range(Dc, D, unsigned(k + 1));
    c.eq({c.term(Ac), {2, g2, fi(-1)}, c.term(Cc, twok), c.term(c0)}, half);          // A - N + 2^k C + c0 = 2^(k-1)
    c.eq({c.term(Dc), {2, g2, F{1}}, c.term(Cc, -twok), c.term(c0)}, twok - half);   // D + N - 2^k C + c0 = 2^(k-1)
    // floor and packing
    const u64 g3 = c.gate(fi(w.C), fi(q.w));
    c.eq({{0, g3, F{1}}, c.term(Cc, -1)});
    c.eq({{1, g3, F{1}}}, q.w);
    Wire rc = c.cell(w.r); c.range(rc, w.r, RBITS);
    std::vector<AffineTerm> pack{{2, g3, F{1}}, c.term(rc, -1)};
    for (int j = 0; j < 4; j++) {
      Wire dj = c.cell(w.d[j]); c.range(dj, w.d[j], 8, 128);
      c.eq({c.term(dj)}, signed_byte(q.bytes[j]));
      pack.push_back(c.term(dj, -(i64(4096) << (8 * j))));
    }
    c.eq(pack, 0);
  }
  return c;
}
static WideRun run_for(const Circuit &c) {
  unsigned L = 1; while ((u64(1) << L) < c.cols.size()) L++;
  Setting set = setting_goldilocks(); set.hash_block_bytes = HASH_BLOCK_BYTES; set.target = 10; set.set_work(ErrorKind::QUERY, Scope::REQUEST, 6);
  auto run = wide_size(set, L, L + 1, L + 1, {{1, 1, L, L}, {0, 0, L, L}}, c.rel);
  run.product.shape.text += "operator-family qwen-q24-handoff-v1\nsubtable " + std::string(SUBTABLE_SHA256) + "\n";
  need(run.product.plan->holds(), "plan refused"); return run;
}
static Table table_for(const Circuit &c) {
  u64 n = 2; while (n < c.cols.size()) n *= 2; Table t(1, 3, n);
  for (size_t j = 0; j < c.cols.size(); j++) for (int r = 0; r < 3; r++) t.set(r, j, E::from(c.cols[j][r]));
  return t;
}
static E eval(const WideRelation &r, const Table &t) { E v = E::zero(); for (auto z : r.terms) v += E::from(z.coefficient) * t.at(z.row, z.column); return v; }
static size_t violated(const Circuit &c, const Table &t) { size_t n = 0; for (auto &r : c.rel) n += !(eval(r, t) == E::from(r.target)); return n; }
static Writer prove(const WideRun &run, const Table &t, bool hostile, u64 seed) {
  EngineCpu engine; ToyCoins coins(seed); Writer proof; Binder b(WIDE_LABEL, run.product.plan); auto in = wide_bind(b, run);
  ProverRounds ch(b, random_digest(coins), proof, [&](const ChainPrefix &p, unsigned bits) { return engine.search_nonce(p, bits); });
  ProverContext pr(in.product.codes, ch, engine, coins); FoldMask mask;
  auto g = toy_prove_preamble(pr, in.product, t, mask); auto oracle = pr.st.group(g).members[0];
  for (auto &a : ch.get(in.relations)) { auto row = wide_row(oracle, a); if (hostile) row.target = eval(a, t); pr.st.add_row(g, std::move(row)); }
  iopp_prove(pr, g, in.product.stages, in.product.choice, std::move(mask)); ch.finish(); pr.st.require_all_tested(); return proof;
}
// Public entry: witness-free derivation from the statement only.
static bool verify(const Stmt &st, const u8 *d, size_t n) {
  try { auto c = build(st, nullptr); return wide_verify(run_for(c), d, n); } catch (const std::exception &) { return false; }
}

// ---- witness (integer arithmetic, __int128) ----
static i64 rne_pow2(i128 N, int k) {
  const i128 two = i128(1) << k; i128 q = N >= 0 ? N / two : -((-N + two - 1) / two); const i128 r = N - q * two;
  if (2 * r > two || (2 * r == two && (q & 1))) q++;
  return i64(q);
}
static i64 floor_div(i128 a, i64 d) { i128 q = a / d; if ((a % d != 0) && ((a < 0) != (d < 0))) q--; return i64(q); }
static void outputs(Wit &w, i64 z, int k, i64 wv) {
  w.N = i64(i128(z) * w.P * w.sig); w.C = rne_pow2(i128(z) * w.P * w.sig, k);
  const i128 Cw = i128(w.C) * wv; const i64 y = floor_div(Cw, 4096); w.r = i64(Cw - i128(y) * 4096);
  i64 v = y; for (int j = 0; j < 4; j++) { const i64 b = floor_div(i128(v) + 128, 256); w.d[j] = v + 128 - 256 * b - 128; v = b; }
  need(v == 0, "nonzero high digit");
}
static Wit honest_one(const Stmt &st, const Coord &q) { Wit w; w.P = st.table->at(q.z - ZMIN); w.sig = sig_of(q.bits); outputs(w, q.z, k_of(q.bits), q.w); return w; }
static std::vector<Wit> honest(const Stmt &st) { std::vector<Wit> v; for (auto &q : st.c) v.push_back(honest_one(st, q)); return v; }
static void set_bytes(Coord &q, const Wit &w) { for (int j = 0; j < 4; j++) q.bytes[j] = int((w.d[j] % 256 + 256) % 256); }

// ---- fixtures ----
static std::map<std::string, Stmt> load_fixture(const std::string &path, const std::map<i64, i64> *table) {
  std::ifstream f(path); need(bool(f), "fixture file"); std::map<std::string, Stmt> out; std::string name; size_t n;
  while (f >> name >> n) {
    Stmt st; st.table = table;
    for (size_t i = 0; i < n; i++) { Coord q; need(bool(f >> q.z >> q.bits >> q.w >> q.bytes[0] >> q.bytes[1] >> q.bytes[2] >> q.bytes[3] >> q.refC >> q.refR), "fixture row"); st.c.push_back(q); }
    out[name] = st;
  }
  need(out.count("f512") && out.count("boundary") && out["f512"].c.size() == 512, "fixture sets");
  return out;
}

// ---- report ----
static int total = 0, bad = 0;
static double since(std::chrono::steady_clock::time_point a) { return std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count(); }
static long vmhwm_kb() { std::ifstream f("/proc/self/status"); std::string l; while (std::getline(f, l)) if (l.rfind("VmHWM:", 0) == 0) return std::atol(l.c_str() + 6); return -1; }
static void out(const std::string &cls, const std::string &kind, bool accepted, bool expect, const std::string &extra = "") {
  total++; const bool ok = accepted == expect; bad += !ok;
  std::cout << "{\"case\":\"" << cls << "\",\"kind\":\"" << kind << "\",\"accepted\":" << (accepted ? "true" : "false")
            << ",\"expected_accept\":" << (expect ? "true" : "false") << ",\"as_registered\":" << (ok ? "true" : "false") << extra << "}" << std::endl;
}
struct Honest { Writer proof; size_t cols, rels; unsigned L; double ps, vs; bool ok; };
static Honest prove_honest(const std::string &name, const Stmt &st, u64 seed) {
  auto w = honest(st);
  for (size_t i = 0; i < st.c.size(); i++) {  // agree with the Python reference before proving (else STOP)
    Coord q = st.c[i]; set_bytes(q, w[i]);
    need(w[i].C == st.c[i].refC && w[i].r == st.c[i].refR && q.bytes == st.c[i].bytes, "STOP: C++ outputs differ from the Python reference");
  }
  auto c = build(st, &w); auto pub = build(st, nullptr);
  Writer a, b; public_bytes(a, c.rel); public_bytes(b, pub.rel); need(a.bytes() == b.bytes(), "witness-dependent relation");
  auto t = table_for(c); need(violated(c, t) == 0, "honest relation mismatch");
  auto run = run_for(c); Honest h; auto s = std::chrono::steady_clock::now(); h.proof = prove(run, t, false, seed); h.ps = since(s);
  s = std::chrono::steady_clock::now(); h.ok = verify(st, h.proof.data(), h.proof.size()); h.vs = since(s);
  h.cols = c.cols.size(); h.rels = c.rel.size(); h.L = 1; while ((u64(1) << h.L) < h.cols) h.L++;
  std::ostringstream e;
  e << ",\"coordinates\":" << st.c.size() << ",\"columns\":" << h.cols << ",\"relations\":" << h.rels << ",\"log_length\":" << h.L
    << ",\"padded_columns\":" << (u64(1) << h.L) << ",\"proof_bytes\":" << h.proof.size() << ",\"prove_s\":" << h.ps << ",\"verify_s\":" << h.vs;
  out("honest", name, h.ok, true, e.str());
  return h;
}
static void complete(const std::string &cls, const Stmt &st, const std::vector<Wit> &w, u64 coin) {
  auto c = build(st, &w); auto t = table_for(c); size_t v = violated(c, t);
  need(v > 0, ("hostile did not violate relation: " + cls).c_str());
  for (u64 j = 0; j < t.len; j++) need(t.at(2, j) == t.at(0, j) * t.at(1, j), "hostile product broken");
  auto pr = prove(run_for(c), t, true, coin);
  out(cls, "complete", verify(st, pr.data(), pr.size()), false, ",\"violated_relations\":" + std::to_string(v));
}
static size_t find(const Stmt &st, i64 z, unsigned bits, i64 w) {
  for (size_t i = 0; i < st.c.size(); i++) if (st.c[i].z == z && st.c[i].bits == bits && st.c[i].w == w) return i;
  throw std::runtime_error("boundary row missing");
}

static void suite(int seed, const std::string &dir) {
  const u64 s = u64(seed) * 100; u64 coin = s + 50;
  const auto table = load_table(dir + "/subtable.txt");
  auto fx = load_fixture(dir + "/fixture.txt", &table);
  const Stmt &F5 = fx["f512"], &BD = fx["boundary"];
  auto hf = prove_honest("f512", F5, s + 1);
  std::cout << "{\"note\":\"columns_per_token\",\"value\":" << hf.cols / 4 << ",\"columns_per_coordinate\":" << double(hf.cols) / 512 << "}" << std::endl;
  auto hb = prove_honest("boundary", BD, s + 2);
  // N1 wrong word P + 1 at a valid address
  { Stmt st = BD; auto w = honest(st); const size_t i = find(st, 1, 0x3f80, -1); w[i].P += 1; outputs(w[i], st.c[i].z, k_of(st.c[i].bits), st.c[i].w);
    set_bytes(st.c[i], w[i]); complete("N1-wrong-word", st, w, coin++); }
  // N2 coefficient off by one at the tie (1, 0x4b00, 1): odd C - 1
  { Stmt st = BD; auto w = honest(st); const size_t i = find(st, 1, 0x4b00, 1); need(w[i].C % 2 == 0, "tie C even"); w[i].C -= 1;
    const i128 Cw = i128(w[i].C) * st.c[i].w; const i64 y = floor_div(Cw, 4096); w[i].r = i64(Cw - i128(y) * 4096);
    i64 v = y; for (int j = 0; j < 4; j++) { const i64 b = floor_div(i128(v) + 128, 256); w[i].d[j] = v - 256 * b; v = b; }
    set_bytes(st.c[i], w[i]); complete("N2-rne-off-by-one", st, w, coin++); }
  // N3 truncation remainder: (1, 0x3f80, -1) with y = 0, r = -6
  { Stmt st = BD; auto w = honest(st); const size_t i = find(st, 1, 0x3f80, -1); need(w[i].C == 6 && w[i].r == 4090, "hand vector");
    w[i].r = -6; w[i].d = {0, 0, 0, 0}; set_bytes(st.c[i], w[i]); complete("N3-negative-remainder", st, w, coin++); }
  // N4a altered b0 byte in the statement, honest proof
  { Stmt st = F5; st.c[5].bytes[0] = (st.c[5].bytes[0] + 1) % 256; out("N4a-altered-b0", "statement", verify(st, hf.proof.data(), hf.proof.size()), false); }
  // N4b altered digit with matching public byte
  { Stmt st = BD; auto w = honest(st); const size_t i = find(st, 49236, 0x3fd6, 1); w[i].d[0] += 1; set_bytes(st.c[i], w[i]);
    complete("N4b-altered-b0-digit", st, w, coin++); }
  // N5 out-of-range digit: d0 + 256, d1 - 1 (same y, raw bytes unchanged)
  { Stmt st = BD; auto w = honest(st); const size_t i = find(st, 49236, 0x3fd6, 1); w[i].d[0] += 256; w[i].d[1] -= 1;
    need(w[i].d[0] >= 128, "N5 digit"); complete("N5-digit-out-of-range", st, w, coin++); }
  // N6a gains of two channels exchanged in the statement, honest proof
  size_t a = 0, b = 1; while (F5.c[a].bits == F5.c[b].bits) b++;
  { Stmt st = F5; std::swap(st.c[a].bits, st.c[b].bits); out("N6a-swapped-gain", "statement", verify(st, hf.proof.data(), hf.proof.size()), false); }
  // N6b witness computed with exchanged significands against the original gains
  { Stmt st = F5; auto w = honest(st); std::swap(w[a].sig, w[b].sig);
    for (size_t i : {a, b}) { outputs(w[i], st.c[i].z, k_of(st.c[i].bits), st.c[i].w); set_bytes(st.c[i], w[i]); }
    complete("N6b-swapped-gain", st, w, coin++); }
  // byte mutations of the proof
  { auto bb = hb.proof.bytes(); bb[bb.size() / 2] ^= 1; out("byte-flip", "statement", verify(BD, bb.data(), bb.size()), false); }
  out("truncated", "statement", verify(BD, hb.proof.data(), hb.proof.size() - 1), false);
  // admission refusals
  for (i64 z : {ZMIN - 1, ZMAX + 1}) {
    Stmt st = BD; st.c[0].z = z; bool refused = false;
    try { admit(st); } catch (const std::exception &) { refused = true; }
    out("admission-z" + std::to_string(z), "refused", !refused || verify(st, hb.proof.data(), hb.proof.size()), false);
  }
  // N1c: the sub-table itself carries P + 1 at that address (statement-level substitution)
  { std::map<i64, i64> t2 = table; t2[1 - ZMIN] += 1; Stmt st = BD; st.table = &t2; auto w = honest(st);
    for (size_t i = 0; i < st.c.size(); i++) set_bytes(st.c[i], w[i]);
    out("N1c-tampered-subtable", "statement", verify(st, hb.proof.data(), hb.proof.size()), false); }
  std::cout << "{\"case\":\"summary\",\"seed\":" << seed << ",\"checks\":" << total << ",\"not_as_registered\":" << bad << ",\"vmhwm_kb\":" << vmhwm_kb() << "}" << std::endl;
}

int main(int argc, char **argv) {
  try {
    need(argc == 4 && std::string(argv[1]) == "suite", "usage: q24_handoff.bin suite <seed> <data dir with fixture.txt, subtable.txt>");
    suite(std::stoi(argv[2]), argv[3]);
    return bad == 0 ? 0 : 1;
  } catch (const std::exception &e) { std::cerr << "error: " << e.what() << std::endl; return 2; }
}
