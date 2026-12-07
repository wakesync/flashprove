// SPDX-License-Identifier: Apache-2.0
// Research-only (Issue #255): one CPU committed-product verifier relation for public top-k expert
// IDs and integer routing weights, selected by a verifier-side profile NAME (inkling, deepseek, glm);
// no profile constant is read from the fixture. Wiring is specialized to the claimed public IDs:
// indexed score/bias wires are direct references to the public input cells, no one-hot gather.
//   test.bin valid   <fixture.txt>                   admission, prover, candidate table, proof, verify
//   test.bin control <control.txt> <baseline.txt>    admission; ordinary valid proof of the baseline
//                                                    verified against the control statement; and the
//                                                    candidate table built for the wrong claim
// One JSON line on stdout. The prover computes its own ordering and weights (C++ sort, integer
// division); it never reads the reference's expected outputs (the runner compares them).
#include <algorithm>
#include <chrono>
#include <cstdio>
#include <fstream>
#include <map>
#include <sstream>
#include <string>
#include <sys/resource.h>
#include "engine/engine_cpu.h"
#include "toy/toy_coins.h"
#include "product.h"
using namespace blk;
typedef __int128 i128;

struct Profile { const char *name; u64 tag; int E, k; i64 a, b; int q, half; i64 M; };
// Registered profiles (E,k,a,b,q,half,score_max). The verifier selects one by name.
static const Profile PROFILES[] = {{"inkling", 1, 128, 8, 8, 1, 13, 1, 65536},
                                   {"deepseek", 2, 384, 6, 3, 2, 12, 0, 65535},
                                   {"glm", 3, 288, 8, 5, 2, 12, 0, 65535}};
constexpr u64 PROFILE_VERSION = 1;
constexpr i64 BOFF = 32768, BMIN = -32768, BMAX = 32767;

static void die(const char *s) { std::fprintf(stderr, "FAIL: %s\n", s); std::exit(2); }
static const Profile *profile_by_name(const std::string &n) { for (auto &p : PROFILES) if (n == p.name) return &p; return nullptr; }
static i64 Cof(const Profile &p) { return ((i64(1) << p.q) * p.a) / p.b; }
static F fi(i64 x) { return x >= 0 ? F{u64(x)} : F{P - u64(-x)}; }
static int bitlen(i128 x) { int n = 0; while (x > 0) { n++; x >>= 1; } return n; }

struct Pub { std::string profile, kind, cas, baseline; std::vector<i64> s, bias, ids, w; bool parse_ok = true; };
static Pub load(const char *path) {
  std::ifstream f(path); if (!f) die("open fixture");
  Pub z; std::string line;
  while (std::getline(f, line)) {
    std::istringstream is(line); std::string key; is >> key;
    auto ints = [&](std::vector<i64> &v) { std::string t; while (is >> t) { char *e; long long x = std::strtoll(t.c_str(), &e, 10); if (*e) z.parse_ok = false; v.push_back(x); } };
    if (key == "profile") is >> z.profile; else if (key == "kind") is >> z.kind; else if (key == "case") is >> z.cas;
    else if (key == "baseline") is >> z.baseline; else if (key == "s") ints(z.s); else if (key == "bias") ints(z.bias);
    else if (key == "ids") ints(z.ids); else if (key == "w") ints(z.w); else z.parse_ok = false;
  }
  return z;
}
// Public admission (statement side): exact lengths, integers, ranges, distinct IDs, weights in [0,C].
static const char *admit(const Profile &p, const Pub &z) {
  if (!z.parse_ok) return "non-integer or unknown field";
  if (int(z.s.size()) != p.E || int(z.bias.size()) != p.E || int(z.ids.size()) != p.k || int(z.w.size()) != p.k) return "array length";
  if ((((i64(1) << p.q) * p.a) % p.b) != 0) return "C not integral";
  for (auto x : z.s) if (x < 0 || x > p.M) return "score out of [0,M]";
  for (auto x : z.bias) if (x < BMIN || x > BMAX) return "bias out of [-32768,32767]";
  std::vector<int> seen(p.E, 0);
  for (auto i : z.ids) { if (i < 0 || i >= p.E) return "id out of [0,E)"; if (seen[i]++) return "duplicate id"; }
  for (auto x : z.w) if (x < 0 || x > Cof(p)) return "weight out of [0,C]";
  return nullptr;
}

// Registered integer bounds, all derived from admission + relation structure.
struct Bounds { i128 U; int wK, wS, wR; std::vector<std::pair<std::string, bool>> checks; bool ok = true; std::string json; };
static Bounds bounds(const Profile &p) {
  Bounds b; const i128 E = p.E, k = p.k, M = p.M, a = p.a, bb = p.b, C = Cof(p), Q = i128(1) << p.q, half = p.half, PP = P;
  b.U = E * (M + 65535) + E - 1; b.wK = bitlen(b.U); b.wS = bitlen(k * M - 1); b.wR = bitlen(2 * bb * k * M - 1);
  const i128 tK = (i128(1) << b.wK), tS = (i128(1) << b.wS), tR = (i128(1) << b.wR);
  auto add = [&](const std::string &n, bool ok) { b.checks.push_back({n, ok}); b.ok = b.ok && ok; };
  // Each equality: sum of absolute term magnitudes (including the bit-reconstruction side) < p.
  add("key: |K| <= U, keys in [0,U]", E * (M + BMAX + BOFF) + E - 1 <= b.U && E * (0 + BMIN + BOFF) >= 0);
  add("order/threshold row: 2*(E*M + E*32768) + E + 1 + (2^wK - 1) < p", 2 * (E * M + E * 32768) + E + 1 + (tK - 1) < PP);
  add("order/threshold: strict difference minus one in [-U-1, U-1] fits width bit_length(U)", b.U - 1 < tK);
  add("order/threshold: negative lift -U-1..-1 does not land in [0, 2^wK) after reduction", PP - (b.U + 1) >= tK);
  add("mass row: k*M + 1 + (2^wS - 1) < p", k * M + 1 + (tS - 1) < PP);
  add("mass: S-1 in [-1, k*M-1] fits width bit_length(k*M-1)", k * M - 1 < tS);
  add("mass: negative lift -1 does not land", PP - 1 >= tS);
  add("division product: 0 <= 2*D*w <= 2*b*k*M*C < p", 2 * bb * k * M * C < PP);
  add("division row: 2*b*k*M*C + (2^wR - 1) + 2*2^q*a*M + half*b*k*M < p", 2 * bb * k * M * C + (tR - 1) + 2 * Q * a * M + half * bb * k * M < PP);
  add("division b-wire row: 2*D <= 2*b*k*M < p", 2 * bb * k * M < PP);
  add("remainder/slack width bit_length(2*b*k*M-1) holds r, slack <= 2D-1", 2 * bb * k * M - 1 < tR);
  add("slack row: 2*b*k*M + 1 + 2*(2^wR - 1) < p", 2 * bb * k * M + 1 + 2 * (tR - 1) < PP);
  add("remainder: negative lift >= -(2*b*k*M*C) does not land", PP - 2 * bb * k * M * C >= tR);
  add("slack: negative lift >= -(2^wR) does not land", PP - tR >= tR);
  char buf[512];
  std::snprintf(buf, sizeof buf, "{\"U\":%llu,\"width_order\":%d,\"width_mass\":%d,\"width_remainder_slack\":%d,\"C\":%lld,\"max_2Dw\":%llu,\"max_rhs\":%llu}",
                (unsigned long long)b.U, b.wK, b.wS, b.wR, (long long)Cof(p), (unsigned long long)(2 * bb * k * M * C), (unsigned long long)(2 * Q * a * M + half * bb * k * M));
  b.json = buf;
  return b;
}

// Relations (verifier) and cells (prover/candidate) on one layout. The layout and every relation
// depend only on the verifier-selected profile and the public statement (s, bias, ids, w); cell
// VALUES are the candidate's (masked to width when a decomposition does not fit).
struct Built {
  std::vector<std::array<F, 3>> cols; std::vector<TkRelation> rel; bool masked = false;
  std::map<std::string, size_t> parts;
};
static Built build(const Profile &p, const Bounds &bd, const Pub &z) {
  Built b; std::string part;
  const int E = p.E, k = p.k;
  auto col = [&](i64 x, i64 y) { b.cols.push_back({fi(x), fi(y), fi(x) * fi(y)}); b.parts[part]++; return u64(b.cols.size() - 1); };
  auto rel = [&](std::vector<AffineTerm> t, i64 target) { b.rel.push_back({std::move(t), fi(target)}); };
  auto bits = [&](i64 n, int width, std::vector<AffineTerm> &terms, i64 coef) {
    if (n < 0 || n >= (i64(1) << width)) { b.masked = true; n &= (i64(1) << width) - 1; }
    std::vector<u64> out;
    for (int i = 0; i < width; i++) {
      i64 x = (n >> i) & 1; u64 c = col(x, x);
      rel({{0, c, F{1}}, {1, c, fi(-1)}}, 0); rel({{2, c, F{1}}, {0, c, fi(-1)}}, 0);
      terms.push_back({0, c, fi(coef * (i64(1) << i))}); out.push_back(c);
    }
    return out;
  };
  // profile tag: [tag, version, tag*version], both bound to the verifier's profile constants
  part = "profile_tag";
  u64 tg = col(i64(p.tag), i64(PROFILE_VERSION));
  rel({{0, tg, F{1}}}, i64(p.tag)); rel({{1, tg, F{1}}}, i64(PROFILE_VERSION));
  // input bindings: (s_i, bias_i), both public
  part = "input_binding";
  std::vector<u64> sb(E);
  for (int i = 0; i < E; i++) { sb[i] = col(z.s[i], z.bias[i]); rel({{0, sb[i], F{1}}}, z.s[i]); rel({{1, sb[i], F{1}}}, z.bias[i]); }
  auto Kval = [&](int i) { return i64(E) * (z.s[i] + z.bias[i] + BOFF) + (E - 1 - i); };
  auto Kconst = [&](int i) { return i64(E) * BOFF + (E - 1 - i); };
  // K_x - K_y - 1 = bits, wired directly to the public input cells of x and y.
  auto diff = [&](int x, int y) {
    std::vector<AffineTerm> r = {{0, sb[x], fi(E)}, {1, sb[x], fi(E)}, {0, sb[y], fi(-E)}, {1, sb[y], fi(-E)}};
    bits(Kval(x) - Kval(y) - 1, bd.wK, r, -1); rel(r, -(Kconst(x) - Kconst(y)) + 1);
  };
  part = "order_bits";
  for (int m = 0; m + 1 < k; m++) diff(int(z.ids[m]), int(z.ids[m + 1]));
  part = "threshold_bits";
  std::vector<int> sel(E, 0); for (auto i : z.ids) sel[i] = 1;
  for (int i = 0; i < E; i++) if (!sel[i]) diff(int(z.ids[k - 1]), i);
  // positive selected mass: S - 1 = bits, S = sum of the selected ORIGINAL score cells
  part = "positive_mass_bits";
  i64 S = 0; for (auto i : z.ids) S += z.s[i];
  { std::vector<AffineTerm> r; for (auto i : z.ids) r.push_back({0, sb[i], F{1}}); bits(S - 1, bd.wS, r, -1); rel(r, 1); }
  // division: column (w_m, 2D) with D = b*S; (2D)*w + r = 2N + half*D; 0 <= r; 2D - 1 - r >= 0
  const i64 D = p.b * S;
  for (int m = 0; m < k; m++) {
    const i64 sm = z.s[z.ids[m]], N = (i64(1) << p.q) * p.a * sm, r = 2 * N + p.half * D - 2 * D * z.w[m];
    part = "division_products";
    u64 dv = col(z.w[m], 2 * D);
    rel({{0, dv, F{1}}}, z.w[m]);  // output binding: public weight on the a-wire
    { std::vector<AffineTerm> t = {{1, dv, F{1}}}; for (auto i : z.ids) t.push_back({0, sb[i], fi(-2 * p.b)}); rel(t, 0); }
    std::vector<AffineTerm> t = {{2, dv, F{1}}, {0, sb[z.ids[m]], fi(-2 * (i64(1) << p.q) * p.a)}};
    for (auto i : z.ids) t.push_back({0, sb[i], fi(-p.half * p.b)});
    part = "remainder_bits"; auto rb = bits(r, bd.wR, t, 1); rel(t, 0);
    std::vector<AffineTerm> u; for (auto i : z.ids) u.push_back({0, sb[i], fi(2 * p.b)});
    for (size_t j = 0; j < rb.size(); j++) u.push_back({0, rb[j], fi(-(i64(1) << j))});
    part = "slack_bits"; bits(2 * D - 1 - r, bd.wR, u, -1); rel(u, 1);
  }
  return b;
}

static E eval(const TkRelation &a, const Table &t) { E x = E::zero(); for (auto z : a.terms) x += E::from(z.coefficient) * t.at(z.row, z.column); return x; }
static size_t violated(const std::vector<TkRelation> &rel, const Table &t) { size_t n = 0; for (auto &a : rel) if (!(eval(a, t) == E::from(a.target))) n++; return n; }
static size_t products_bad(const Table &t) { size_t n = 0; for (size_t i = 0; i < t.len; i++) if (!(t.at(2, i) == t.at(0, i) * t.at(1, i))) n++; return n; }
static unsigned logn(size_t n) { unsigned L = 1; while ((u64(1) << L) < n) L++; return L; }
static Table table_of(const Built &b, unsigned L) {
  Table tab(1, 3, u64(1) << L);
  for (size_t c = 0; c < b.cols.size(); c++) for (int r = 0; r < 3; r++) tab.set(r, c, E::from(b.cols[c][r]));
  return tab;
}
static Setting research_setting() { Setting set = setting_goldilocks(); set.hash_block_bytes = HASH_BLOCK_BYTES; set.target = 10; set.set_work(ErrorKind::QUERY, Scope::REQUEST, 6); return set; }
static TkRun sized(const Profile &p, const std::vector<TkRelation> &rel, unsigned L) { return tk_size(research_setting(), L, L + 1, L + 1, {{1, 1, L, L}, {0, 0, L, L}}, rel, p.tag, PROFILE_VERSION); }
static Writer prove(const TkRun &run, const Table &t) {
  EngineCpu engine; ToyCoins coins(100); Writer proof; Binder b(TOPK_LABEL, run.product.plan); auto in = tk_bind(b, run);
  ProverRounds ch(b, random_digest(coins), proof, [&](const ChainPrefix &p, unsigned bits) { return engine.search_nonce(p, bits); });
  ProverContext pr(in.product.codes, ch, engine, coins); FoldMask mask;
  auto g = toy_prove_preamble(pr, in.product, t, mask); auto oracle = pr.st.group(g).members[0];
  for (const auto &a : ch.get(in.relations)) pr.st.add_row(g, tk_row(oracle, a));
  iopp_prove(pr, g, in.product.stages, in.product.choice, std::move(mask)); ch.finish(); pr.st.require_all_tested(); return proof;
}
static double secs(std::chrono::steady_clock::time_point a) { return std::chrono::duration<double>(std::chrono::steady_clock::now() - a).count(); }
static long rss_kb() { rusage u; getrusage(RUSAGE_SELF, &u); return u.ru_maxrss; }

// Honest prover: its own ordering (sort on corrected score desc, id asc) and integer weights.
static bool prover_outputs(const Profile &p, const Pub &z, std::vector<i64> &ids, std::vector<i64> &w) {
  std::vector<int> o(p.E); for (int i = 0; i < p.E; i++) o[i] = i;
  std::stable_sort(o.begin(), o.end(), [&](int x, int y) { i64 a = z.s[x] + z.bias[x], b = z.s[y] + z.bias[y]; return a != b ? a > b : x < y; });
  ids.assign(o.begin(), o.begin() + p.k); i64 S = 0; for (auto i : ids) S += z.s[i];
  if (S <= 0) return false;
  w.clear(); const i64 D = p.b * S;
  for (auto i : ids) { i64 N = (i64(1) << p.q) * p.a * z.s[i]; w.push_back((2 * N + p.half * D) / (2 * D)); }
  return true;
}
static std::string vec(const std::vector<i64> &v) { std::string s = "["; for (size_t i = 0; i < v.size(); i++) s += (i ? "," : "") + std::to_string(v[i]); return s + "]"; }
static std::string parts_json(const Built &b) {
  std::string s = "{"; bool first = true;
  for (const char *n : {"profile_tag", "input_binding", "order_bits", "threshold_bits", "positive_mass_bits", "division_products", "remainder_bits", "slack_bits"}) {
    auto it = b.parts.find(n); s += (first ? "" : ",") + std::string("\"") + n + "\":" + std::to_string(it == b.parts.end() ? 0 : it->second); first = false;
  }
  for (auto &kv : b.parts) { bool known = false; for (const char *n : {"profile_tag", "input_binding", "order_bits", "threshold_bits", "positive_mass_bits", "division_products", "remainder_bits", "slack_bits"}) known |= kv.first == n; if (!known) s += ",\"" + kv.first + "\":" + std::to_string(kv.second); }
  return s + ",\"output_binding_dedicated\":0}";
}

int main(int argc, char **argv) {
  if (argc < 3) die("usage");
  const std::string mode = argv[1];
  Pub z = load(argv[2]);
  const Profile *pp = profile_by_name(z.profile);
  if (!pp) { std::printf("{\"mode\":\"%s\",\"accept\":false,\"refused_at\":\"admission\",\"reason\":\"unknown profile\"}\n", mode.c_str()); return 1; }
  const Profile &p = *pp; const Bounds bd = bounds(p);
  if (!bd.ok) { std::printf("{\"mode\":\"%s\",\"profile\":\"%s\",\"bounds_ok\":false}\n", mode.c_str(), p.name); return 3; }
  const char *why = admit(p, z);

  if (mode == "valid") {
    if (why) { std::printf("{\"mode\":\"valid\",\"profile\":\"%s\",\"case\":\"%s\",\"accept\":false,\"refused_at\":\"admission\",\"reason\":\"%s\"}\n", p.name, z.cas.c_str(), why); return 1; }
    auto t0 = std::chrono::steady_clock::now();
    std::vector<i64> ids, w; const bool pok = prover_outputs(p, z, ids, w);
    const bool prover_matches_statement = pok && ids == z.ids && w == z.w;
    Pub mine = z; mine.ids = ids; mine.w = w;
    Built pb = build(p, bd, mine);            // prover's table, from its own outputs
    Built vb = build(p, bd, z);               // verifier's statement, from the public fixture
    const unsigned L = logn(pb.cols.size()); Table tab = table_of(pb, L);
    const size_t pbad = products_bad(tab), viol = violated(vb.rel, tab);
    auto prun = sized(p, pb.rel, L); auto vrun = sized(p, vb.rel, logn(vb.cols.size()));
    const double build_s = secs(t0);
    auto tp = std::chrono::steady_clock::now(); auto proof = prove(prun, tab); const double prove_s = secs(tp);
    auto tv = std::chrono::steady_clock::now(); const char *vwhy = nullptr; const bool ok = tk_verify(vrun, proof.data(), proof.size(), &vwhy); const double verify_s = secs(tv);
    size_t terms = 0; for (auto &a : vb.rel) terms += a.terms.size();
    std::printf("{\"mode\":\"valid\",\"profile\":\"%s\",\"case\":\"%s\",\"admitted\":true,\"accept\":%s,\"verify_reason\":\"%s\",\"prover_ids\":%s,\"prover_w\":%s,"
                "\"prover_matches_statement\":%s,\"masked\":%s,\"candidate_products_bad\":%zu,\"candidate_relations_violated\":%zu,"
                "\"columns_allocated\":%zu,\"columns_by_purpose\":%s,\"padded_table_length\":%llu,\"log_length\":%u,\"relations\":%zu,\"relation_terms\":%zu,"
                "\"bounds\":%s,\"proof_bytes\":%zu,\"build_s\":%.3f,\"prove_s\":%.3f,\"verify_s\":%.3f,\"peak_rss_kb\":%ld}\n",
                p.name, z.cas.c_str(), ok ? "true" : "false", vwhy ? vwhy : "", vec(ids).c_str(), vec(w).c_str(), prover_matches_statement ? "true" : "false",
                pb.masked ? "true" : "false", pbad, viol, vb.cols.size(), parts_json(vb).c_str(), (unsigned long long)(u64(1) << L), L, vb.rel.size(), terms,
                bd.json.c_str(), proof.size(), build_s, prove_s, verify_s, rss_kb());
    return ok && prover_matches_statement && !pb.masked && pbad == 0 && viol == 0 ? 0 : 1;
  }
  if (mode == "control") {
    if (argc != 4) die("control needs <control> <baseline>");
    Pub base = load(argv[3]);
    if (base.profile != z.profile) die("baseline profile differs");
    if (const char *bw = admit(p, base)) die(bw);
    // prover's own answer for the control's public inputs (it must disagree with the claim)
    std::vector<i64> cids, cw; const bool cok = prover_outputs(p, z, cids, cw);
    const bool claim_differs = !cok || cids != z.ids || cw != z.w;
    // ordinary valid proof from the named baseline (prover's own outputs)
    std::vector<i64> bids, bw2; if (!prover_outputs(p, base, bids, bw2) || bids != base.ids || bw2 != base.w) die("baseline prover mismatch");
    Built bb = build(p, bd, base); const unsigned L = logn(bb.cols.size()); Table btab = table_of(bb, L);
    if (products_bad(btab) || violated(bb.rel, btab) || bb.masked) die("baseline table invalid");
    auto proof = prove(sized(p, bb.rel, L), btab);
    const bool base_ok = tk_verify(sized(p, bb.rel, L), proof.data(), proof.size());
    // verifier on the changed public statement (same admission/verification path)
    bool accepted = false; const char *vwhy = "";
    Built cb = build(p, bd, z);  // statement + candidate table for the wrong claim (masked to width)
    if (!why) { const char *w2 = nullptr; accepted = tk_verify(sized(p, cb.rel, logn(cb.cols.size())), proof.data(), proof.size(), &w2); vwhy = w2 ? w2 : ""; }
    Table ctab = table_of(cb, logn(cb.cols.size()));
    const size_t cpbad = products_bad(ctab), cviol = violated(cb.rel, ctab);
    std::printf("{\"mode\":\"control\",\"profile\":\"%s\",\"case\":\"%s\",\"baseline\":\"%s\",\"admitted\":%s,\"admission_reason\":\"%s\",\"baseline_proof_accepted\":%s,"
                "\"accept\":%s,\"verify_reason\":\"%s\",\"prover_refuses_or_differs\":%s,\"prover_S_positive\":%s,\"wrong_claim_masked\":%s,"
                "\"wrong_claim_products_bad\":%zu,\"wrong_claim_relations_violated\":%zu,\"columns_allocated\":%zu,\"peak_rss_kb\":%ld}\n",
                p.name, z.cas.c_str(), base.cas.c_str(), why ? "false" : "true", why ? why : "", base_ok ? "true" : "false", accepted ? "true" : "false", vwhy,
                claim_differs ? "true" : "false", cok ? "true" : "false", cb.masked ? "true" : "false", cpbad, cviol, cb.cols.size(), rss_kb());
    return (!accepted && base_ok && claim_differs && (cviol > 0 || cpbad > 0)) ? 0 : 1;
  }
  die("unknown mode");
}
