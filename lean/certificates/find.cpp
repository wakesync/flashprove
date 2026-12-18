// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// Finds certificates of distance for KL.DistCk. Nothing rests on it. find ladder.txt OUT THREADS [line ..]
#include <bits/stdc++.h>
using namespace std; typedef long long I; typedef double D; typedef unsigned __int128 U;
FILE* fresh(string name) { FILE* f = fopen(name.c_str(), "wx"); if (!f) { perror(name.c_str()); exit(2); } return f; }  // writes over nothing
const int K = 44; const D LN2 = log(2.), TGT = 146, INF = 1e30;
D lc(D n, D k) { int g; return (lgamma_r(n + 1, &g) - lgamma_r(k + 1, &g) - lgamma_r(n - k + 1, &g)) / LN2; }
D linv(I n, I k) {
  if (k <= 64) { long double c = 0; for (int j = 0; j < k; j++) c += log2l((long double)(n - j) / (j + 1)); return -c; }
  if (k >= n) return log2(n + 1.) + .01;
  I a = 1ll << (63 - __builtin_clzll(k)) / 2, r = (a + k / a) / 2 + 1; if (k > r * r) r = k;
  return log2(3. * r) + k * log2((D)k / n) + (n - k) * log1p(-(D)k / n) / LN2; }
string str(U x) { string s; do s += char('0' + int(x % 10)); while (x /= 10); reverse(s.begin(), s.end()); return s; }
string fl(D x) { D e = floor(x); return str((U(I(4294967296 + e - 64)) << 64) + (U(I((exp2(x - e) - 1) * (1 << 30)) + 1) << 34)); }
string big(D x) { if (x < 60) return to_string(I(exp2(max(x, 0.))) + 2); return to_string(I(exp2(x - floor(x) + 40)) + 1) + "<<" + to_string(int(floor(x)) - 40); }
struct Pair { I T, tm; int first; }; vector<Pair> PR; vector<I> TH, EU; vector<D> ETA, LE, LY, LZ; vector<array<int, 4>> TR; vector<array<I, 3>> TP; int NE, NY, NZ;
D base(int r, int n, D u, D td, D tm, int f) { D b = max(1., u + td); if (n + 1 < 14 + r) return b;
  return min(b, (1 + 1e-9) * max(u + td * tm + 1. / 4096, f ? 0 : pow(tm, (n - 13. - r) / (r + 2)) * (u + td * tm + exp2(lc(n, n / 2) - n)))); }
D tailOf(int n, D x) { int J = max(0, int(2 * x) - n - 1); D R = 2; for (int L = n + J; L > n; L--) R = 1 + x * R / (L + 1); int g; return exp((n + 1) * log(x) - lgamma_r(n + 2, &g)) * R; }
struct Tabs { int k; vector<D> v, B; vector<float> lp;
  D P(int p, int e, D y) { D s = 0, *w = &v[(p * NE + e) * K]; for (int n = K; n--;) s = (s + w[n]) * y; D x = y * 65536 / PR[p].tm; return x > 600 ? INF : log1p(s + B[p * NE + e] * tailOf(K, x)) / LN2; }
  void one(int p) { int r = k - 1; D td = PR[p].T / exp2(48), tm = PR[p].tm / 65536.; vector<D> tl(NY), y(NY);
    for (int j = 0; j < NY; j++) y[j] = exp2(LY[j]), tl[j] = y[j] / tm > 600 ? INF : tailOf(K, y[j] / tm);
    for (int e = 0; e < NE; e++) { D u = ETA[e], f = 1, *w = &v[(p * NE + e) * K];
      for (int n = 1; n <= K; n++) { f *= n; D X[K + 1] = {}, Z[K + 1] = {}, Dd[K + 1], lo[K + 1], ee = exp2(-n), c = exp2(lc(n, n / 2) - n) * (1 + 1e-12);
        auto st = [&](D a0, D a1, D kk, D x, D a, D x0) { return max(a0 * x + (1 - a0) * u * a + max(1 - a0 - kk, 0.) * td * x0, a1 * x + (1 - a1) * u * a + max(1 - a1 - kk, 0.) * td * x0); };
        for (int m = 1; m <= n; m++) X[m] = pow(tm, -m), lo[m] = min(exp2(-m), c);
        for (int i = 0; i < r; i++) for (int m = n; m; m--) { if (n < 5) Z[m] = st(ee, lo[m], n * ee, Z[m], X[m], Z[m - 1]); X[m] = st(ee, lo[m], n * ee, X[m], X[m], X[m - 1]); }
        for (int m = n; m; m--) Dd[m] = st(ee, lo[m], n * ee, (1 - u) * X[m], 0, X[m - 1]), Z[m] = n < 5 ? Z[m] : X[m];
        for (int i = 0; i < 2; i++) for (int m = n; m; m--) Z[m] = st(0, m < n ? lo[m] : 0, 0, (1 - u) * Z[m], 0, Z[m - 1]);
        D G = 0; for (int m = PR[p].first ? n : 1; m <= n; m++) G = max(G, u * u * X[m] + 2 * u * Dd[m] + Z[m] + (n == 4) * 3 * pow(.375, k) * exp2(m - 4) * pow(td, m - 1) / tm);
        w[n - 1] = G / f * (1 + 1e-9) + exp2(n < 5 ? -300 : -316); }
      D b = B[p * NE + e] = pow(base(r, K, u, td, tm, PR[p].first), r + 2);
      for (int j = 0; j < NY; j++) { D s = 0; for (int n = K; n--;) s = (s + w[n]) * y[j]; lp[size_t(p * NE + e) * NY + j] = tl[j] >= INF ? INF : log1p(s + b * tl[j]) / LN2; } } }
}; Tabs* TB[12];
template <class F> void par(int n, int th, F f) { atomic<int> i = 0; vector<thread> t; for (int j = 0; j < th; j++) t.emplace_back([&] { for (int x; (x = i++) < n;) f(x); }); for (auto& x : t) x.join(); }
template <class F> int low(int a, int b, F f) { while (a < b) { int m = a + (b - a) / 2; if (f(m) <= f(m + 1)) b = m; else a = m + 1; } return a; }  // of a convex f
struct Run { I a, b; int e, e2, z; I Y, Y2; };
struct De { int ty, r0, r1, p, th; D V, lks, lku; I ks, ku; vector<Run> runs; };
struct Ce { int o, t, d[3]; I lam; D v; };
struct Box { I s0, s1, u0, u1, cap; string T; vector<De> ds; vector<Ce> cs; };
const int PM[6][3] = {{0, 1, 2}, {0, 2, 1}, {1, 0, 2}, {1, 2, 0}, {2, 0, 1}, {2, 1, 0}};
struct Row { I S, A, d, v; int sides, ty[3], nt = 0; struct Ty { int k, who; I c, M, B, N; vector<I> a, b; vector<D> E, la, lb; vector<float> ma, mb; vector<short> sh, shs[3]; } T[3]; vector<Box> bs; I total = 0;
  void init(I* k, I* c) { vector<I> P = {1ll << 46}; I q = 65536 / A, r = 65536 % A, kap = U((q + 1) * (q + 1)) * (U(1) << 32) / (65535 - q) + 1; vector<D> rh = {D(max((q + 1) << 32, kap) + 1)};
    for (int h = 1; h <= 128; h++) { I n = P.size(); vector<I> C(n + 1), Q(n + A - 1); for (I i = 0; i < n; i++) C[i + 1] = C[i] + P[i]; auto w = [&](I m, I v) { return C[min(v + 1, n)] - C[min(max(v + 1 - m, 0ll), n)]; };
      U s = 0; for (I v = 0; v < n + A - 1; v++) Q[v] = (q * w(A, v) + w(r, v)) / 65536 + 1, s += U(Q[v]) * Q[v]; P = Q; rh.push_back(max(I(s >> 44), kap) + 1); }
    for (int j = 0; j < 3; j++) { int t = 0; while (t < nt && (T[t].k != k[j] || T[t].c != c[j])) t++; ty[j] = t; if (t < nt) continue; nt++;
      Ty& y = T[t]; y.k = k[j]; y.c = c[j]; y.who = j; y.M = S >> y.k; y.B = (y.M * (y.k + 1) + y.c - 1) / y.c; y.N = y.B * y.c; I end = min(y.N, (y.k + 1) * d);
      for (I n = 0; n <= end;) { I w = max(1., min(n * .011, (y.N - n) * .05)); y.a.push_back(n); y.b.push_back(min(end, n + w - 1)); y.la.push_back(linv(y.N, n)); y.lb.push_back(linv(y.N, y.b.back())); n += w; }
      int nr = y.a.size(), J = min(y.c, 255ll); y.E.resize(TH.size() * NZ); y.ma.resize(TH.size() * nr); y.mb = y.ma; vector<D> bin(NZ * 256);
      for (int z = 0; z < NZ; z++) for (int j = 1; j <= J; j++) bin[z * 256 + j] = exp2(lc(y.c, j) + j * LZ[z] - y.c * log1p(exp2(LZ[z])) / LN2);
      for (int t = 0; t < TH.size(); t++) { D h[129]; for (int i = 0; i <= 128; i++) { D mu = max(rh[i], (D)TH[t]); h[i] = pow(mu / exp2(48), v) * max(mu - kap, (D)TH[t]) / (mu - kap); }
        for (int z = 0; z < NZ; z++) { D sc = y.c * log1p(exp2(LZ[z])), q = h[128] * -expm1(-sc); for (int j = 1; j <= J; j++) q += (h[j / 2] - h[128]) * bin[z * 256 + j];
          D lq = log(q + exp2((J + 1) * max(LZ[z], .05) - 48 * v + 8 - sc / LN2)) + sc; y.E[t * NZ + z] = (y.B * (lq > 30 ? lq + exp(-lq) : log1p(exp(lq))) * (1 + 1e-10) + min(0., lq + log(y.B))) / LN2 + 1e-3; }
        for (int i = 1; i < nr; i++) { D m = (y.a[i] + y.b[i]) / 2., best = INF; int z = 0; for (int x = 0; x < NZ; x++) if (D v = y.E[t * NZ + x] - m * LZ[x]; v < best) best = v, z = x;
          y.ma[t * nr + i] = y.E[t * NZ + z] - y.a[i] * LZ[z] + y.la[i]; y.mb[t * nr + i] = y.E[t * NZ + z] - y.b[i] * LZ[z] + y.lb[i]; } }
      for (int g = 0; g < 3; g++) { y.shs[g].resize(nr * NE); for (int i = 0; i < nr; i++) for (int e = 0; e < NE; e++) y.shs[g][i * NE + e] = up(y, e, y.b[i], 4 >> g); } } }
  int up(Ty& y, int e, I b, int st) { int x = e; while (x > 5 && (NE - 1 - x) % st || U((1ll << 48) - EU[e]) * b + U(EU[e]) * y.N > U(EU[x]) * y.N) x++; return x; }
  // One box.
  I s0, s1, u0, u1, cap; D tgt; bool small, point; int nc, most, grade; I cs[5], cu[5]; Box* bx;
  struct Pre { int nr; vector<D> h0, h1, g0, g1; vector<float> c0, xs, xu, ga, gb, w; map<pair<int, int>, vector<float>> memo; } pre[3];
  void side(Ty& y, I a, I b, vector<D>& c, vector<D>& x) { Tabs& t = *TB[y.k]; c.resize(PR.size() * NE); x = c;
    for (int i = 0; i < c.size(); i++) if (a == b && a <= 12) { D f[14] = {1}; for (int n = 0; n < a; n++) { D s = 0; for (int j = 0; j <= n; j++) s += (j + 1) * t.v[i * K + j] * f[n - j]; f[n + 1] = y.M * s / (n + 1) + exp2(-318); } c[i] = log2(f[a]); x[i] = y.k; }
      else { float* l = &t.lp[size_t(i) * NY]; D m = (a + b) / 2. / y.M; int j = low(0, NY - 1, [&](int j) { return l[j] - m * LY[j]; }); c[i] = y.M * D(l[j]); x[i] = y.k - LY[j]; } }
  void prepare(int t) { Ty& y = T[t]; Pre& q = pre[t]; q.memo.clear(); y.sh = y.shs[grade]; int nr = q.nr = upper_bound(y.a.begin(), y.a.end(), min(y.N, (y.k + 1) * cap)) - y.a.begin(); side(y, s0, s1, q.h0, q.h1); side(y, u0, u1, q.g0, q.g1);
    for (auto v : {&q.c0, &q.xs, &q.xu, &q.ga, &q.gb}) v->resize(PR.size() * nr); D hv[200], gv[200];
    for (int p = 0; p < PR.size(); p++) { for (int e = 0; e < NE; e++) hv[e] = q.h0[p * NE + e] + q.h1[p * NE + e] * (s0 + s1) / 2, gv[e] = q.g0[p * NE + e] + q.g1[p * NE + e] * (u0 + u1) / 2;
      for (int i = 0, e = 0; i < nr; i++) { if (i) { D m = (y.a[i] + y.b[i]) / 2., best = INF; short* sh = &y.sh[i * NE]; for (int x = max(1, e - 12), hi = i < 40 ? NE : min(NE, e + 16); x < hi; x++) if (x <= 5 || (NE - 1 - x) % (4 >> grade) == 0) if (D v = hv[x] + gv[sh[x]] - m * LE[x]; v < best) best = v, e = x; }
        int f = y.sh[i * NE + e], o = p * nr + i; q.c0[o] = q.h0[p * NE + e] + q.g0[p * NE + f]; q.xs[o] = q.h1[p * NE + e]; q.xu[o] = q.g1[p * NE + f]; q.ga[o] = i ? -y.a[i] * LE[e] : 0; q.gb[o] = i ? -y.b[i] * LE[e] : 0; } }
    q.w.resize(size_t(PR.size()) * nc * nr); for (int p = 0; p < PR.size(); p++) for (int c = 0; c < nc; c++) for (int i = 0; i < nr; i++) q.w[(size_t(p) * nc + c) * nr + i] = D(q.c0[p * nr + i]) + D(q.xs[p * nr + i]) * cs[c] + D(q.xu[p * nr + i]) * cu[c]; }
  static inline vector<pair<int, int>> CO; static inline vector<array<int, 3>> CI;
  vector<float>& rmax(int t, int a, int b) { Pre& q = pre[t]; auto& m = q.memo[{a, b}]; if (m.size()) return m; m.resize(CO.size() * nc); int nr = q.nr, all = T[t].a.size(); static thread_local float g[4096];
    for (int j = 0; j < CO.size(); j++) { auto [p, th] = CO[j]; float *ma = &T[t].ma[th * all], *mb = &T[t].mb[th * all], *ga = &q.ga[p * nr], *gb = &q.gb[p * nr];
      for (int i = a; i <= b; i++) g[i] = max(ma[i] + ga[i], mb[i] + gb[i]);
      for (int c = 0; c < nc; c++) { float x = -INF, *w = &q.w[(size_t(p) * nc + c) * nr]; for (int i = a; i <= b; i++) x = max(x, g[i] + w[i]); m[j * nc + c] = x; } } return m; }
  D lean(D x, I a, I b) { return max(x * a, x * b); }
  De plane(int t, int a, int b, int p, int th) { Pre& q = pre[t]; int nr = q.nr, all = T[t].a.size(), top = a; D best = -INF; auto g = [&](int i) { return D(q.c0[p * nr + i]) + max(T[t].ma[th * all + i] + q.ga[p * nr + i], T[t].mb[th * all + i] + q.gb[p * nr + i]); };
    for (int i = a; i <= b; i++) if (D v = g(i) + q.xs[p * nr + i] * (s0 + s1) / 2. + q.xu[p * nr + i] * (u0 + u1) / 2.; v > best) best = v, top = i;
    De d{t, a, b, p, th, -INF}; d.ks = llround(exp2(q.xs[p * nr + top] + 20)); d.ku = llround(exp2(q.xu[p * nr + top] + 20)); d.lks = log2(d.ks) - 20; d.lku = log2(d.ku) - 20;
    for (int i = a; i <= b; i++) d.V = max(d.V, g(i) + lean(q.xs[p * nr + i] - d.lks, s0, s1) + lean(q.xu[p * nr + i] - d.lku, u0, u1)); return d; }
  D exact(Ty& y, int p, int e, I a, I b, D lk, I& Y, D c, D x) { if (a == b && a <= 12) return Y = 0, c + a * (x - lk); auto f = [&](int j) { Y = llround(exp2(40 + y.k - x + j * .004)); D l = log2(Y) - 40; return y.M * TB[y.k]->P(p, e, exp2(l)) + lean(y.k - l - lk, a, b); }; return f(low(-60, 60, f)); }
  D run(De& d, int i, int j, int st, Run& o, bool fine) { Ty& y = T[d.ty]; Pre& q = pre[d.ty]; I a = y.a[i], b = y.b[j]; D *E = &y.E[d.th * NZ], best = INF, gain = 0; o = {a, b, 0, 0, 0}; int p = d.p * NE, zs = max(1, st / 4);
    if (b) for (int e = NE - 1; e > 0; e -= e > 5 ? st : 1) { int f = up(y, e, b, st); D v = q.h0[p + e] + q.g0[p + f] + lean(q.h1[p + e] - d.lks, s0, s1) + lean(q.g1[p + f] - d.lku, u0, u1);
      auto g = [&](int z) { z *= zs; return E[z] + max(y.la[i] - a * (LZ[z] + LE[e]), y.lb[j] - b * (LZ[z] + LE[e])); }; int z = low(0, (NZ - 1) / zs, g);
      if (b < 400) for (int x = 0; x <= (NZ - 1) / zs; x++) if (g(x) < g(z)) z = x;
      if (v + g(z) < best) best = v + g(z), gain = g(z), o.e = e, o.e2 = f, o.z = z * zs; }
    if (!u1) o.e2 = NE - 1; if (!fine) return best;
    return gain + exact(y, d.p, o.e, s0, s1, d.lks, o.Y, q.h0[p + o.e], q.h1[p + o.e]) + exact(y, d.p, o.e2, u0, u1, d.lku, o.Y2, q.g0[p + o.e2], q.g1[p + o.e2]); }
  void fill(De& d, D room) { int st = 16; D thr = d.V + room; d.V = -INF; Run o;
    for (int i = d.r0; i <= d.r1;) { int a = i, b = i ? d.r1 : 0, s = st; while (i && s > 4 >> grade && run(d, i, i, s, o, 0) > thr - room / 3) s /= 2;
      while (a < b) { int m = (a + b + 1) / 2; if (run(d, i, m, s, o, 0) <= thr) a = m; else b = m - 1; }
      d.V = max(d.V, run(d, i, a, s, o, 1) + .02); d.runs.push_back(o); i = a + 1; } }
  D worth(De** d, int t, I& lam) { D v = log2(TH[TR[t][3]]) - 48, x = 16 - log2(TP[t][0]), y = x; for (int j = 0; j < 3; j++) v += d[j]->V + log2(d[j]->runs.size() ? d[j]->runs.size() : 24), x += d[j]->lks, y += d[j]->lku;
    D g0 = s0 * x + 2 * linv(S, s0), g1 = s1 * x + 2 * linv(S, s1), h0 = u0 * y + 2 * linv(S, u0), h1 = u1 * y + 2 * linv(S, u1), best = INF;
    for (D l : {0., s1 > s0 ? (g1 - g0) / (s1 - s0) : 0, u1 > u0 ? (h1 - h0) / (u1 - u0) : 0}) { I m = llround(exp2(20 + min(max(l, 0.), 40.))); l = log2(m) - 20; if (D w = cap * l + max(g0 - s0 * l, g1 - s1 * l) + max(h0 - u0 * l, h1 - u1 * l); w < best) best = w, lam = m; } return v + best + .01; }
  int known(int t, int a, int b, int p, int th) { int x = -1; D best = INF; for (int i = 0; i < bx->ds.size(); i++) { De& d = bx->ds[i]; if (d.ty == t && d.p == p && d.th == th && d.r0 <= a && b <= d.r1) if (D v = d.V + d.lks * s1 + d.lku * u1; v < best) best = v, x = i; } return x; }
  string leaf(int o, int t, int* id, I lam, D v) { Ce c{o, t}; for (int j = 0; j < 3; j++) c.d[PM[o][j]] = id[j]; c.lam = lam; c.v = v; bx->cs.push_back(c); return "l " + to_string(bx->cs.size() - 1); }
  string go(array<pair<int, int>, 3> R, int depth) { if (small && !R[0].second && !R[1].second && !R[2].second) return "x";
    set<int> seen; I lam; for (auto& c : bx->cs) seen.insert(c.t);
    for (int t : seen) for (int o = 0; o < 6; o++) { int id[3], j = 0; De* d[3]; for (; j < 3; j++) { int w = PM[o][j]; if ((id[j] = known(ty[w], R[w].first, R[w].second, TR[t][j], TR[t][3])) < 0) break; d[j] = &bx->ds[id[j]]; }
      if (j == 3) if (D v = worth(d, t, lam); v < tgt) return leaf(o, t, id, lam, v); }
    float* m[3]; D bc[5], best = INF; int bt = 0, bo = 0; for (int j = 0; j < 3; j++) m[j] = rmax(ty[j], R[j].first, R[j].second).data(); for (int c = 0; c < nc; c++) bc[c] = 2 * linv(S, cs[c]) + 2 * linv(S, cu[c]);
    for (int t = 0; t < TR.size(); t++) if (grade || !((TP[t][0] & TP[t][0] - 1) | (TP[t][1] & TP[t][1] - 1))) { D l0 = 16 - log2(TP[t][0]), lt = log2(TH[TR[t][3]]) - 48; for (int o = 0; o < 6; o++) { D v = -INF; for (int c = 0; c < nc; c++) v = max(v, bc[c] + (cs[c] + cu[c]) * l0 + m[PM[o][0]][CI[t][0] * nc + c] + m[PM[o][1]][CI[t][1] * nc + c] + m[PM[o][2]][CI[t][2] * nc + c]);
      v += lt; if (v < tgt - 300) v = (v - tgt + 300) * (seen.count(t) ? 1.5 : 1) * ((TP[t][0] & TP[t][0] - 1) | (TP[t][1] & TP[t][1] - 1) ? .7 : 1) * (TP[t][2] & TP[t][2] - 1 ? .7 : 1) + tgt - 300; if (v < best) best = v, bt = t, bo = o; } }
    bool one = R[0].first == R[0].second && R[1].first == R[1].second && R[2].first == R[2].second;
    if (best < tgt - 8 || one && point) { De n[3], *d[3]; int id[3], fresh = 3, runs = 0; for (int j = 0; j < 3; j++) { int w = PM[bo][j]; n[j] = plane(ty[w], R[w].first, R[w].second, TR[bt][j], TR[bt][3]); d[j] = n + j; id[j] = -1; }
      D slack = tgt - worth(d, bt, lam) + (cap < 30 ? 9 : 0);
      if (slack > (depth < 7 && cap > 200 ? 30 : 2) || one && point) { for (int j = 0; j < 3; j++) if (int x = known(n[j].ty, n[j].r0, n[j].r1, n[j].p, n[j].th); x >= 0) { d[j] = &bx->ds[x]; if (D s = tgt - worth(d, bt, lam); s > slack / 2) slack = s, id[j] = x, fresh--; else d[j] = n + j; }
        for (int j = 0; j < 3; j++) if (id[j] < 0) fill(n[j], max(0., slack * .8 / fresh - .5)), runs += n[j].runs.size();
        D v = worth(d, bt, lam); if (v < tgt && (runs < 150 || depth > 7) || one && point) { for (int j = 0; j < 3; j++) if (id[j] < 0) id[j] = bx->ds.size(), bx->ds.push_back(n[j]); return leaf(bo, bt, id, lam, v); } } }
    if (one || bx->cs.size() > most || depth > 45) throw 1;
    int j = 0, cut = 0; D wide = -1; for (int i = 0; i < 3; i++) { auto [a, b] = R[i]; if (a == b) continue; Ty& y = T[ty[i]]; D lo = sqrt(y.a[a]), hi = sqrt(min(y.b[b], 4 * cap)), w = !a && s1 <= 24 ? 1e9 : max(hi - lo, (b - a) * 1e-3);
      if (w > wide) wide = w, j = i, cut = w == 1e9 ? 0 : hi > lo + 1 ? min<int>(b - 1, lower_bound(y.b.begin() + a, y.b.begin() + b, (lo + hi) * (lo + hi) / 4) - y.b.begin()) : (a + b) / 2; }
    auto L = R, H = R; L[j].second = cut; H[j].first = cut + 1; string h = go(H, depth + 1), l = go(L, depth + 1); return "n " + to_string(j) + " " + to_string(T[ty[j]].b[cut]) + " " + l + " " + h; }
  string top(I a, I b, I c, I e) { a = max({a, c, 1ll}); b = min(b, d - c); e = min({e, b, d - a}); if (a > b || c > e) return "x";
    if (b < 2 * a || a == b) for (grade = a == b && c == e && b < 12 ? 2 : 0; grade < 3 && (!grade || max(b - a, e - c) * (grade > 1 ? 60 : 20) < b); grade++) try { s0 = a, s1 = b, u0 = c, u1 = e, cap = min(d, b + e); point = a == b && c == e; small = b <= 7 || c >= 1 && e <= 7; tgt = -TGT - log2((b - a + 1.) * (e - c + 1)); most = point ? 3000 : max(b - a, e - c) * 150 < b ? 400 : 200;
      set<pair<I, I>> co = {{a, c}, {b, c}, {a, e}, {b, cap - b}, {cap - e, e}}; nc = 0; for (auto [s, u] : co) cs[nc] = s, cu[nc++] = u;
      Box x{a, b, c, e, cap}; x.ds.reserve(20000); bx = &x; for (int t = 0; t < nt; t++) prepare(t); x.T = go({{{0, pre[ty[0]].nr - 1}, {0, pre[ty[1]].nr - 1}, {0, pre[ty[2]].nr - 1}}}, 0);
      I n = x.cs.size(); D v = -INF; for (auto& q : x.cs) v = max(v, q.v); for (auto& q : x.ds) n += q.runs.size(); total += n; fprintf(lg, "%lld %lld %lld %lld cells %zu des %zu work %lld %.1f\n", a, b, c, e, x.cs.size(), x.ds.size(), n, v); fflush(lg);
      bs.push_back(x); return "l " + to_string(bs.size() - 1); } catch (int) { if (point && grade == 2) throw string("fails at ") + to_string(a) + " " + to_string(c); }
    if (b >= 2 * a || D(b - a) * (b - a) * max(e, 1ll) >= D(e - c) * (e - c) * b && b > a) { I m = (a + b) / 2; string l = top(a, m, c, e); return "n 0 " + to_string(m) + " " + l + " " + top(m + 1, b, c, e); }
    I m = !c && b < 40 ? 0 : (c + e) / 2; string l = top(a, b, c, m); return "n 1 " + to_string(m) + " " + l + " " + top(a, b, m + 1, e); }
  FILE* lg;
  void write(FILE* f, string tree) { map<array<int, 3>, pair<int, int>> tabs; map<pair<int, int>, pair<int, map<int, int>>> mx; string o; D tot = 0;
    auto tab = [&](Ty& y, int p, int e, I Y, I s) { int n = s; if (Y) { D tm = PR[p].tm / 65536.; for (int x : {K, 32, 24, 12}) if (x == K || y.M * pow(base(y.k - 1, x, ETA[e], PR[p].T / exp2(48), tm, PR[p].first), y.k + 1) * tailOf(x, Y / exp2(40) / tm) < .002) n = x; else break; }
      auto& t = tabs.try_emplace({y.k, p, e}, tabs.size(), 0).first->second; t.second = max(t.second, n); return " @" + to_string(t.first); };
    for (auto& b : bs) { string s, um = "0"; s += " " + b.T + "\n" + to_string(b.ds.size());
      for (auto& d : b.ds) { Ty& y = T[d.ty]; auto& g = mx.try_emplace({d.ty, d.th}, mx.size(), map<int, int>()).first->second; s += "\n" + to_string(d.runs[0].a) + " " + to_string(d.runs.back().b) + " " + fl(d.V);
        for (I x : {(I)g.first, d.ks, d.ku, TH[d.th], PR[d.p].T, PR[d.p].tm, (I)y.who, (I)PR[d.p].first, (I)d.runs.size()}) s += " " + to_string(x);
        for (auto& r : d.runs) { s += " " + to_string(r.a) + " " + to_string(r.b); s += tab(y, d.p, r.e, r.Y, b.s1); s += tab(y, d.p, r.e2, r.Y2, b.u1); s += " " + to_string(r.b ? g.second.try_emplace(r.z, g.second.size()).first->second : 0) + " " + to_string(r.Y) + " " + to_string(r.Y2); } }
      s += "\n" + to_string(b.cs.size()); for (auto& c : b.cs) { s += "\n"; for (I x : {(I)c.o, TP[c.t][0], TP[c.t][1], TP[c.t][2], (I)c.d[0], (I)c.d[1], (I)c.d[2], c.lam}) s += to_string(x) + " "; s += "=" + big(c.v + 208.02); um += "+(" + big(c.v + 208.02) + ")"; tot += (exp2(c.v + .03) + exp2(-206)) * (b.s1 - b.s0 + 1) * (b.u1 - b.u0 + 1); }
      o += "\n"; for (I x : {b.s0, b.s1, b.u0, b.u1, b.cap}) o += to_string(x) + " "; o += "=" + um + s; }
    for (auto& [k, t] : tabs) { fprintf(f, "TAB %d %d %lld %lld %lld %d %d", t.first, k[0] - 1, PR[k[1]].T, EU[k[2]], PR[k[1]].tm, PR[k[1]].first, t.second);
      for (int n = 0; n <= K; n++) fprintf(f, " %lld", I(base(k[0] - 1, n, ETA[k[2]], PR[k[1]].T / exp2(48), PR[k[1]].tm / 65536., PR[k[1]].first) * exp2(48)) + 2);
      for (int n = 0; n < K; n++) { D x = TB[k[0]]->v[(k[1] * NE + k[2]) * K + n]; int e = max(0, int(floor(log2(x))) + 320 - 36); fprintf(f, " %lld", (I(ldexp(x, 320 - e)) + 1) * 4096 + e); } fprintf(f, "\n"); }
    fprintf(f, "FAR %lld %lld 8 %d", S, A, sides); for (int j = 0; j < 3; j++) fprintf(f, " %d %lld", T[ty[j]].k, T[ty[j]].c); fprintf(f, " %lld %d %zu", d + (16 - v << 32), int(-log2(tot)), mx.size());
    vector<string> ms(mx.size()); int nz = 0; for (auto& [k, g] : mx) { Ty& y = T[k.first]; vector<int> z(g.second.size()); for (auto [a, b] : g.second) z[b] = a; string s = "\n" + to_string(y.B) + " " + to_string(y.c) + " " + to_string(TH[k.second]) + " " + to_string(z.size());
      for (int a : z) s += " " + to_string(llround(exp2(40 + LZ[a]))); s += " " + to_string(z.size()); for (int a : z) s += " " + fl(y.E[k.second * NZ + a]); ms[g.first] = s; nz += z.size(); }
    for (auto& s : ms) fputs(s.c_str(), f); fprintf(f, "\n%s\n%zu%s\n", tree.c_str(), bs.size(), o.c_str());
    printf("ok %lld x%d d %lld bits %.2f boxes %zu work %lld tabs %zu mixes %zu points %d\n", S, sides, d, -log2(tot * sides), bs.size(), total, tabs.size(), mx.size(), nz); fflush(stdout); }
};
int main(int n, char** a) { int th = atoi(a[3]); EU = {0}; for (D e : {-24, -16, -12, -9}) EU.push_back(exp2(48 + e)); for (int j = 112; j >= 0; j--) EU.push_back(llround(exp2(48 - j / 16.))); for (I u : EU) ETA.push_back(u / exp2(48)), LE.push_back(log2(u) - 48); NE = EU.size();
  for (D y = -22; y < 6.6; y += y < 0 ? .04 : .015) LY.push_back(y); NY = LY.size(); for (int z = -22 * 32; z <= 14 * 32; z++) LZ.push_back(log2(llround(exp2(40 + z / 32.))) - 40); NZ = LZ.size();
  map<array<I, 3>, int> pi; map<I, int> ti; map<pair<int, int>, int> ci; auto q = [](int i) { return I((int[]){64, 54, 45, 38}[i % 4]) << 10 - i / 4; };
  auto P = [&](I T, I tm, int f) { auto [i, fresh] = pi.try_emplace({T, tm, f}, PR.size()); if (fresh) PR.push_back({T, tm, f}); return i->second; };
  for (int i = 0; i <= 36; i += 2) for (int j = 0; i + j <= 42; j += 2) for (int l = 0; i + j + l <= 43; l++) if (l % 2 == 0 || i + j + l > 32) { I t = q(i) * q(j) * q(l); auto [x, fresh] = ti.try_emplace(t, TH.size()); if (fresh) TH.push_back(t);
    TR.push_back({P(q(i) << 32, 65536, 1), P(q(i) << 32, q(j), 0), P(q(i) * q(j) << 16, q(l), 0), x->second}); TP.push_back({q(i), q(j), q(l)}); array<int, 3> c; for (int k = 0; k < 3; k++) { auto [y, f] = ci.try_emplace({TR.back()[k], x->second}, Row::CO.size()); if (f) Row::CO.push_back(y->first); c[k] = y->second; } Row::CI.push_back(c); }
  ifstream in(a[1]); string s; getline(in, s); vector<array<I, 15>> rows, all; for (array<I, 15> r; in >> r[0];) { for (int i = 1; i < 15; i++) in >> r[i]; all.push_back(r); } for (int i = 4; i < n; i++) rows.push_back(all[atoi(a[i]) - 2]); if (n == 4) rows.assign(all.rbegin(), all.rend());
  for (auto& r : rows) for (int k : {r[1], r[3], r[5]}) if (!TB[k]) { Tabs* t = TB[k] = new Tabs{k}; t->v.resize(PR.size() * NE * K); t->B.resize(PR.size() * NE); t->lp.resize(PR.size() * NE * NY); par(PR.size(), th, [&](int p) { t->one(p); }); }
  printf("pairs %zu triples %zu combos %zu levels %zu\n", PR.size(), TR.size(), Row::CO.size(), TH.size()); fflush(stdout);
  par(rows.size(), th, [&](int i) { auto& r = rows[i]; auto x = make_unique<Row>(); x->S = r[0], x->A = r[7], x->d = r[12] - 1, x->v = r[14], x->sides = r[11]; I k[] = {r[1], r[3], r[5]}, c[] = {r[2], r[4], r[6]}; string name = string(a[2]) + "/" + to_string(r[0]) + "-" + to_string(r[11]) + "-" + to_string(r[8]) + "-" + to_string(r[14]) + "-" + to_string(r[2]) + "-" + to_string(r[4]) + "-" + to_string(r[6]) + "-" + to_string(r[7]);
    x->lg = fresh(name + ".log"); x->init(k, c); try { string t = x->top(1, x->d, 0, x->d * (x->sides - 1)); FILE* f = fresh(name + ".far"); x->write(f, t); fclose(f); } catch (string e) { printf("NO %s %s\n", name.c_str(), e.c_str()); fflush(stdout); } fclose(x->lg); }); }
