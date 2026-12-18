# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""overflow.py STACKS OUT: the lines on overflow (KL.Run.Rare) for all rows of the table STACKS, behind their number. Nothing rests on it."""
from multiprocessing import Pool
import sys, re, os, numpy as np
from math import ceil, comb, log, sqrt
from scipy.special import gammaln
def tail(S, k, c, A, W, sides):
    M, L, a = S >> k, 2 ** (W - 1), np.arange(A); N = ceil((k + 1) * M / c) * c; q = ((65535 - a) // A + 1) / 65536; X = np.unique(np.geomspace(1e-6, 1, 6000) * 2**32 // 1); xi = X / 2**32; best = (0,)
    for T in {round(t * 2**20 / sqrt(sides * c * 2**k * A**2 / 96)) for t in np.arange(11, 19, .25)}:
        w = lambda x: np.exp(-np.log1p(-T * T * 2**k / 2**45) * x**2.0)
        one, pair, ser = q * w(a - A // 2), np.bincount((a[:, None] + a).ravel(), (np.outer(q, q) * w(a[:, None] - a)).ravel()), np.zeros(k + 2)
        for ends, by in enumerate([np.ones(1), 2 * one, pair]):
            for o in range(k):
                ser[ends + o] += comb(k - 1, o) * (by @ w(np.arange(len(by)) - (ends + o) * (A // 2))); by = np.convolve(by, one)
        f = M * np.log(np.polyval(ser[::-1], xi)) + (N - (k + 1) * M) * np.log1p(xi) - c * np.log(xi); i = f.argmin()
        bits = -(sides * (f[i] - gammaln(N + 1) + gammaln(c + 1) + gammaln(N - c + 1) + log(1.005)) - (T * L >> 20)) / log(2) - 1.01
        if bits == bits: best = max(best, (bits, T, int(X[i])))
    return best
np.seterr(all="ignore")
def line(r):
    pts = {d: tail(r[0], *d, r[7], r[10], r[11]) for d in {tuple(r[1:3]), tuple(r[3:5]), tuple(r[5:7])}}
    return " ".join(map(str, [r[0], r[7], 8, r[11], *r[1:7], 2 ** (r[10] - 1), int(min(p[0] for p in pts.values())), len(pts), *(x for d, p in pts.items() for x in (*d, *p[1:]))]))
rows = [list(map(int, l.split())) for l in open(sys.argv[1]).read().splitlines()[1:]]
lines = Pool(8).map(line, rows)
open(sys.argv[2], "x").write(f"{len(lines)}\n" + "\n".join(lines) + "\n")
print(len(lines), "lines, least bits", min(int(l.split()[11]) for l in lines))
