#!/usr/bin/env python3
"""Ledger rows that contain the SiLU image bound, with the bound as a parameter (issue #222).

The rows marked "copied" are copied from research/operators/qwen_m3/bounds.py at main cdf78449
(the list ROWS there), term for term, with the constant SILU replaced by the argument S and, for
the key row, the table shape by (w, N). bounds.py itself is not edited. unit_tests.py (U5) checks
that at S = 32,741, w = 16, N = 4,096 every copied row is the same exact integer as bounds.ROWS.

Each row is the exact integer sum of |term| over all terms, every factor at the edge of its class.
log2 is for display only; `below_2_63` is an exact integer comparison.
"""
import math

LIMIT = 2 ** 63
F = 12
RNG = 2 ** 23 - 1
W = 4096
UNIT = 2 ** F
OUT_PUB = 2 ** 31 - 1
S_MAX = 24
R_S = 2 ** S_MAX - 1
SIG = 2 ** 24 - 1
RC = 2 ** 36 - 1
EPS = 17
K_IMP = 2 ** F
D, F_MLP = 128, 17408
DELTA = 2 ** 18 * RNG + RNG
KEY12 = 2 ** 12 - 1
SILU_V1 = 32741


def row(name, terms, use, origin, control=False):
    s = sum(terms)
    return dict(relation=name, bound=s, log2=round(math.log2(s), 6), below_2_63=s < LIMIT, use=use,
                origin=origin, control=control, n_terms_summed=len(terms))


def copied_rows(S, w=16, N=4096):
    """bounds.py rows with SILU -> S. Names are bounds.py's, so U5 can match them."""
    c = 'copied from bounds.py'
    return [
        row('SiLU key: c - step (idx - off) - r', [RNG, w * N, w * (N // 2), w - 1], 'mlp+shared', c),
        row('q/k norm S5: sum x^2 + eps - sigma^2 - e1', [D * S ** 2, EPS, SIG ** 2, SIG], 'shared', c),
        row('q/k norm S6: sigma^2 + 2 sigma - sum x^2 - eps - e2', [SIG ** 2, 2 * SIG, D * S ** 2, EPS, SIG], 'shared', c),
        row('k: x Rc - 2^24 k - r', [S * RC, 2 ** 24 * RNG, 2 ** 24 - 1], 'shared', c),
        row('q: 362 Rc x - 2^36 q - r', [362 * RC * S, 2 ** 36 * RNG, 2 ** 36 - 1], 'shared', c),
        row('recurrence: 2^24 (v - M) + r - g5', [2 ** 24 * S, 2 ** 24 * RNG, 2 ** 24 - 1, D * RNG * K_IMP * UNIT], 'shared', c),
        row('recurrence g6 = (v - M) beta', [(S + RNG) * UNIT], 'shared', c),
        row('recurrence: 2^12 delta + r - g6, delta = 2^18 hi + lo', [2 ** 12 * DELTA, 2 ** 12 - 1, (S + RNG) * UNIT], 'shared', c),
        row('gated norm: s w - 2^12 t - r', [S * RNG, 2 ** 12 * RNG, 2 ** 12 - 1], 'shared', c),
        row('M3a-MLP: s u - 2^12 h - r (r2)', [S * RNG, 2 ** 12 * RNG, 2 ** 12 - 1], 'mlp', c),
        row('M3a-MLP down (r2): sum_j h_j Wd_jk - 2^s out - r', [F_MLP * RNG * W, 2 ** S_MAX * OUT_PUB, R_S], 'mlp', c),
        row('CONTROL, r1 M3a-MLP down: sum_j (s u)_j Wd_jk (product unrounded)',
            [F_MLP * S * RNG * W, 2 ** S_MAX * OUT_PUB, R_S], 'mlp', c, control=True),
    ]


def lowering_rows(H, w, N, off, Tmax, Khi, Klo, outside):
    """New rows of the PREREG Amendment 1 lowering. Classes: gw rng; idx in [0, N); r in [0, w);
    p0, p1, n0, n1 key12; bh, bl in {0, 1}; y a table cell, |y| <= Tmax. c = w (idx - N/2) + r is a
    linear form of cells; its terms are summed at their own edges (w (N - 1), w N / 2, w - 1)."""
    new = 'new (this note)'
    b = 1 if outside == 'branch' else 0
    cabs = w * (N - 1) + w * (N // 2) + (w - 1)          # sum of |term| of the linear form c
    pmax = KEY12 + 2 ** 12 * KEY12 + b                   # p (and n) at the class edge
    cmax, cmin = H - 1, -H
    rows = [row('R1: gw + off - c - p + n', [RNG, off, cabs, pmax, pmax], 'mlp+shared', new)]
    if outside == 'branch':
        rows.append(row('R2 (branch): (cmax - c + 1 - bh) p + (c - cmin + 1 - bl) n',
                        [(cmax + cabs + 1 + 1) * pmax, (cabs + abs(cmin) + 1 + 1) * pmax], 'mlp+shared', new))
        rows.append(row('bit class: 1 - b - key', [1, 1, KEY12], 'mlp+shared', new))
    else:
        rows.append(row('R2 (clip, excess): (cmax - c) p + (c - cmin) n',
                        [(cmax + cabs) * pmax, (cabs + abs(cmin)) * pmax], 'mlp+shared', new))
    if outside == 'clip':
        s_edge = Tmax
        rows.append(row('R5 (clip): s - y', [Tmax, Tmax], 'mlp+shared', new))
    elif outside == 'excess':
        s_edge = Tmax + pmax
        rows.append(row('R5 (excess): s - y - p', [s_edge, Tmax, pmax], 'mlp+shared', new))
    else:
        s_edge = Tmax + pmax + abs(Khi) + abs(Klo)
        rows.append(row('R5 (branch): s - y - p - Khi bh - Klo bl', [s_edge, Tmax, pmax, abs(Khi), abs(Klo)], 'mlp+shared', new))
    return rows, s_edge


def h_rows(S, B):
    """h in an exact class [-2^B, 2^B) (limbs of 12-bit keys, no range cell): the s u row and the
    down projection with that edge. B = None: h a range cell, as on main."""
    new = 'new (this note)'
    hedge = RNG if B is None else 2 ** B
    tag = 'h a range cell' if B is None else f'h exact [-2^{B}, 2^{B})'
    rows = [row(f's u - 2^12 h - r ({tag})', [S * RNG, 2 ** 12 * hedge, 2 ** 12 - 1], 'mlp', new),
            row(f'down: sum_j h_j Wd_jk - 2^s out - r ({tag})', [F_MLP * hedge * W, 2 ** S_MAX * OUT_PUB, R_S], 'mlp', new)]
    if B is not None:
        nl = -(-(B + 1) // 12)
        rows.append(row(f'h class: h + 2^{B} - limbs ({nl} key12)', [2 ** B, 2 ** B] + [2 ** (12 * i) * KEY12 for i in range(nl)], 'mlp', new))
    return rows


def largest_B_down():
    """Largest B with the down projection row below 2^63 when |h| <= 2^B."""
    B = 0
    while F_MLP * 2 ** (B + 1) * W + 2 ** S_MAX * OUT_PUB + R_S < LIMIT:
        B += 1
    return B


def h_needed_bits(S):
    """Smallest B with every floor(s u / 2^12), |s| <= S, |u| <= RNG, inside [-2^B, 2^B)."""
    top = S * RNG // 2 ** 12 + 1        # |floor(x / 4096)| <= |x| / 4096 + 1
    B = 0
    while 2 ** B < top + 1:
        B += 1
    return B


def verdict(rows):
    live = [r for r in rows if not r['control']]
    worst = max(live, key=lambda r: r['bound'])
    return dict(all_below_2_63=all(r['below_2_63'] for r in live), worst_relation=worst['relation'], worst_log2=worst['log2'],
                failing=[r['relation'] for r in live if not r['below_2_63']],
                controls_wrap=all(not r['below_2_63'] for r in rows if r['control']))
