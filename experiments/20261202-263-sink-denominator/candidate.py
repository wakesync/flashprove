"""Candidate integer rule R for experiment 20261202-263-sink-denominator, plus the three
registered negative-control variants. Integers only after the table is built.

R: M = max(legal logits, sink); w_j = T[M - L_j]; w_s = T[M - S];
   N = sum w_j * V_j; D = sum w_j + w_s; y = round_half_even(N / D).
T[d] = roundHalfUp(65536 * exp(-d / 256)), d in 0..4096 (built with mpmath, guarded).
"""
import mpmath

SCALE = 65536
LOGIT_DEN = 256
D_MAX = 4096
ACC_BOUND = 2 ** 63 - 1
N_MAX = 1024
VALUE_ABS = 4096


def _table_at(dps):
    mpmath.mp.dps = dps
    out = []
    min_gap = None
    for d in range(D_MAX + 1):
        x = mpmath.mpf(SCALE) * mpmath.exp(mpmath.mpf(-d) / LOGIT_DEN)
        fl = int(mpmath.floor(x))
        frac = x - fl
        if d > 0:
            gap = abs(frac - mpmath.mpf(1) / 2)
            if min_gap is None or gap < min_gap:
                min_gap = gap
        out.append(fl + 1 if frac >= mpmath.mpf(1) / 2 else fl)
    return out, min_gap


def build_table():
    t60, gap60 = _table_at(60)
    t100, _ = _table_at(100)
    guard = {
        "t0": t60[0],
        "identical_60_100": t60 == t100,
        "min_gap_to_half": float(gap60),
        "gap_ok": gap60 > mpmath.mpf("1e-30"),
        "zero_from_d": next((d for d, w in enumerate(t60) if w == 0), None),
        "last_nonzero_d": max(d for d, w in enumerate(t60) if w > 0),
    }
    guard["ok"] = bool(guard["identical_60_100"] and guard["gap_ok"] and t60[0] == SCALE)
    return t60, guard


def width_check():
    n_bound = N_MAX * SCALE * VALUE_ABS
    d_bound = (N_MAX + 1) * SCALE
    return {"n_bound": n_bound, "d_bound": d_bound, "acc_bound": ACC_BOUND,
            "ok": n_bound <= ACC_BOUND and d_bound <= ACC_BOUND}


def rhe_div(n, d):
    """round_half_even(n / d) for integers, d > 0."""
    q, r = divmod(n, d)  # floor; 0 <= r < d
    twice = 2 * r
    if twice > d or (twice == d and q % 2 == 1):
        q += 1
    return q


def _chk(x):
    if abs(x) > ACC_BOUND:
        raise OverflowError("accumulator bound exceeded")


def rule_row(table, logits, mask, values, dv, sink, variant="R", stale_sink=None):
    """Return (y list, D, M, maxabsN). variant in R, C1 (drop sink), C2 (sink valued as the
    first legal key), C3 (use stale_sink in place of sink)."""
    legal = [j for j in range(len(logits)) if mask[j] == 1]
    s = stale_sink if variant == "C3" else sink
    use_sink = variant != "C1"
    cands = [logits[j] for j in legal]
    if use_sink:
        cands.append(s)
    if not cands:
        # C1 with no legal key: nothing in the denominator. Report D = 0, output None.
        return [None] * dv, 0, None, 0
    m = max(cands)
    num = [0] * dv
    den = 0
    for j in legal:
        w = table[m - logits[j]]
        den += w
        _chk(den)
        for c in range(dv):
            num[c] += w * values[j][c]
            _chk(num[c])
    if use_sink:
        ws = table[m - s]
        den += ws
        _chk(den)
        if variant == "C2":
            sv = values[legal[0]] if legal else [0] * dv
            for c in range(dv):
                num[c] += ws * sv[c]
                _chk(num[c])
    if den <= 0:
        return [None] * dv, den, m, max(abs(x) for x in num)
    return [rhe_div(num[c], den) for c in range(dv)], den, m, max(abs(x) for x in num)
