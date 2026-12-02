#!/usr/bin/env python3
"""Exact integer arithmetic for the attention sub-proof's no-overflow and policy conditions (issue #241).

Transcribed from `verifier/src/vf_attention_shape.h` (`AFork::shape()`, `shd()`) and from the site "o" of
`verifier/src/cp_verify.cpp` (`q9`, `site()`), at main 02d62eb6. Python integers and `fractions` only: no float
enters any bound. With the legacy parameters (one clamp 2,047 for q, k and v, a 32-bit score digit, kFD <= 16)
`conditions()` evaluates exactly what `shape()` tests. Three things are generalised, and each is a PROPOSED
substitution, not implemented anywhere:

  bqk     the clamp of q and k that enters Smax = dh * bqk^2 (legacy: CLAMP).
  bv      the clamp of v that enters N6's first term 2 TS bv (legacy: CLAMP).
  digit   the width of the score key's low digit: 32 (legacy) or 33 (DH256-ROTARY.md section 2c, "wide33"):
          N4's limit is 2^digit, N3's flag is 2^digit and its weight digit 2^(digit+1), and kFD may be 17.

This is arithmetic on constants. Passing every line is not admission of any model and not a soundness argument.

  n4_arith.py report <out.json>    write the tables used by RULE.md (once; refuses to overwrite)
"""
import json
import sys
import time
from fractions import Fraction
from math import isqrt
from pathlib import Path

P2 = 1 << 60                 # shape(): P2
PBUDGET = (1 << 61) - 1      # shape(): p, the conservative budget (not the field modulus)
TY = 1 << 18                 # the cell bound Ty that the range-check construction fixes
CMAX = (1 << 24) - 65536     # af-policy-C: C + 65536 <= 2^24
CLAMP = 2047                 # vf_attention_shape.h: CLAMP
WEIGHT_BOUND = 1 << 12       # vf_widths_and_bounds.h: WEIGHT_BOUND = 2^(13 - 1)
SH_MIN, SH_MAX = 4, 12       # af-policy-sh
QWEN = dict(dh=256, H=24, G=4, d=5120)   # full-attention head shape of Qwen3.8-27B (dq = H dh = 6,144)


def ln2_interval(bits=256, terms=128):
    """Integers (lo, hi, Q) with lo / Q <= ln 2 <= hi / Q, from ln 2 = 2 atanh(1/3) (as DH256-ROTARY.md section 7)."""
    Q = 1 << bits
    lo = 2 * sum(Q // ((2 * k + 1) * 3 ** (2 * k + 1)) for k in range(terms))
    hi = lo + 2 * terms + (3 * Q + 4 * 3 ** (2 * terms) - 1) // (4 * 3 ** (2 * terms))
    return lo, hi, Q


def u0_of(S, rx):
    """The least u with rne(2^S exp(-u / 2^rx)) = 0, as a mathematical threshold.

    The weight rounds to 0 iff 2^S exp(-u / 2^rx) <= 1/2, that is u >= 2^rx (S + 1) ln 2, which is never an
    integer. The verifier builds its table with binary64 exp and nearbyint; that the platform table agrees with
    this threshold is the softmax-table test's job and is not established here.
    """
    if not (1 <= S <= 14 and 1 <= rx <= 12):
        raise ValueError("af-policy-softmax")
    lo, hi, Q = ln2_interval()
    a = (1 << rx) * (S + 1)
    if a * lo // Q != a * hi // Q:
        raise ArithmeticError("ln 2 interval too wide to place u0")
    return a * lo // Q + 1


def smax(dh, bqk):
    return dh * bqk * bqk


def shd(Smax, u0, sh):
    """AFork::shd(): C, rho, nHD, Om for one shift."""
    C = u0 << sh
    rho = 65536 - (1 << sh)
    nHD = (4 * Smax + 1 + rho - 1) // rho
    return dict(C=C, rho=rho, nHD=nHD, Om=2 * Smax + C)


def low(dh, bqk, C):
    """The left side of N4: 6 Smax + 2 C + 3 x 65,536."""
    return 6 * smax(dh, bqk) + 2 * C + 3 * 65536


def max_qk_clamp_n4(dh, C, digit=32):
    """The largest q/k clamp b with low(dh, b, C) < 2^digit (strict)."""
    room = (1 << digit) - 1 - 2 * C - 3 * 65536
    if room < 0:
        return None
    b = isqrt(room // (6 * dh))
    assert low(dh, b, C) < (1 << digit) <= low(dh, b + 1, C)
    return b


def n6_left(lt, S, bv, Ty=TY):
    TS = (1 << lt) << S
    return 2 * TS * bv + TS + 2 * TS * (257 * Ty) + 2 * TS + 1 + 65536 * (Ty + 128) + 65536


def max_v_clamp_n6(lt, S, Ty=TY):
    """The largest value clamp bv with N6 (strict). Only N6: the FC table's 16-bit input and the two-limb cell
    are separate, tighter limits (see fc_row_max and RULE.md)."""
    TS = (1 << lt) << S
    rest = n6_left(lt, S, 0, Ty)
    if rest >= P2:
        return None
    bv = (P2 - 1 - rest) // (2 * TS)
    assert n6_left(lt, S, bv, Ty) < P2 <= n6_left(lt, S, bv + 1, Ty)
    return bv


def kfd_choices(Smax, u0, sh, kmax=17):
    """Every kFD in 8..kmax that satisfies af-policy-kF's occupancy rule for this shift."""
    d = shd(Smax, u0, sh)
    return [k for k in range(8, kmax + 1) if u0 + d["nHD"] <= (1 << k) <= u0 + 2 * d["nHD"]]


def conditions(ldh, bqk, bv, lt, S, rx, shs, kFD, digit=32, Ty=TY, C_override=None, policy=True):
    """Every test of AFork::shape() that depends on these numbers, in the source's order, as rows
    (name, sh, left, relation, bound, ok). `C_override` replaces u0 << sh (the superset check at CMAX).
    `policy=False` skips the three policy rows that need the real u0 (kF occupancy, C) for the superset check."""
    if digit not in (32, 33):
        raise ValueError("digit must be 32 (legacy) or 33 (wide33)")
    rows = []

    def add(name, left, rel, bound, sh=None):
        ok = left < bound if rel == "<" else left <= bound if rel == "<=" else left >= bound
        rows.append(dict(name=name, sh=sh, left=left, rel=rel, bound=bound, ok=bool(ok)))

    dh = 1 << ldh
    T = 1 << lt
    add("af-shape-tiles lt>=2", lt, ">=", 2)
    add("af-shape-tiles lt<=16", lt, "<=", 16)
    add("af-policy-softmax S>=1", S, ">=", 1)
    add("af-policy-softmax S<=14", S, "<=", 14)
    add("af-policy-softmax rx>=1", rx, ">=", 1)
    add("af-policy-softmax rx<=12", rx, "<=", 12)
    add("af-policy-softmax lt+S+1<=24", lt + S + 1, "<=", 24)
    u0 = u0_of(S, rx)
    Smax = smax(dh, bqk)
    Ty2, Ty4 = 257 * Ty, 16843009 * Ty
    kcap = 16 if digit == 32 else 17
    if policy:
        add("af-policy-kF kFD>=8", kFD, ">=", 8)
        add("af-policy-kF kFD<=%d" % kcap, kFD, "<=", kcap)
    for sh in sorted(set(shs)):
        add("af-policy-sh sh>=4", sh, ">=", SH_MIN, sh)
        add("af-policy-sh sh<=12", sh, "<=", SH_MAX, sh)
        d = shd(Smax, u0, sh)
        C = d["C"] if C_override is None else C_override
        if policy:
            rowsn = 1 << kFD
            add("af-policy-kF rows>=u0+nHD", rowsn, ">=", u0 + d["nHD"], sh)
            add("af-policy-kF rows<=u0+2nHD", rowsn, "<=", u0 + 2 * d["nHD"], sh)
            add("af-policy-C", C + 65536, "<=", 1 << 24, sh)
        add("af-no-wrap-N3", 6 * Smax + 2 * C + 3 * 65536 + (1 << digit) + (1 << (digit + 1)) * (Ty2 + 128 + (1 << S)),
            "<", PBUDGET, sh)
        add("af-no-wrap-N4", 6 * Smax + 2 * C + 3 * 65536, "<", 1 << digit, sh)
    add("af-no-wrap-N1", Ty4 + Smax, "<", P2)
    add("af-no-wrap-N2 first", (1 << 40) * Ty + (1 << 20) * (Ty + 128) + Ty + 128 + (1 << 41), "<", PBUDGET)
    add("af-no-wrap-N2 radix", Ty + 128 + 256, "<", 1 << 20)
    TS = T << S
    add("af-no-wrap-N5", TS + Ty4, "<", P2)
    add("af-no-wrap-N6", n6_left(lt, S, bv, Ty), "<", P2)
    add("af-no-wrap-N9", (1 << (16 - lt)) * 2 * T if lt <= 16 else 0, "<", P2)
    return rows


def all_ok(rows):
    return all(r["ok"] for r in rows)


def failing(rows):
    return [(r["name"], r["sh"]) for r in rows if not r["ok"]]


def softmax_shapes():
    """The (lt, S) pairs that af-shape-tiles and af-policy-softmax admit: lt 2..16, S 1..14, lt + S + 1 <= 24."""
    return [(lt, S) for lt in range(2, 17) for S in range(1, 15) if lt + S + 1 <= 24]


def superset_ok(ldh, bqk, bv, digit):
    """N1 to N9 at C = CMAX for every admitted (lt, S): a superset bound check, not admitted parameter files."""
    bad = []
    for lt, S in softmax_shapes():
        rows = conditions(ldh, bqk, bv, lt, S, 8, [SH_MIN], 16, digit=digit, C_override=CMAX, policy=False)
        if not all_ok(rows):
            bad.append((lt, S, failing(rows)))
    return bad


def site_o(k, form, dq, bc_o, limbs=4, Ty=TY):
    """cp_verify.cpp q9 site("o", k, form, A = dq * BC * BWw, SP = 2^(lsg+2), Qb = 2^(lsg+1)): the two conditions
    U-o and W-o for a rounding right shift by k. `bc_o` is the bound on a cell of o (legacy CLAMPED_CELL_BOUND =
    2,048; o is a rounded mean of values of v, so it keeps v's bound). Returns (U_left, U_bound, W_left, W_bound)."""
    lsg = 39 if limbs == 5 else 30
    A = dq * bc_o * WEIGHT_BOUND
    SP, Qb = 1 << (lsg + 2), 1 << (lsg + 1)
    t = 16 - k if k < 16 else 0
    U_left = SP << (k if k > 16 else 16)
    Ty2 = 257 * Ty
    extra = (1 << 16) * (Ty + 128) if form == 1 else (1 << 16) * (Ty2 + 32896) if form == 2 else 0
    W_left = ((A + (1 << (k - 1)) + (Qb << k)) << t) + extra
    return U_left, P2, W_left, P2


def site_o_table(dq, bcs, limbs=4):
    """For every digit form and every shift the KL range test admits (form 0: 1..16, 1: 1..24, 2: 1..32):
    whether U-o and W-o hold, for each bound in bcs. Returns the shifts at which any verdict differs."""
    out = dict(differs=[], largest_ok_k={})
    for form, kmax in ((0, 16), (1, 24), (2, 32)):
        for bc in bcs:
            oks = []
            for k in range(1, kmax + 1):
                ul, ub, wl, wb = site_o(k, form, dq, bc, limbs)
                oks.append(ul <= ub and wl < wb)
            out["largest_ok_k"]["form%d bc%d" % (form, bc)] = max([k for k, o in zip(range(1, kmax + 1), oks) if o],
                                                                default=None)
            out.setdefault("_oks", {})[(form, bc)] = oks
        for k in range(1, kmax + 1):
            vs = {out["_oks"][(form, bc)][k - 1] for bc in bcs}
            if len(vs) > 1:
                out["differs"].append(dict(form=form, k=k))
    del out["_oks"]
    return out


def fc_row_max(b, offset):
    """The largest row of a clamp table shaped like FC: t + 2^28 (clamp_b(t - 32768) + offset), t < 65536."""
    return 65535 + ((b + offset) << 28)


def fit_exponent(mx: Fraction, cl: int, margin: Fraction = Fraction(1)):
    """The largest integer E with margin * mx * 2^E <= cl, in exact rationals (mx > 0)."""
    if mx <= 0 or cl <= 0 or margin < 1:
        raise ValueError("fit_exponent needs mx > 0, cl > 0, margin >= 1")
    target = Fraction(cl) / (margin * mx)
    E = 0
    while Fraction(2) ** (E + 1) <= target:
        E += 1
    while Fraction(2) ** E > target:
        E -= 1
    return E


def sh_rule(Eq, Ek, rx=8):
    """PR #176's registered softmax-shift rule: sh = E_q + E_k - rx, moved into 4..12 by changing E_q."""
    sh = Eq + Ek - rx
    adj = None
    if sh > SH_MAX:
        sh, Eq, adj = SH_MAX, rx + SH_MAX - Ek, "sh>12: q coarser"
    elif sh < SH_MIN:
        sh, Eq, adj = SH_MIN, rx + SH_MIN - Ek, "sh<4: q finer, clamps possible"
    return Eq, sh, adj


LAYOUTS = {
    # name: (q/k clamp, score digit, kFD)
    "legacy-2047": (2047, 32, 16),
    "narrow-1665": (1665, 32, 16),
    "wide33": (2047, 33, 17),
}


def layout_table(layout, bv, lt=10, S=12, rx=8):
    bqk, digit, kFD = LAYOUTS[layout]
    rows = conditions(8, bqk, bv, lt, S, rx, list(range(SH_MIN, SH_MAX + 1)), kFD, digit=digit)
    return dict(layout=layout, bqk=bqk, bv=bv, digit=digit, kFD=kFD, lt=lt, S=S, rx=rx, u0=u0_of(S, rx),
                Smax=smax(256, bqk), all_ok=all_ok(rows), failing=failing(rows),
                superset_failures=len(superset_ok(8, bqk, bv, digit)), rows=rows)


def report():
    u0 = u0_of(12, 8)
    out = dict(
        t_start=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        note="exact integer arithmetic on constants; nothing measured; not admission",
        u0_S12_rx8=u0, CMAX=CMAX, softmax_shapes=len(softmax_shapes()),
        max_qk_clamp_n4=dict(dh256_C0_digit32=max_qk_clamp_n4(256, 0), dh256_Cmax_digit32=max_qk_clamp_n4(256, CMAX),
                             dh256_Cmax_digit33=max_qk_clamp_n4(256, CMAX, 33),
                             dh256_Cstd_sh12_digit32=max_qk_clamp_n4(256, u0 << 12)),
        max_v_clamp_n6=dict(lt10_S12=max_v_clamp_n6(10, 12), lt16_S7=max_v_clamp_n6(16, 7),
                            smallest_over_shapes=min(max_v_clamp_n6(lt, S) for lt, S in softmax_shapes())),
        n6_left=dict(bv2047_lt10_S12=n6_left(10, 12, 2047), bv4095_lt10_S12=n6_left(10, 12, 4095)),
        kfd_choices={"%s sh%d" % (name, sh): kfd_choices(smax(256, LAYOUTS[name][0]), u0, sh)
                     for name in LAYOUTS for sh in range(SH_MIN, SH_MAX + 1)},
        site_o=dict(dq=QWEN["H"] * QWEN["dh"], A_bc2048=QWEN["H"] * QWEN["dh"] * 2048 * WEIGHT_BOUND,
                    A_bc4096=QWEN["H"] * QWEN["dh"] * 4096 * WEIGHT_BOUND,
                    limbs4=site_o_table(QWEN["H"] * QWEN["dh"], (2048, 4096), 4),
                    limbs5=site_o_table(QWEN["H"] * QWEN["dh"], (2048, 4096), 5)),
        fc_row_max=dict(fc_b2047_off2048=fc_row_max(2047, 2048), fcv_b4095_off4096=fc_row_max(4095, 4096),
                        fl_shape_13bit_off4096=fc_row_max(4095, 4096)),
        layouts=[layout_table(name, bv) for name in ("legacy-2047", "narrow-1665", "wide33") for bv in (2047, 4095)],
    )
    return out


if __name__ == "__main__":
    if len(sys.argv) == 3 and sys.argv[1] == "report":
        dst = Path(sys.argv[2])
        if dst.exists():
            sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
        dst.write_text(json.dumps(report(), indent=1) + "\n")
        print("wrote", dst.name)
    else:
        sys.exit(__doc__)
