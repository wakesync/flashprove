#!/usr/bin/env python3
"""Issue #241: describe the failing attention layers from PR #178's committed in-sample records, apply the
registered decision procedure, and compute the chosen rule's exponent table and the registered prediction.

Reads only committed files. Runs no model. Definitions D1, D2, D3, the decision procedure, the margin rule and the
prediction formula are in PREREG.md and are implemented here as written there.

  describe.py run <pr178 runs dir> <pr206 locations.json> <out.json>   the registered run (writes once)
"""
import json
import statistics
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import n4_arith as A  # noqa: E402

ARMS = {"C2047": 2047, "C1665": 1665}
ATT_LAYERS = tuple(range(3, 64, 4))
NH, NKV = 24, 4
GRID = (Fraction(1), Fraction(9, 8), Fraction(5, 4), Fraction(3, 2), Fraction(2))
BAR = 0.01
TENSORS = ("q", "k", "v")
# name: (q/k clamp, value clamp). The score digit and kFD of each layout are in n4_arith.LAYOUTS.
RULE_LAYOUTS = {"narrow-1665": (1665, 4095), "wide33": (2047, 4095)}


class RecordError(Exception):
    pass


def read_jsonl(path):
    return [json.loads(x) for x in Path(path).read_text().splitlines() if x.strip()]


def load(runs, layers=ATT_LAYERS, n_prompts=10, nh=NH):
    """Load and validate layers.jsonl, cells.jsonl, prompt-rows.jsonl. Refuses anything but the full product."""
    runs = Path(runs)
    L, C, P = {}, {}, {}
    for r in read_jsonl(runs / "layers.jsonl"):
        key = (r["arm"], r["layer"])
        if key[0] not in ARMS or key[1] not in layers or key in L:
            raise RecordError("unexpected or duplicate layer record %r" % (key,))
        if r["clamp"] != ARMS[key[0]]:
            raise RecordError("clamp mismatch in %r" % (key,))
        L[key] = r
    if set(L) != {(a, l) for a in ARMS for l in layers}:
        raise RecordError("layer records are not the full product")
    for r in read_jsonl(runs / "prompt-rows.jsonl"):
        key = (r["arm"], r["layer"], r["prompt"])
        if key[:2] not in L or key in P:
            raise RecordError("unexpected or duplicate prompt row %r" % (key,))
        P[key] = r
    prompts = sorted({k[2] for k in P})
    if len(prompts) != n_prompts or set(P) != {(a, l, p) for a in ARMS for l in layers for p in prompts}:
        raise RecordError("prompt rows are not the full product")
    for r in read_jsonl(runs / "cells.jsonl"):
        key = (r["arm"], r["layer"], r["prompt"], r["head"])
        if key[:3] not in P or not (0 <= r["head"] < nh) or key in C:
            raise RecordError("unexpected or duplicate cell %r" % (key,))
        if not (r["rel_y"] > 0):
            raise RecordError("rel_y not positive in %r" % (key,))
        C[key] = r["rel_y"]
    if len(C) != len(P) * nh:
        raise RecordError("cells are not the full product")
    return L, C, P, prompts


def exps(rec):
    return dict(q=rec["Eq"], k=rec["Ek"], v=rec["Ev"])


def d1(L, C, P, prompts, layers=ATT_LAYERS, nh=NH, nkv=NKV):
    """D1: occupancy and exponent per tensor, median rel_y per key-value group and per prompt (arm C2047)."""
    out = {}
    per = nh // nkv
    for l in layers:
        rec = L[("C2047", l)]
        groups, counts = [], []
        for g in range(nkv):
            xs = [C[("C2047", l, p, h)] for p in prompts for h in range(g * per, (g + 1) * per)]
            groups.append(statistics.median(xs))
            counts.append(sum(x > BAR for x in xs))
        byp = {p: statistics.median([C[("C2047", l, p, h)] for h in range(nh)]) for p in prompts}
        allx = [C[("C2047", l, p, h)] for p in prompts for h in range(nh)]
        out[l] = dict(
            E=exps(rec), sh=rec["sh"],
            maxw={t: rec[t + "_maxw"] for t in TENSORS},
            occupancy={t: rec[t + "_maxw"] / 2047 for t in TENSORS},
            median=statistics.median(allx), over_bar=sum(x > BAR for x in allx), n=len(allx),
            group_median=groups, group_over_bar=counts, group_n=per * len(prompts),
            prompt_median=byp, prompt_median_min=min(byp.values()), prompt_median_max=max(byp.values()),
            passes=statistics.median(allx) <= BAR)
    return out


def d2(L, C, prompts, layers=ATT_LAYERS, nh=NH):
    """D2: per layer, which exponents differ between the arms and the median per-cell ratio C1665 / C2047."""
    per_layer, cls = {}, {t: [] for t in TENSORS}
    for l in layers:
        a, b = exps(L[("C2047", l)]), exps(L[("C1665", l)])
        diff = {t: a[t] - b[t] for t in TENSORS}
        nz = [t for t in TENSORS if diff[t] != 0]
        if not nz:
            kind = "same"
        elif len(nz) == 1 and diff[nz[0]] == 1:
            kind = nz[0] + "-only"
        else:
            kind = "mixed"
        rs = [C[("C1665", l, p, h)] / C[("C2047", l, p, h)] for p in prompts for h in range(nh)]
        rho = statistics.median(rs)
        per_layer[l] = dict(diff=diff, kind=kind, rho=rho, ratio_min=min(rs), ratio_max=max(rs), n=len(rs),
                            sh_2047=L[("C2047", l)]["sh"], sh_1665=L[("C1665", l)]["sh"])
        if kind.endswith("-only"):
            cls[kind[0]].append((l, rho))
    summary = {}
    for t in TENSORS:
        if cls[t]:
            summary[t] = dict(layers=[l for l, _ in cls[t]], rho_min=min(r for _, r in cls[t]),
                              rho_max=max(r for _, r in cls[t]))
        else:
            summary[t] = None
    return per_layer, summary


def d3(P, prompts, layers=ATT_LAYERS):
    """D3: leave-one-prompt-out overshoot per tensor, exact fractions of the committed RNE maxima (arm C2047)."""
    out = {}
    for t in TENSORS:
        best = None
        for l in layers:
            w = {p: P[("C2047", l, p)][t + "_maxw"] for p in prompts}
            for p in prompts:
                rest = max(w[x] for x in prompts if x != p)
                f = Fraction(w[p], rest)
                if best is None or f > best[0]:
                    best = (f, l, p, w[p], rest)
        f, l, p, num, den = best
        out[t] = dict(r=[f.numerator, f.denominator], r_float=float(f), layer=l, prompt=p, maxw=num, rest_max=den)
    return out


def margin_of(r: Fraction):
    """The smallest grid element >= r, or None if r > 2 (margin rule not available)."""
    for m in GRID:
        if m >= r:
            return m
    return None


def decide(summary):
    """Decision procedure steps 1 and 2."""
    have = {t: s["rho_min"] for t, s in summary.items() if s}
    if not have:
        return dict(bottleneck=None, primary=None, alternative=None, note="no t-only layer in any class")
    bott = max(have, key=lambda t: have[t])
    if bott == "v":
        return dict(bottleneck="v", primary="V13", alternative="PKV", rho_min=have)
    if bott == "q":
        return dict(bottleneck="q", primary="HQ", alternative="V13", rho_min=have)
    return dict(bottleneck="k", primary=None, alternative=None, rho_min=have,
                note="none of the issue's four candidates addresses k")


def rule_table(L, margins, cl_qk, cl_v, layers=ATT_LAYERS):
    """The rule's exponents per layer: largest E with m_t * mx_t * 2^E <= CL_t (exact rationals from the committed
    mx), then PR #176's sh rule."""
    out = {}
    for l in layers:
        rec = L[("C2047", l)]
        Eq = A.fit_exponent(Fraction(rec["mx_q"]), cl_qk, margins["q"])
        Ek = A.fit_exponent(Fraction(rec["mx_k"]), cl_qk, margins["k"])
        Ev = A.fit_exponent(Fraction(rec["mx_v"]), cl_v, margins["v"])
        Eq2, sh, adj = A.sh_rule(Eq, Ek)
        out[l] = dict(Eq=Eq2, Ek=Ek, Ev=Ev, sh=sh, Eq_fit=Eq, adjust=adj)
    return out


def predict(d1row, rule, summary):
    """The registered prediction for one layer. None if a needed one-bit ratio does not exist."""
    E = d1row["E"]
    f = d1row["median"]
    for t, key in (("q", "Eq"), ("k", "Ek")):
        lost = max(0, E[t] - rule[key])
        if lost:
            if not summary[t]:
                return None
            f *= summary[t]["rho_max"] ** lost
    gain = rule["Ev"] - E["v"]
    if gain:
        if not summary["v"]:
            return None
        f *= summary["v"]["rho_min"] ** (-gain) if gain > 0 else summary["v"]["rho_max"] ** (-gain)
    return f


def check_206(locations_path, L, tables):
    """The five clamp locations PR #206 reports, against each layout's rule exponents. A check, never a fit."""
    rows = []
    for e in json.loads(Path(locations_path).read_text())["clamped_entries"]:
        t, l = e["tensor"], e["layer"]
        E_arm = L[(e["arm"], l)]["E" + t]
        row = dict(arm=e["arm"], layer=l, prompt=e["prompt"], tensor=t, head=e["head"], rne_at_arm=e["max_abs_rne"],
                   E_arm=E_arm, covered={})
        for name, tab in tables.items():
            E_rule = tab[l]["E" + t]
            cl = RULE_LAYOUTS[name][1] if t == "v" else RULE_LAYOUTS[name][0]
            # the committed integer is RNE(x 2^E_arm), so |x| 2^E_rule lies within 2^(E_rule - E_arm) / 2 of this
            centre = Fraction(e["max_abs_rne"]) * Fraction(2) ** (E_rule - E_arm)
            slack = Fraction(2) ** (E_rule - E_arm) / 2
            row["covered"][name] = dict(E_rule=E_rule, clamp=cl, value_at_rule=float(centre), slack=float(slack),
                                        fits=bool(centre + slack <= cl),
                                        undecided=bool(centre - slack <= cl < centre + slack))
        rows.append(row)
    return rows


def run(runs, locations, layers=ATT_LAYERS):
    L, C, P, prompts = load(runs, layers)
    D1 = d1(L, C, P, prompts, layers)
    D2, summary = d2(L, C, prompts, layers)
    D3 = d3(P, prompts, layers)
    dec = decide(summary)
    margins = {t: margin_of(Fraction(*D3[t]["r"])) for t in TENSORS}
    out = dict(t_start=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               note="computed from PR #178's committed in-sample records; nothing here is a measurement of the rule",
               prompts=prompts, D1=D1, D2=D2, D2_summary=summary, D3=D3, decision=dec,
               margins={t: (None if m is None else [m.numerator, m.denominator]) for t, m in margins.items()})
    if dec["primary"] != "V13" or any(m is None for m in margins.values()):
        out["rule"] = None
        out["B"] = dict(verdict="NOT EVALUATED", reason="primary is not V13 or a margin is not available")
        return out
    tables, preds, B = {}, {}, {}
    for name, (cl_qk, cl_v) in RULE_LAYOUTS.items():
        tab = rule_table(L, margins, cl_qk, cl_v, layers)
        tables[name] = tab
        pr = {l: predict(D1[l], tab[l], summary) for l in layers}
        preds[name] = pr
        shs = sorted({tab[l]["sh"] for l in layers})
        over = [l for l in layers if pr[l] is None or pr[l] > BAR]
        B[name] = dict(layers_over_bar=over, largest=max((p for p in pr.values() if p is not None), default=None),
                       sh_values=shs, sh_adjusted=[l for l in layers if tab[l]["adjust"]],
                       verdict="PASS" if not over else "FAIL")
    out["rule"] = dict(name="V13", clamps={k: dict(qk=v[0], v=v[1]) for k, v in RULE_LAYOUTS.items()}, exponents=tables)
    out["prediction"] = preds
    out["B"] = dict(primary_layout="narrow-1665", verdict=B["narrow-1665"]["verdict"], by_layout=B)
    out["check_pr206_clamp_locations"] = check_206(locations, L, tables)
    return out


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "run":
        dst = Path(sys.argv[4])
        if dst.exists():
            sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
        res = run(sys.argv[2], sys.argv[3])
        dst.write_text(json.dumps(res, indent=1) + "\n")
        print("wrote", dst.name, "decision", res["decision"].get("primary"), "B", res["B"]["verdict"])
    else:
        sys.exit(__doc__)
