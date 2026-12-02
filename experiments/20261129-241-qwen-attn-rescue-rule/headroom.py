#!/usr/bin/env python3
"""Post hoc, descriptive (PREREG Amendment A2): the headroom the chosen rule actually leaves per layer and tensor.

The registered margin m_t only sets a floor. Because exponents are powers of two, the real headroom of a layer is
CL_t / (mx_t 2^E_t), anywhere from m_t up to just under 2 m_t. This script computes it exactly from PR #178's
committed mx values and the exponents in runs/describe.json, and compares it with the overshoot ratios at the
five clamp locations PR #206 reports (held-out RNE maximum over PR #178's in-sample RNE maximum of the same arm,
layer and tensor). Reads committed files only. No verdict depends on it.

  headroom.py <pr178 runs dir> <pr206 locations.json> <describe.json> <out.json>     (writes once)
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import describe as D  # noqa: E402


def headroom(mx, E, cl):
    """CL / (mx 2^E) as an exact fraction: how far above the in-sample maximum an entry may go before it clamps
    (up to the half-unit of rounding)."""
    return Fraction(cl) / (Fraction(mx) * Fraction(2) ** E)


def run(runs, locations, describe_json):
    L, C, P, prompts = D.load(runs)
    desc = json.loads(Path(describe_json).read_text())
    over = []
    for e in json.loads(Path(locations).read_text())["clamped_entries"]:
        ins = L[(e["arm"], e["layer"])][e["tensor"] + "_maxw"]
        over.append(dict(arm=e["arm"], layer=e["layer"], tensor=e["tensor"], prompt=e["prompt"],
                         heldout_rne=e["max_abs_rne"], insample_rne=ins, ratio=e["max_abs_rne"] / ins,
                         ratio_exact=[e["max_abs_rne"], ins]))
    worst = {t: max([Fraction(*o["ratio_exact"]) for o in over if o["tensor"] == t], default=None) for t in D.TENSORS}
    margins = {t: Fraction(*desc["margins"][t]) for t in D.TENSORS}
    out = dict(t_start=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               note="post hoc, descriptive; PR #206's five reported clamp locations were seen before registration",
               seen_overshoots=over,
               worst_seen_overshoot={t: (None if w is None else float(w)) for t, w in worst.items()},
               margin={t: float(m) for t, m in margins.items()},
               margin_covers_worst_seen={t: (None if worst[t] is None else bool(margins[t] >= worst[t]))
                                         for t in D.TENSORS},
               layouts={})
    for name, (cl_qk, cl_v) in D.RULE_LAYOUTS.items():
        tab = desc["rule"]["exponents"][name]
        rows, below = {}, {t: [] for t in D.TENSORS}
        for l in D.ATT_LAYERS:
            rec, r = L[("C2047", l)], tab[str(l)]
            h = dict(q=headroom(rec["mx_q"], r["Eq"], cl_qk), k=headroom(rec["mx_k"], r["Ek"], cl_qk),
                     v=headroom(rec["mx_v"], r["Ev"], cl_v))
            rows[l] = dict(headroom={t: float(h[t]) for t in D.TENSORS},
                           v_bits_gained_vs_C2047=r["Ev"] - rec["Ev"],
                           q_bits_lost_vs_C2047=rec["Eq"] - r["Eq"], k_bits_lost_vs_C2047=rec["Ek"] - r["Ek"])
            for t in D.TENSORS:
                if h[t] < margins[t]:
                    raise AssertionError("headroom under the registered margin: layer %d %s" % (l, t))
                if worst[t] is not None and h[t] < worst[t]:
                    below[t].append(l)
        out["layouts"][name] = dict(
            per_layer=rows, layers_with_headroom_below_worst_seen=below,
            v_bits_gained_layers=[l for l in D.ATT_LAYERS if rows[l]["v_bits_gained_vs_C2047"] > 0],
            v_bits_not_gained_layers=[l for l in D.ATT_LAYERS if rows[l]["v_bits_gained_vs_C2047"] <= 0],
            min_headroom={t: min(rows[l]["headroom"][t] for l in D.ATT_LAYERS) for t in D.TENSORS})
    return out


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    dst = Path(sys.argv[4])
    if dst.exists():
        sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
    dst.write_text(json.dumps(run(sys.argv[1], sys.argv[2], sys.argv[3]), indent=1) + "\n")
    print("wrote", dst.name)
