#!/usr/bin/env python3
"""Post hoc, descriptive (PREREG Amendment A3): is the rule's clamp count on PR #206's eight held-out prompts
already implied by committed numbers?

An entry x of a tensor clamps under (clamp CL, exponent E) iff |RNE(x 2^E)| > CL. For an odd CL a tie at CL + 1/2
rounds to the even CL + 1, so this is |x| >= (CL + 1/2) / 2^E: a threshold in real units, compared here as an exact
fraction. If the rule's threshold is at or above the threshold of an arm that PR #206 ran with frozen scales, then
every entry that would clamp under the rule also clamped in that arm, on the same inputs.

What is taken from PR #206, and only this: the clamped entries it reports (runs/locations.json, `clamped_entries`,
the five locations already seen and disclosed). That the list is complete (1 entry in arm C2047, 4 in arm C1665,
over all 16 layers and 8 prompts) and that PR #206 used PR #178's exponents unchanged (its validity check V3) are
PR #206's own statements (its RESULTS.md section 2); they are relied on here, not re-derived.

Reads committed files only. Runs no model. No verdict depends on it.

  implied_clamps.py <pr178 runs dir> <pr206 locations.json> <describe.json> <out.json>     (writes once)
"""
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

ARMS = {"C2047": 2047, "C1665": 1665}
PR206_REPORTED = {"C2047": 1, "C1665": 4}   # experiments/20261114-204-int-attn-heldout/RESULTS.md section 2
ATT_LAYERS = tuple(range(3, 64, 4))
TENSORS = ("q", "k", "v")


def threshold(cl, E):
    """The smallest |x| that clamps under (cl, E), as an exact fraction. cl must be odd (see the docstring)."""
    if cl % 2 != 1:
        raise ValueError("threshold() is written for an odd clamp")
    return (Fraction(cl) + Fraction(1, 2)) / Fraction(2) ** E


def run(runs178, locations, describe_json):
    L = {}
    for line in (Path(runs178) / "layers.jsonl").read_text().splitlines():
        if line.strip():
            r = json.loads(line)
            L[(r["arm"], r["layer"])] = r
    desc = json.loads(Path(describe_json).read_text())
    entries = json.loads(Path(locations).read_text())["clamped_entries"]
    listed = {a: sum(e["count"] for e in entries if e["arm"] == a) for a in ARMS}
    if listed != PR206_REPORTED:
        raise AssertionError("location list %s differs from PR #206's reported totals %s" % (listed, PR206_REPORTED))
    fits = {(c["arm"], c["layer"], c["prompt"], c["tensor"], c["head"]): c["covered"]
            for c in desc["check_pr206_clamp_locations"]}
    out = dict(t_start=time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
               note="post hoc, descriptive; exact fractions of committed numbers; nothing measured; holds for the "
                    "same inputs only (the same eight prompts through the same reference forward); relies on PR "
                    "#206's statements that its clamp list is complete and its exponents were PR #178's",
               pr206_clamped_entries_listed=listed, layouts={})
    for name, cl in desc["rule"]["clamps"].items():
        tab = desc["rule"]["exponents"][name]
        res = {}
        for arm, acl in ARMS.items():
            below = {t: [] for t in TENSORS}
            for l in ATT_LAYERS:
                r, a = tab[str(l)], L[(arm, l)]
                for t, rcl in (("q", cl["qk"]), ("k", cl["qk"]), ("v", cl["v"])):
                    if not threshold(rcl, r["E" + t]) >= threshold(acl, a["E" + t]):
                        below[t].append(l)
            dominated = not any(below.values())
            ent = []
            for e in entries:
                if e["arm"] == arm:
                    cov = fits[(e["arm"], e["layer"], e["prompt"], e["tensor"], e["head"])][name]
                    ent.append(dict(layer=e["layer"], prompt=e["prompt"], tensor=e["tensor"], head=e["head"],
                                    count=e["count"], fits_rule=cov["fits"], undecided=cov["undecided"]))
            all_fit = all(x["fits_rule"] and x["count"] == 1 for x in ent)
            res[arm] = dict(layers_where_rule_threshold_is_below_arm=below,
                            rule_clamp_implies_arm_clamp_on_every_layer_and_tensor=dominated,
                            arm_clamped_entries=ent,
                            implied_rule_clamp_count_on_pr206_prompts=(0 if dominated and all_fit else None))
        out["layouts"][name] = res
    return out


if __name__ == "__main__":
    if len(sys.argv) != 5:
        sys.exit(__doc__)
    dst = Path(sys.argv[4])
    if dst.exists():
        sys.exit("REFUSED: %s exists (run files are written once)" % dst.name)
    dst.write_text(json.dumps(run(sys.argv[1], sys.argv[2], sys.argv[3]), indent=1) + "\n")
    print("wrote", dst.name)
