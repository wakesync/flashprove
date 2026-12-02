"""Aggregate runs/run-1..5.json into runs/summary.json (written once, refuses to overwrite).
Standard library only. python3 summarise.py"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = [os.path.join(HERE, "runs", "run-%d.json" % i) for i in range(1, 6)]
OUT = os.path.join(HERE, "runs", "summary.json")


def main():
    if os.path.exists(OUT):
        print("refusing to overwrite", OUT)
        sys.exit(2)
    recs = [json.load(open(p)) for p in RUNS]
    hashes = [r["record_sha256"] for r in recs]
    r0 = recs[0]
    s = r0["summary"]
    R = r0["variants"]["R"]
    by_len = {}
    for c in R["coords"]:
        if c["group"].startswith("BANK"):
            k = "%s/%s/row%d" % (c["profile"], c["group"], c["row"])
            by_len[k] = {"y_int": c["y_int"], "oracle": c["oracle"], "err": c["err"], "D": c["D"],
                         "M": c["M"], "sink": c["sink"], "n_legal": c["n_legal"]}
    anchors = [{"profile": c["profile"], "fixture": c["fixture"], "y_int": c["y_int"], "hand": c["anchor"],
                "exact": c["ok_anchor"]} for c in R["coords"] if "anchor" in c]
    out = {
        "experiment": r0["experiment"],
        "runs": [os.path.relpath(p, HERE) for p in RUNS],
        "started_utc": [r["started_utc"] for r in recs],
        "seconds": [r["seconds"] for r in recs],
        "record_sha256": hashes,
        "deterministic": len(set(hashes)) == 1,
        "fixtures_sha256": r0["fixtures_sha256"],
        "table_sha256": r0["table_sha256"],
        "table_guard": r0["table_guard"],
        "width_check": r0["width_check"],
        "oracle_stability_max": r0["oracle_stability_max"],
        "verdict": s["verdict_single_run"] if len(set(hashes)) == 1 else "STOP (nondeterministic)",
        "stop_reasons": s["stop_reasons"],
        "coords": s["coords"], "rows": s["rows"],
        "anchors": anchors, "anchors_exact": s["anchors_exact"],
        "tol_failures_R": R["failed_checks"],
        "first_failing": s["first_failing"]["coord_record"] if s["first_failing"] else None,
        "max_err_by_profile": s["max_err_by_profile"],
        "max_err_by_profile_group": s["max_err_by_profile_group"],
        "bank_rows": by_len,
        "controls": s["controls"],
        "controls_registered_detected": {k: s["controls"][k]["detected_any_failed_check"]
                                         for k in ["C1/DS", "C1/INK", "C2/DS", "C2/INK", "C3/INK"]},
        "c3_ds_note": "constant sink: C3 equals R by construction; its 2 failed checks are R's own BANK-1024 failures; not counted as a detection",
        "min_D_R": s["min_D_R"], "max_abs_N_R": s["max_abs_N_R"],
    }
    with open(OUT, "x") as fh:
        json.dump(out, fh, indent=1, sort_keys=True)
    print(json.dumps({"verdict": out["verdict"], "deterministic": out["deterministic"]}))


if __name__ == "__main__":
    main()
