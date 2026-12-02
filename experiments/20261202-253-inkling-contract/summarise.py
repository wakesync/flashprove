#!/usr/bin/env python3
"""Read runs/run-*.json (written once by run.py) and write runs/summary.json: per-site table of run-1, the
determinism check over all runs, the control table and the preconditions. Adds no metric; applies the registered bars.
Written after run-1..5 existed (disclosed in RESULTS.md)."""
import glob
import json
import os
import sys

d = sys.argv[1]
out = os.path.join(d, "summary.json")
if os.path.exists(out):
    raise SystemExit("refusing to overwrite " + out)
runs = sorted(glob.glob(os.path.join(d, "run-*.json")))
R = [json.load(open(p)) for p in runs]
r0 = R[0]


def sites(x, prefix=""):
    res = []
    for k, v in x.items():
        if isinstance(v, dict) and "mismatches" in v and "kind" in v:
            res.append((prefix + k, v))
        elif isinstance(v, dict):
            res.extend(sites(v, prefix + k + "/"))
    return res


S = sites(r0["fixtures"])
per_fixture = {}
for name, v in S:
    fx = name.split("/")[0]
    f = per_fixture.setdefault(fx, dict(sites=0, exact_sites=0, float_sites=0, entries=0, mismatches=0, max_rel_float=0.0))
    f["sites"] += 1
    f["entries"] += v["n"]
    f["mismatches"] += v["mismatches"]
    if v["kind"] == "float":
        f["float_sites"] += 1
        f["max_rel_float"] = max(f["max_rel_float"], v["max_rel"] or 0.0)
    else:
        f["exact_sites"] += 1
summary = dict(
    runs=[os.path.basename(p) for p in runs], n_runs=len(R),
    utc_starts=[r["utc_start"] for r in R], seconds=[r["seconds"] for r in R],
    fixtures_sha256=[r["fixtures_sha256"] for r in R],
    deterministic=len({r["fixtures_sha256"] for r in R}) == 1,
    verdicts=[r["summary"]["verdict"] for r in R],
    per_fixture=per_fixture,
    n_sites=len(S), n_failing_sites=sum(1 for _, v in S if v["mismatches"] > 0),
    max_rel_float_all=max((v["max_rel"] or 0.0) for _, v in S if v["kind"] == "float"),
    controls={k: v for k, v in r0["controls"].items()},
    n_controls=len(r0["controls"]), n_controls_detected=sum(1 for v in r0["controls"].values() if v["detected"]),
    preconditions=r0["summary"]["preconditions"],
    expected_values=dict(
        F0_ids=r0["fixtures"]["F0"]["stock"]["ids"], F0_n_ids=r0["fixtures"]["F0"]["stock"]["n_ids"],
        F0_rendered_sha256=r0["fixtures"]["F0"]["stock"]["rendered_sha256"],
        F0_rendered_bytes=r0["fixtures"]["F0"]["stock"]["rendered_bytes"],
        F0_pinned_file_sha256=r0["fixtures"]["F0"]["pinned_file_sha256"],
        F1_attempt=r0["fixtures"]["F1"]["attempt"], F1_min_abs_g_minus_u=r0["fixtures"]["F1"]["min_abs_g_minus_u"],
        F2_tie=r0["fixtures"]["F2"]["tie"], F2_int_sel=r0["fixtures"]["F2"]["expected_int_sel"],
        F2_int_w=r0["fixtures"]["F2"]["expected_int_w"], F2_float_sel=r0["fixtures"]["F2"]["expected_float_sel"],
        F3=dict((k, r0["fixtures"]["F3"][k]) for k in ("e_expected", "scaled", "fold_cases_needing_rounding",
                                                         "rne_vs_rha_differ", "rq_vs_rne_differ")),
        F5_n_visits=r0["fixtures"]["F5"]["n_visits"], F5_n_slots=r0["fixtures"]["F5"]["n_slots_expected"],
        F6=dict((k, r0["fixtures"]["F6"][k]) for k in ("F6a_expected", "F6b_expected", "stop_expected", "lo_id", "hi_id", "pad_id", "gen_id")),
    ),
)
same_ids = r0["fixtures"]["F0"]["stock"]["ids"] == r0["fixtures"]["F0"]["edit"]["ids"]
hs = r0["fixtures"]["F0"]["pinned_file_sha256"]
summary["F0_pinned_files_equal_across_revisions"] = {fn: hs["stock"][fn] == hs["edit"][fn] for fn in hs["stock"]}
summary["F0_stock_ids_equal_edit_ids"] = same_ids
summary["verdict"] = "PASS" if (summary["deterministic"] and all(v == "PASS" for v in summary["verdicts"])
                                and summary["n_failing_sites"] == 0
                                and summary["n_controls_detected"] == summary["n_controls"]
                                and all(summary["preconditions"].values())) else "FAIL"
json.dump(summary, open(out, "w"), indent=1, sort_keys=True)
print(json.dumps(dict(verdict=summary["verdict"], deterministic=summary["deterministic"], n_sites=summary["n_sites"],
                      n_failing=summary["n_failing_sites"], controls="%d/%d" % (summary["n_controls_detected"], summary["n_controls"]),
                      max_rel_float_all=summary["max_rel_float_all"], per_fixture=per_fixture,
                      files_equal=summary["F0_pinned_files_equal_across_revisions"])))
