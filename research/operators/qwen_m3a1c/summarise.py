#!/usr/bin/env python3
"""Summary of the registered runs (runs/honest-*.json, runs/case-*.json, each written once by run_registered.py)
into runs/summary.json, or into runs/<name> if a name is given. Refuses to overwrite.
Usage: summarise.py <runs_dir> [name, default summary.json]"""
import json, statistics, sys
from pathlib import Path

EXPECT = {"N": False, "C": True}


def main():
    runs = Path(sys.argv[1])
    out_path = runs / (sys.argv[2] if len(sys.argv) > 2 else "summary.json")
    if out_path.exists():
        raise SystemExit(f"refusing to overwrite {out_path.name}")
    honest, cases = [], {}
    for p in sorted(runs.glob("*.json")):
        if not (p.name.startswith("honest-") or p.name.startswith("case-")):
            continue
        rec = json.loads(p.read_text())
        last = json.loads(rec["stdout"][-1]) if rec["stdout"] else None
        if p.name.startswith("honest"):
            honest.append(dict(last or {}, wall_s=rec["wall_s"], max_rss_kb_time=rec["max_rss_kb_time"], exit=rec["exit"], start_utc=rec["start_utc"]))
        else:
            name = p.name[len("case-"):-len(".json")]
            cases[name] = dict(accepted=last["accepted"] if last else None, admit_why=last["admit_why"] if last else None,
                               trace_why=last["trace_why"] if last else None, lin_why=last["lin_why"] if last else None,
                               expected_accepted=EXPECT[name[0]], exit=rec["exit"], peak_rss_kb=last["peak_rss_kb"] if last else None,
                               start_utc=rec["start_utc"])

    def stat(k):
        v = [h[k] for h in honest]
        return dict(n=len(v), median=statistics.median(v), sd=round(statistics.stdev(v), 4) if len(v) > 1 else 0, min=min(v), max=max(v))
    neg = {k: v for k, v in cases.items() if k[0] == "N"}
    comp = {k: v for k, v in cases.items() if k[0] == "C"}
    out = dict(
        label="measured, unreplicated, one shared loaded host, cores 8-13, research setting (no security level)",
        honest=dict(accepted=sum(bool(h.get("accepted")) for h in honest), n=len(honest),
                    outputs_match_reference=sum(bool(h.get("outputs_match_reference")) for h in honest),
                    prove_s=stat("prove_s"), verify_s=stat("verify_s"), commit_s=stat("commit_s"), wall_s=stat("wall_s"),
                    peak_rss_kb=stat("peak_rss_kb"), trace_proof_bytes=stat("trace_proof_bytes"), lin_proof_bytes=stat("lin_proof_bytes"),
                    fixed=dict((k, honest[0][k]) for k in ("rows_covered", "output_cells", "product_columns_used", "log_length", "relations",
                                                           "table_matrix", "input_length", "lin_own_test_claims"))),
        negative=dict(rejected=sum(v["accepted"] is False and v["exit"] == 0 for v in neg.values()), n=len(neg)),
        completeness=dict(accepted=sum(v["accepted"] is True and v["exit"] == 0 for v in comp.values()), n=len(comp)),
        cases=cases,
        all_cases_as_expected=all(c["accepted"] == c["expected_accepted"] and c["exit"] == 0 for c in cases.values()),
    )
    out_path.write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(dict(honest_accepted=out["honest"]["accepted"], negative=out["negative"], completeness=out["completeness"],
                          all_cases_as_expected=out["all_cases_as_expected"], prove_s=out["honest"]["prove_s"], verify_s=out["honest"]["verify_s"],
                          peak_rss_kb=out["honest"]["peak_rss_kb"])))


if __name__ == "__main__":
    main()
