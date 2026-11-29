#!/usr/bin/env python3
"""Summary of the registered runs (each written once by run_registered.py) into <runs_dir>/summary.json.
Usage: summarise.py <runs_dir>"""
import json, statistics, sys
from pathlib import Path

FIXED = ("matrix", "k_col", "units", "part_log", "units_fault", "lines_fault", "wf_fault", "lin_fault", "first_plan_refused",
         "bytes_lookup_covers_all_rows", "table_rows", "table_ell", "table_log_n", "lookups", "pending_claims", "multiplicities", "index_mask")


def load(p):
    rec = json.loads(p.read_text())
    last = json.loads(rec["stdout"][-1]) if rec["stdout"] else {}
    return rec, last


def main():
    runs = Path(sys.argv[1])
    honest, hostile, complete, shape = [], {}, {}, None
    for p in sorted(runs.glob("*.json")):
        if p.name == "summary.json":
            continue
        rec, last = load(p)
        row = dict(file=p.name, start_utc=rec["start_utc"], exit=rec["exit"], wall_s=rec["wall_s"], max_rss_kb_time=rec["max_rss_kb_time"])
        if p.name == "shape.json":
            shape = dict(row, **last)
        elif p.name.startswith("honest-"):
            honest.append(dict(row, **last))
        elif p.name.startswith("hostile-"):
            # Three different outcomes, never added together:
            #   not_served            form (a): the honest prover code returns without a proof
            #   rejected_by_verifier  form (b): a complete proof exists and the verifier rejects it
            #   prover_stopped        form (c): the prover program ends at its own check, no proof exists
            if rec["exit"] != 0 and not rec["stdout"]:
                outcome = "prover_stopped"
            elif last.get("accepted") is True:
                outcome = "ACCEPTED"
            elif last.get("served") is False:
                outcome = "not_served"
            elif last.get("served") is True and last.get("accepted") is False:
                outcome = "rejected_by_verifier"
            else:
                outcome = "unclear"
            hostile[p.stem[len("hostile-"):]] = dict(row, case=last.get("case"), form=p.stem[-1], outcome=outcome, served=last.get("served"), accepted=last.get("accepted"),
                                                      why=last.get("why"), stderr_tail=rec.get("stderr_tail") if outcome == "prover_stopped" else None,
                                                      proof_bytes=last.get("proof_bytes"), peak_rss_kb=last.get("peak_rss_kb"))
        elif p.name.startswith("complete-"):
            complete[p.stem[len("complete-"):]] = dict(row, case=last.get("case"), served=last.get("served"), accepted=last.get("accepted"), why=last.get("why"),
                                                        peak_rss_kb=last.get("peak_rss_kb"))

    def stat(f):
        v = [f(h) for h in honest]
        return dict(n=len(v), median=statistics.median(v), sd=round(statistics.stdev(v), 4) if len(v) > 1 else 0, min=min(v), max=max(v)) if v else None
    out = dict(
        label="measured, unreplicated, one shared host, single-threaded runs",
        shape=shape,
        honest=dict(accepted=sum(bool(h.get("accepted")) for h in honest), n=len(honest),
                    pending_claims_agree=sum(bool(h.get("pending_claims_agree")) for h in honest),
                    commit_s=stat(lambda h: h["commit_s"]), prove_s=stat(lambda h: h["prove_s"]), verify_s=stat(lambda h: h["verify_s"]),
                    wall_s=stat(lambda h: h["wall_s"]), peak_rss_kb=stat(lambda h: h["peak_rss_kb"]),
                    proof_bytes=stat(lambda h: sum(h["proof_bytes"].values())), first_chain_bytes=stat(lambda h: h["proof_bytes"]["first"]),
                    fixed={k: honest[0][k] for k in FIXED} if honest else None,
                    files=[h["file"] for h in honest]),
        hostile=hostile,
        hostile_outcomes={o: sorted(k for k, c in hostile.items() if c["outcome"] == o) for o in ("not_served", "rejected_by_verifier", "prover_stopped", "ACCEPTED", "unclear")},
        hostile_n=len(hostile),
        hostile_accepted=[k for k, c in hostile.items() if c["accepted"]],
        complete=complete,
        complete_accepted=sum(bool(c["accepted"]) for c in complete.values()), complete_n=len(complete),
    )
    (runs / "summary.json").write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(dict(honest=[out["honest"]["accepted"], out["honest"]["n"]], hostile_outcomes={k: len(v) for k, v in out["hostile_outcomes"].items()},
                          hostile_accepted=out["hostile_accepted"], complete=[out["complete_accepted"], out["complete_n"]],
                          prove_s=out["honest"]["prove_s"], verify_s=out["honest"]["verify_s"], peak_rss_kb=out["honest"]["peak_rss_kb"])))


if __name__ == "__main__":
    main()
