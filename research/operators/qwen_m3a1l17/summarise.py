#!/usr/bin/env python3
"""Summary of the registered runs of experiments/20261129-238-qwen-m3a1-layer17 into <runs_dir>/summary.json (refuses to overwrite).
Usage: summarise.py <runs_dir>"""
import json, statistics, sys
from pathlib import Path


def last(p):
    rec = json.loads(p.read_text())
    return rec, json.loads(rec["stdout"][-1])


def stat(v):
    return dict(n=len(v), median=statistics.median(v), sd=round(statistics.stdev(v), 4) if len(v) > 1 else 0, min=min(v), max=max(v))


def main():
    runs = Path(sys.argv[1]); out_p = runs / "summary.json"
    if out_p.exists():
        raise SystemExit("refusing to overwrite summary.json")
    out = dict(label="measured, unreplicated, one shared host, cores 0-1, single-threaded runs")
    for tag in ("stock", "abl"):
        honest = [last(runs / f"{tag}-honest-seed{s}.json") for s in range(1, 6)]
        h = [dict(o, wall_s=r["wall_s"]) for r, o in honest]
        cases = {}
        for p in sorted(runs.glob(f"{tag}-case-*.json")):
            r, o = last(p)
            exp = o["case"][0] == "C"
            cases[o["case"]] = dict(accepted=o["accepted"], expected_accepted=exp, trace_why=o["trace_why"], lin_why=o["lin_why"], exit=r["exit"], peak_rss_kb=o["peak_rss_kb"])
        out[tag] = dict(honest_accepted=sum(x["accepted"] for x in h), honest_n=len(h),
                        commit_s=stat([x["commit_s"] for x in h]), prove_s=stat([x["prove_s"] for x in h]), verify_s=stat([x["verify_s"] for x in h]),
                        peak_rss_kb=stat([x["peak_rss_kb"] for x in h]), trace_proof_bytes=stat([x["trace_proof_bytes"] for x in h]),
                        lin_proof_bytes=stat([x["lin_proof_bytes"] for x in h]), cases=cases,
                        cases_as_expected=sum(c["accepted"] == c["expected_accepted"] and c["exit"] == 0 for c in cases.values()), cases_n=len(cases))
    x = {}
    for n in ("X1-abl-proof-stock-key", "X2-abl-cells-bound-to-stock-name", "X3-stock-proof-abl-key"):
        r, o = last(runs / f"{n}.json")
        x[n] = dict(accepted=o["accepted"], trace_accepted=o["trace_accepted"], trace_why=o["trace_why"], lin_accepted=o["lin_accepted"], lin_why=o["lin_why"], exit=r["exit"], peak_rss_kb=o["peak_rss_kb"])
    out["cross"] = x
    k = {}
    for n in ("K0-stock-twice-coin4242", "K1-stock-vs-abl-coin4242"):
        r, o = last(runs / f"{n}.json")
        k[n] = dict(roots_equal=o["roots_equal"], exit=r["exit"])
    out["keys"] = k
    out["all_as_expected"] = bool(out["stock"]["honest_accepted"] == 5 and out["abl"]["honest_accepted"] == 5
                                  and out["stock"]["cases_as_expected"] == out["stock"]["cases_n"] == 11
                                  and out["abl"]["cases_as_expected"] == out["abl"]["cases_n"] == 11
                                  and not any(v["accepted"] for v in x.values()) and k["K0-stock-twice-coin4242"]["roots_equal"]
                                  and not k["K1-stock-vs-abl-coin4242"]["roots_equal"])
    out_p.write_text(json.dumps(out, indent=1) + "\n")
    print(json.dumps(dict(all_as_expected=out["all_as_expected"], stock_prove=out["stock"]["prove_s"], abl_prove=out["abl"]["prove_s"])))


if __name__ == "__main__":
    main()
