#!/usr/bin/env python3
"""Registered runs of experiments/20261129-238-qwen-m3a1-layer17 (PREREG.md, amendment A1).

Each run's output goes to its own file under <runs_dir>, written once (refuses to overwrite), with its
UTC start time. Run on cores 0-1.
Usage: run_registered.py <group> <qm3a1.bin> <ql17.bin> <stock M.i32> <abl M.i32> <runs_dir>
  group stock: K0, K1, honest seeds 1..5 and PR #231's H1-H6, C1-C3 on the stock table
  group abl:   honest seeds 1..5 and H1-H6, C1-C3 on the abliterated table, then X1, X2, X3
"""
import datetime, json, subprocess, sys, time
from pathlib import Path

CASES = ["H1-other-root-one-tap", "H1b-other-root-same-weights", "H2a-tap-changed-v-from-trace", "H2b-tap-changed-v-from-table",
         "H3-gain-2^50-trace-and-table", "H4-gain-in-class-not-the-tables", "H5-dt-2^17", "H6-table-row0-pad-nonzero",
         "C1-dt-78848", "C2-dt-minus-23424", "C3-dt-2^17-minus-1"]


def one(cmd, out):
    if out.exists():
        raise SystemExit(f"refusing to overwrite {out.name}")
    start = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    t0 = time.time()
    r = subprocess.run(["taskset", "-c", "0-1", "/usr/bin/time", "-v"] + cmd, capture_output=True, text=True, timeout=1800)
    rss = [l for l in r.stderr.splitlines() if "Maximum resident set size" in l]
    rec = dict(start_utc=start, args=[Path(cmd[0]).name] + [Path(c).name if "/" in c else c for c in cmd[1:]], exit=r.returncode,
               wall_s=round(time.time() - t0, 3), stdout=r.stdout.strip().splitlines(),
               max_rss_kb_time=int(rss[0].split()[-1]) if rss else None,
               stderr_tail=[l for l in r.stderr.splitlines() if "FAIL" in l or "REQUIRE" in l][-5:])
    out.write_text(json.dumps(rec, indent=1) + "\n")
    last = json.loads(rec["stdout"][-1]) if rec["stdout"] else {}
    print(out.name, "exit", r.returncode, "accepted", last.get("accepted", last.get("roots_equal")), last.get("trace_why"), "|", last.get("lin_why"), flush=True)


def main():
    group, qm, ql, Ms, Ma, runs = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4], sys.argv[5], Path(sys.argv[6])
    runs.mkdir(parents=True, exist_ok=True)
    if group == "stock":
        one([ql, "keys", Ms, Ms, "4242"], runs / "K0-stock-twice-coin4242.json")
        one([ql, "keys", Ms, Ma, "4242"], runs / "K1-stock-vs-abl-coin4242.json")
        tables = [("stock", Ms)]
    elif group == "abl":
        tables = [("abl", Ma)]
    else:
        raise SystemExit("group: stock | abl")
    for tag, M in tables:
        for s in range(1, 6):
            one([qm, M, "honest", str(s)], runs / f"{tag}-honest-seed{s}.json")
        for c in CASES:
            one([qm, M, "case", c], runs / f"{tag}-case-{c.replace('^', '')}.json")
    if group == "abl":
        one([ql, "cross", Ma, Ms, "X1-abl-proof-stock-key"], runs / "X1-abl-proof-stock-key.json")
        one([ql, "regrind", Ma, Ms, "X2-abl-cells-bound-to-stock-name"], runs / "X2-abl-cells-bound-to-stock-name.json")
        one([ql, "cross", Ms, Ma, "X3-stock-proof-abl-key"], runs / "X3-stock-proof-abl-key.json")


if __name__ == "__main__":
    main()
