#!/usr/bin/env python3
"""Diagnostic D1 of experiments/20261129-238-qwen-m3a1-layer17 (PREREG amendment A2): X2 repeated with the shared chain's own reason.
Written once, with its UTC start time. Usage: run_diagnostic.py <ql17.bin> <stock M.i32> <abl M.i32> <runs_dir>"""
import datetime, json, subprocess, sys, time
from pathlib import Path


def main():
    ql, Ms, Ma, runs = sys.argv[1], sys.argv[2], sys.argv[3], Path(sys.argv[4])
    out = runs / "D1-X2-shared-part-reason.json"
    if out.exists():
        raise SystemExit("refusing to overwrite " + out.name)
    start = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    t0 = time.time()
    r = subprocess.run(["taskset", "-c", "0-1", ql, "regrind-why", Ma, Ms, "X2-abl-cells-bound-to-stock-name"], capture_output=True, text=True, timeout=1800)
    rec = dict(start_utc=start, args=["ql17.bin", "regrind-why", "M.i32 (abl)", "M.i32 (stock)", "X2-abl-cells-bound-to-stock-name"], exit=r.returncode,
               wall_s=round(time.time() - t0, 3), stdout=r.stdout.strip().splitlines(), stderr_tail=r.stderr.strip().splitlines()[-5:])
    out.write_text(json.dumps(rec, indent=1) + "\n")
    print("\n".join(rec["stdout"]))


if __name__ == "__main__":
    main()
