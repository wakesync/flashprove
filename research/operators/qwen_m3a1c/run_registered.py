#!/usr/bin/env python3
"""Registered runs of experiments/20261129-229-qwen-m3a1-inproj (PREREG.md): 5 honest proofs (prover seeds 1..5),
the 9 negative tests and the 2 completeness cases (prover seed 1), on head 0's REAL table and the registered
public input, as prepare_input.py real wrote them.

Each run's output goes to its own file under the runs directory, written once (refuses to overwrite), with its
UTC start time. A run is stopped after 600 s (the registered limit).
Usage: run_registered.py <qm3a1c.bin> <data_dir with M.i32, a.i32, ref.i64> <runs_dir> [cores, default 8-13]
       run_registered.py <qm3a1c.bin> <data_dir> <runs_dir> <cores> a2
           only the case that amendment A2 added after the 16 runs above (N6), prover seed 1
"""
import json, subprocess, sys, time
from pathlib import Path

CASES = ["N1a-output-off-by-one-v-from-trace", "N1b-output-off-by-one-v-from-table", "N2a-weight-changed-other-key",
         "N2b-weight-changed-registered-key", "N3a-input-changed-after-the-proof", "N3b-proof-bound-to-changed-input",
         "N4a-x-out-of-class-claim-true", "N4b-rem-out-of-class-claim-true", "N5-input-out-of-class",
         "C1-x-at-class-maximum", "C2-x-at-class-minimum"]
A2_CASES = ["N6-output-off-by-one-W-fitted"]


def one(binary, data, cores, args, out):
    if out.exists():
        raise SystemExit(f"refusing to overwrite {out.name}")
    start = time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime())
    t0 = time.time()
    cmd = ["taskset", "-c", cores, "/usr/bin/time", "-v", binary, str(data / "M.i32"), str(data / "a.i32"), str(data / "ref.i64")] + args
    try:
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=600)
        code, stdout, stderr = r.returncode, r.stdout, r.stderr
    except subprocess.TimeoutExpired as e:
        code, stdout, stderr = "stopped after 600 s", (e.stdout or b"").decode(), (e.stderr or b"").decode()
    rss = [l for l in stderr.splitlines() if "Maximum resident set size" in l]
    rec = dict(start_utc=start, args=args, exit=code, wall_s=round(time.time() - t0, 3), stdout=stdout.strip().splitlines(),
               max_rss_kb_time=int(rss[0].split()[-1]) if rss else None,
               stderr_tail=[l for l in stderr.splitlines() if "FAIL" in l or "rounds:" in l])
    out.write_text(json.dumps(rec, indent=1) + "\n")
    last = json.loads(rec["stdout"][-1]) if rec["stdout"] else {}
    print(out.name, "exit", code, "accepted", last.get("accepted"), "|", last.get("admit_why"), "|", last.get("trace_why"), "|", last.get("lin_why"), flush=True)


def main():
    binary, data, runs = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    cores = sys.argv[4] if len(sys.argv) > 4 else "8-13"
    runs.mkdir(parents=True, exist_ok=True)
    if len(sys.argv) > 5:
        if sys.argv[5] != "a2":
            raise SystemExit("fifth argument: a2")
        for c in A2_CASES:
            one(binary, data, cores, ["case", c, "1"], runs / f"case-{c}.json")
        return
    for s in range(1, 6):
        one(binary, data, cores, ["honest", str(s)], runs / f"honest-seed{s}.json")
    for c in CASES:
        one(binary, data, cores, ["case", c, "1"], runs / f"case-{c}.json")


if __name__ == "__main__":
    main()
