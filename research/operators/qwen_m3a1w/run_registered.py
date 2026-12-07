#!/usr/bin/env python3
"""Registered runs of experiments/20261129-237-qwen-wf-head-table (PREREG.md) on head 0's REAL table M.i32
(built by research/operators/qwen_m3a1/prepare.py real; its SHA-256 is checked here against the merged
experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json before anything runs).

Each run's output goes to its own file under the runs directory, written once (refuses to overwrite), with
its UTC start time.

Usage: run_registered.py <qm3a1w.bin> <M.i32> <runs_dir> <batch> [cores]
  batch: shape | honest | hostile | complete
  cores: a taskset list (default 6-7); each run is single-threaded
"""
import datetime, hashlib, json, subprocess, sys, time
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
MERGED = ROOT / "experiments/20261121-229-qwen-m3a1-weight-side/runs/weights-head0.json"

BATCHES = {
    "shape": [("shape", ["shape"])],
    "honest": [(f"honest-seed{s}", ["honest", str(s)]) for s in range(1, 6)],
    "hostile": [(f"hostile-{h}-{form}", ["hostile", h, form]) for h in ("H1", "H2", "H3", "H4", "H5") for form in ("a", "b", "c")],
    "complete": [(f"complete-{c}", ["complete", c]) for c in ("C1", "C2", "C3", "C4")],
}


def one(binary, M, sha, args, out, cores):
    if out.exists():
        raise SystemExit(f"refusing to overwrite {out.name}")
    start = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    t0 = time.time()
    r = subprocess.run(["taskset", "-c", cores, "/usr/bin/time", "-v", binary, M] + args, capture_output=True, text=True, timeout=3000)
    rss = [l for l in r.stderr.splitlines() if "Maximum resident set size" in l]
    rec = dict(start_utc=start, args=args, input_M_i32_sha256=sha, cores=cores, exit=r.returncode, wall_s=round(time.time() - t0, 3),
               stdout=r.stdout.strip().splitlines(), max_rss_kb_time=int(rss[0].split()[-1]) if rss else None,
               stderr_tail=[l for l in r.stderr.splitlines() if not l.startswith("\t")][-6:])
    out.write_text(json.dumps(rec, indent=1) + "\n")
    last = json.loads(rec["stdout"][-1]) if rec["stdout"] else {}
    print(out.name, "exit", r.returncode, "served", last.get("served"), "accepted", last.get("accepted"), "|", last.get("why"), flush=True)


def main():
    binary, M, runs, batch = sys.argv[1], sys.argv[2], Path(sys.argv[3]), sys.argv[4]
    cores = sys.argv[5] if len(sys.argv) > 5 else "6-7"
    sha = hashlib.sha256(Path(M).read_bytes()).hexdigest()
    want = json.loads(MERGED.read_text())["M_i32_sha256"]
    if sha != want:
        raise SystemExit(f"STOP: M.i32 sha256 {sha} is not the merged {want}")
    runs.mkdir(parents=True, exist_ok=True)
    for name, args in BATCHES[batch]:
        one(binary, M, sha, args, runs / f"{name}.json", cores)


if __name__ == "__main__":
    main()
