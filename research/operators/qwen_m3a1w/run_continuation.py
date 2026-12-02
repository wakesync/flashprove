#!/usr/bin/env python3
"""Finish a registered batch that was interrupted from outside (PREREG.md, amendment A2).

run_registered.py runs a whole batch and refuses at the first run file that exists, so after an interruption
it can run nothing more of that batch. This file runs only the cases of the batch that have no file yet, in
the batch's registered order, by calling run_registered.one() unchanged: the function that wrote every other
run file. It never reruns or overwrites a run: it stops before any run unless the files that exist are exactly
the first cases of the batch, and one() itself refuses an existing file.

It writes one record of what it did, once, next to the runs directory and not inside it (summarise.py reads
every .json of the runs directory as a run): <runs_dir>/../continuation-<batch>.json. The record holds file
names and SHA-256 values only.

Usage: run_continuation.py <qm3a1w.bin> <M.i32> <runs_dir> <batch> [cores] [--plan]
  --plan: print what would be kept and what would be run, and run nothing
"""
import datetime, hashlib, json, sys
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import run_registered as reg  # noqa: E402


def sha256(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def now():
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def main():
    argv = [a for a in sys.argv[1:] if a != "--plan"]
    plan = "--plan" in sys.argv[1:]
    binary, M, runs, batch = argv[0], argv[1], Path(argv[2]), argv[3]
    cores = argv[4] if len(argv) > 4 else "6-7"
    record = runs.parent / f"continuation-{batch}.json"
    if record.exists():
        raise SystemExit(f"refusing: {record.name} exists, this batch was continued before")
    cases = reg.BATCHES[batch]
    have = [(runs / f"{name}.json").exists() for name, _ in cases]
    n_kept = sum(have)
    if have != [True] * n_kept + [False] * (len(cases) - n_kept):
        raise SystemExit("STOP: the run files that exist are not the first cases of the batch; nothing run")
    if n_kept == 0:
        raise SystemExit("no run file of this batch exists: that is run_registered.py's job; nothing run")
    if n_kept == len(cases):
        raise SystemExit("every case of this batch has its file; nothing run")
    sha = sha256(M)
    want = json.loads(reg.MERGED.read_text())["M_i32_sha256"]
    if sha != want:
        raise SystemExit(f"STOP: M.i32 sha256 {sha} is not the merged {want}")
    kept = [dict(file=f"{name}.json", sha256=sha256(runs / f"{name}.json")) for name, _ in cases[:n_kept]]
    todo = cases[n_kept:]
    print("kept, not rerun:", [k["file"] for k in kept], flush=True)
    print("to run, in this order:", [f"{name}.json" for name, _ in todo], flush=True)
    if plan:
        print("plan only: nothing run")
        return
    started = now()
    for name, args in todo:
        reg.one(binary, M, sha, args, runs / f"{name}.json", cores)
    ran = [dict(file=f"{name}.json", sha256=sha256(runs / f"{name}.json")) for name, _ in todo]
    after = [dict(file=k["file"], sha256=sha256(runs / k["file"])) for k in kept]
    rec = dict(batch=batch, registered_order=[name for name, _ in cases], continuation_start_utc=started, continuation_end_utc=now(),
               kept_not_rerun=kept, kept_unchanged_after=(after == kept), ran=ran, binary_sha256=sha256(binary), input_M_i32_sha256=sha, cores=cores,
               driver="run_registered.one(), unchanged", driver_sha256=sha256(Path(reg.__file__)))
    record.write_text(json.dumps(rec, indent=1) + "\n")
    print("wrote", record.name, "kept unchanged:", rec["kept_unchanged_after"], flush=True)


if __name__ == "__main__":
    main()
