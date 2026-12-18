#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Deals the GPUs out to jobs that run side by side. GPUS may limit their number. If AHEAD is set, jobs make the CPU's part and end.

    tests/suite/gpus.py PROGRAM PROOF [options]   build/prove, on a GPU for each card if there are so many

Two toys may share a GPU, but one with --sleeps has the machine alone. A program with --gpus has just these alone.
"""

import fcntl
import json
import os
import subprocess
import sys
import time
from contextlib import suppress
from pathlib import Path

ROOT, SEATS, REPLACES = Path(__file__).resolve().parents[2], 2, "PROVE_REPLACES" in os.environ
sys.path.append(str(ROOT))
import own


def present():
    every = [str(i) for i, _ in enumerate(Path("/dev").glob("nvidia[0-9]*"))]
    named = os.environ.get("CUDA_VISIBLE_DEVICES", ",".join(every)).split(",")
    if not every or named[0] in ("", "-1") or "AHEAD" in os.environ:
        sys.exit("not run without GPUs")
    (ROOT / "build/prove").exists() or sys.exit("not run without build/prove")
    return named[: int(os.environ.get("GPUS", 8))]


def take(locks, seat):
    file = open(locks / str(seat), "a")
    with suppress(BlockingIOError):
        return fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB) or (seat, file)


if __name__ == "__main__":
    gpus, words, header = present(), [ROOT / "build/prove", *sys.argv[1:]], json.loads(next(open(sys.argv[1])))
    n = min(len(gpus), header["cards"], *(int(y) for x, y in zip(words, words[1:]) if x == "--gpus"))
    held, each = (n, SEATS) if "--gpus" in words else (n, 1) if header["toy"] and "--sleeps" not in words else (len(gpus), SEATS)
    (locks := ROOT / "out/suite/gpus").mkdir(parents=True, exist_ok=True)
    with open(locks / "line", "a") as line:
        fcntl.flock(line, fcntl.LOCK_EX)
        while True:
            free = [dict(filter(None, (take(locks, i * SEATS + k) for k in range(SEATS)))) for i in range(len(gpus))]
            seats = {k: x[k] for x in sorted(free, key=len)[-held:] for k in [*x][:each]}
            del free
            if len(seats) == held * each:
                break
            del seats
            time.sleep(0.1)
    cpus = sorted(os.sched_getaffinity(0))
    if share := len(cpus) // (len(gpus) * SEATS):
        os.sched_setaffinity(0, [x for k in seats for x in cpus[k * share :][:share]])
    os.environ["CUDA_VISIBLE_DEVICES"] = ",".join(gpus[i] for i in sorted({k // SEATS for k in seats})[:n])
    REPLACES or os.environ.pop("PROVE_REPLACES")
    sys.exit(subprocess.run(words).returncode)
