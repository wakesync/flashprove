# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs all of a folder's programs with the test keys: the setup twice, each stack's one-time proof, and the batch.

    python3 tests/prove.py FOLDER OUT PROVER [the prover's options ...]

FOLDER has setup, program and perhaps once, requests and the weights. A stack without a one-time program gets one that only ties it, with a
schedule if MOVES is set. MOVES=once leaves out the batch.
OUT gets keep/, STACK.proof, batch.proof, receipts and openings.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.ends import once as second
from plan import first_visit, link, master

folder, out = map(Path, sys.argv[1:3])


def prove(program, name, *more, keep="keep"):
    for path in out / keep, folder / "replay" / name:
        path.mkdir(parents=True, exist_ok=True)
    more += ("--replay", folder / "replay" / name) * ("--model" in sys.argv)
    subprocess.run(
        [
            sys.argv[3],
            program,
            out / f"{name}.proof",
            "--test-keys",
            "--keep",
            out / keep,
            "--weights",
            folder,
            *more,
            *sys.argv[4:],
        ],
        check=True,
    )


setups = [x for x in map(folder.joinpath, ("setup", "guard.setup", "index.setup")) if x.exists()]  # whole, or by stack
for setup in setups[:2]:
    prove(master.write(setup, out / f"master.{setup.name}"), setup.name, keep="keep/master")
for setup in setups:
    prove(setup, setup.name)
saves = (x for setup in setups for x in map(json.loads, open(setup)) if x.get("op") == "save")
for stack in (line["stack"] for line in saves if line["stack"] != "index"):
    once = folder / ("once" if stack == "weights" and (folder / "once").exists() else f"{stack}.once")
    if once.is_symlink():
        pass
    elif stack == "safeguard" and os.environ.get("MOVES") and "index" in json.loads(next(open(folder / "setup"))):
        second.plan(folder / "setup", "plans").write(once)
    elif once.name != "once" and not (once.exists() and Path(f"{once}.moves").exists()):
        tie = link.plan(
            folder / "setup", stack, os.environ.get("MOVES") and f"{once}.moves", plans=bool(os.environ.get("MOVES"))
        )
        del tie.header["link"]
        tie.write(once)
    if own := ["--index", out / f"{stack}.index"] * Path(f"{once}.index").exists():
        first_visit.sealed(once, folder / "tapes", own[1], sys.argv[3])
    prove(once, stack, "--check", *own)
files = [
    "--requests",
    folder / "requests",
    "--receipts",
    out / "receipts",
    "--openings",
    out / "openings",
    "--layout",
    out / "layout",
]
os.environ.get("MOVES") == "once" or prove(
    folder / "program", "batch", "--check", *files * (folder / "requests").exists()
)
