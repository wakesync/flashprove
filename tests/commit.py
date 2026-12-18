#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Commits a toy's weights with the test keys: the master, a copy, and for each stack a one-time proof that only ties them.

tests/commit.py SETUP PROOF --keep DIR [--prover PROVER] [the prover's other options]
"""

import argparse
import json
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from plan import link, master

parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
for name in "setup", "proof", "--keep":
    parser.add_argument(name, type=Path)
parser.add_argument("--prover", default=ROOT / "cpu/prove")
o, options = parser.parse_known_args()


def prove(program, proof, keep):
    keep.mkdir(parents=True, exist_ok=True)
    subprocess.run([o.prover, program, proof, "--keep", keep, *options], check=True)


prove(master.write(o.setup, o.keep / "master.setup"), o.proof, o.keep / "master")
prove(o.setup, o.proof, o.keep)
for stack in (line["stack"] for line in map(json.loads, open(o.setup)) if line.get("op") == "save" and line["stack"] != "index"):
    program = link.plan(o.setup, stack)
    del program.header["link"]
    program.write(o.keep / f"{stack}.once")
    prove(o.keep / f"{stack}.once", o.keep / f"{stack}.proof", o.keep)
