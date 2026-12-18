# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Shows after each sum-check how the kernel's phi and coefficients differ from the CPU prover's, in a folder of tests/kernel.py.

python3 tests/kernel_diff.py KL FOLDER MODEL.py [words for klv]
"""

import json
import os
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from plan.program import PRIME
from plan.moves.kernel import tools

kl, folder, model = map(Path, sys.argv[1:4])
(work := folder / "diff").mkdir(exist_ok=True)
moves, lines, found = folder / "program.moves", [], []
for line in map(json.loads, open(folder / "program")):
    lines.append(line)
    if line.get("op") in ("sumcheck", "lanes") and not line.get("late"):
        found.append((name := f"seen{len(found)}", line["coef"]["b"]))
        lines += {"op": "buf", "name": name, "kind": "field", "n": 1, "each": False}, {
            "op": "copy",
            "who": "v",
            "tag": "",
            "dims": [],
            "out": {"b": name, "s": []},
            "in": line["phi"] | {"s": []},
        }
(work / "program").write_text("".join(json.dumps(line) + "\n" for line in lines))
requests = [
    "--requests",
    folder / "requests",
    "--receipts",
    work / "receipts",
    "--openings",
    work / "openings",
    "--layout",
    work / "layout",
] * (folder / "requests").exists()
subprocess.run(
    [
        "cpu/prove",
        work / "program",
        work / "proof",
        "--test-keys",
        "--keep",
        folder / "out/keep",
        "--weights",
        folder,
        "--replay",
        work,
        "--model",
        model,
        *requests,
        "--dump",
        "last",
        "--check",
    ],
    check=True,
)
said = subprocess.run(
    [
        tools(kl),
        "verify",
        "-v",
        moves,
        folder / "out/weights.proof",
        folder / "out/keep/public/weights.names",
        folder / "out/batch.proof",
        *sys.argv[4:],
    ],
    capture_output=True,
    text=True,
    env=os.environ | {"LEAN_STACK_SIZE_KB": "1000000"},
).stderr
values = {number: int(x) for number, x in re.findall(r"^define (\d+) #\[(\d+)", said, re.M)}


def dumped(name):
    raw = (work / f"proof.last.{name}").read_bytes()
    return [int.from_bytes(raw[i : i + 16], "little") for i in range(0, len(raw), 16)]


for (phi, coef), (where, its, coefs) in zip(
    found,
    re.findall(r"^(.*): from round \d+, -phi (\d+), coefs (.*)", open(f"{moves}.names").read(), re.M),
    strict=True,
):
    gap, strange = (dumped(phi)[0] + values[its]) % PRIME, [
        n for n, x in enumerate(coefs.split()) if x in values and values[x] not in dumped(coef)
    ]
    print(where, "gap in phi", gap, "; masked or wrong:", strange)
