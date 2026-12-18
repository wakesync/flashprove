# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Packs weights of each kind, and compares what the cards unpack.

python3 tests/packed.py FOLDER CARDS PROVER
"""

import json
import subprocess
import sys

sys.path.append(f"{sys.path[0]}/..")
import own
from pathlib import Path

import numpy as np

folder, cards, random, n = Path(sys.argv[1]), int(sys.argv[2]), np.random.default_rng(0), 5 << 22
folder.mkdir(parents=True, exist_ok=True)


def pairs(rms, *shape):
    return random.normal(0, rms, (*shape, 1)).astype("i2").view("u1")


kinds = {
    "digits": (pairs(200, cards * n).T, dict(digits=2)),
    "wider": (pairs(800, cards * n).T, dict(digits=2)),
    "features": (pairs(200, cards * n // 1280, 640).swapaxes(1, 2), {}),
    "bf16": (random.normal(0, 1, cards * n).astype("f4").view("u2")[1::2], dict(digits=15, bf16=[133])),
}
lines = [dict(format=4, cards=cards, toy=True)]
for kind, (data, form) in kinds.items():
    data.ravel().tofile(folder / kind)
    lines.append(dict(op="buf", name=kind, kind="int", each=True, n=n, **form))
    lines += [
        dict(op="call", who="p", name=step, args={"file": kind}, bufs={"out": kind}, writes=["out"])
        for step in ("fetch", "await")
    ]
(folder / "program").write_text("".join(json.dumps(line) + "\n" for line in lines))
(folder / "settings.json").write_text('{"shape": {"width": 640}}')
subprocess.run([sys.executable, Path(__file__).parent.parent / "pack.py", folder / "program", folder], check=True)
for trace, *options in ("plain",), ("packed", "--packed"):
    subprocess.run(
        [sys.argv[3], folder / "program", folder / "proof", "--weights", folder, "--trace", folder / trace, *options],
        check=True,
    )
plain, packed = ((folder / trace).read_text().splitlines() for trace in ("plain", "packed"))
(
    print("equal")
    if plain == packed and len(plain) == len(list(folder.glob("*.packed"))) == len(kinds)
    else sys.exit("DIFFERENT")
)
