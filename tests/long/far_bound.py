# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's one-time proof on made-up weights. It must fail once a word leaves its public value.

python3 tests/long/far_bound.py [thin | all] [fixes]    eight false words, or all changes
"""

import shutil
import sys
from functools import partial
from pathlib import Path

import numpy as np

sys.path += map(str, Path(__file__).resolve().parents[:3][::-1])
from far_tokens import SMALL, write
from functions.exact.frame import pieces
from functions.far.once import Once
from functions.far.rules import TOY, Far
from plan import first_visit
from plan.first_visit import VERIFIER, run

ROOT, thin = Path(__file__).resolve().parents[2], "thin" in sys.argv
program, proof = (out := ROOT / f"out/far-bound{'-thin' * thin}") / "once", out / "proof"


def says():
    options = "--test-keys", "--keep", out / "keep", "--weights", out
    run(ROOT / "tests/commit.py", out / "setup", proof, *options)
    run(ROOT / "cpu/prove", program, proof, *options, *["--index", out / "own"] * thin)
    more = ("--tapes", out / "tapes") if thin else ("--keep", out / "keep")
    last = run(VERIFIER, f"{program}{'.thin' * thin}", proof, "--toy", *more, ends=(0, 1)).splitlines()[-1]
    return "YES" in last


def changed(name, at, *to):
    x = np.fromfile(out / name, "<u2")
    x[at : at + len(to)] = pieces(to).ravel()
    return x


fixes = {"rotary": [{"base": 500000}]} if "fixes" in sys.argv else {}
config = {"ends": {"lines": 256, "at_once": 1}, "safeguard": None, "fixes": fixes, "model": {"heads": 2, "sources": 1}}
config = write(out, SMALL | TOY | config, "usual")
del config["fixes"]
Far, Once = (partial(x, fixes=fixes) for x in (Far, Once))
Far(config).run().finish(out / "program", setup=out / "setup")
if thin:
    first_visit.fitted(program, out / "tapes", lambda env: Once(config, thin=env["THIN"]).run().finish(program))
    shutil.rmtree(out / "own", ignore_errors=True)
    first_visit.sealed(program, out / "tapes", out / "own", ROOT / "cpu/prove")
else:
    (F := Once(config).run()).finish(program)
    assert "audit passed" in (report := F.report()), report
assert says()
for name, at, to, good in (
    ("layer1/turn_k", 3, [2**-40], not fixes),
    ("layer3/far", 0, [0], False),
    ("layer3/heat", 2, [1, 0], False),
    ("layer3/turn_q", 400, [0, 0], False),
    ("layer3/turn_k", 400, [0, 0, 1, 0], False),
    ("layer0/heard", 0, [0, 1], False),
    ("layer3/heard", 2, [0, 0], False),
    ("layer1/sources", 6, [0, 0], False),
    ("layer2/far", 0, [1], False),
    ("layer3/heat", 32, [0, 0], False),
    ("layer3/heat", 34, [0, 0], True),  # No request reaches it.
    ("layer3/heat", 0, [0.5, 0.5], True),
    ("layer0/heat", 510, [1, 2**-16], False),
    ("layer3/turn_q", 16382, [2**-100], False),
    ("layer3/turn_k", 16381, [2**-126], False),
)[: None if "all" in sys.argv else 8]:
    kept = (out / name).read_bytes()
    changed(name, at, *to).tofile(out / name)
    assert says() == good, (name, at)
    print(name, at, "YES" if good else "NO", flush=True)
    (out / name).write_bytes(kept)
print("ok")
