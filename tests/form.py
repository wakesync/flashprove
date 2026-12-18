# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The direct verifier refuses programs of a wrong form, on random bytes in place of a proof.

python3 tests/form.py DIR    where DIR/tick/program is that of tests/tick.py
"""

import json
import subprocess
import sys
from pathlib import Path

from plan.blind import VERIFIER, random_files

ROOT, OUT = Path(__file__).resolve().parent.parent, Path(sys.argv[1]).resolve()


def at(lines, op, has=lambda x: True):
    return max(i for i, x in enumerate(lines) if x.get("op") == op and x.get("who") != "p" and has(x))


def twice(op):
    return lambda x: x.insert(i := at(x, op), x[i])


def without(op, has=lambda x: True):
    return lambda x: x.pop(at(x, op, has))


def keys(op, has=lambda x: True, **new):
    return lambda x: x[at(x, op, has)].update(new)


def late_root(x):
    x += dict(op="buf", name="late", kind="tree"), x[at(x, "bitcommit")] | {"tree": "late"}
    x.insert(at(x, "bitend") + 1, x.pop())


def unchecked(x):
    x[:] = [y for y in x if y.get("op") != "check"]


def operand(**new):
    return lambda x: x[at(x, "sumcheck")]["summands"][0]["in"][0].update(new)


def coins_again(x):
    i = at(x, "coins", lambda y: y["first"])
    x[i + 1 : i + 1] = dict(op="buf", name="again", kind="field", n=1), x[i] | {"out": "again"}


def same_rounds(x):
    summand = next(y for y in x[at(x, "sumcheck")]["summands"] if len(y["dims"]) > 1)
    summand["dims"].reverse()


own, kept = (lambda x: "stack" not in x), (lambda x: "stack" in x)
BOTH = [
    ("committed twice", twice("commit"), twice("given"), twice("bitcommit")),
    ("ready for", twice("open"), twice("bitopen"), without("bitfold"), without("bitopen")),
    ("lacks a step", without("open", own), without("bitend"), late_root),
    ("leaves entries out", keys("check", lambda x: x["n"] > 1, n=1), keys("check", n=0)),
    ("has no check", unchecked),
]
THIN = [
    (
        "fit its commitment",
        keys("open", t=0),
        keys("open", own, n=64),
        keys("open", kept, start=1),
        keys("bitopen", n=256),
    ),
    ("wrong length", keys("commit", n=64), keys("given", tails=2**40)),
    ("outside points", keys("bitcommit", points=2)),
    ("cell", keys("bitopen", cell=2), keys("bitopen", t=10**6)),
    ("more must be", keys("open", kept, more=True)),
    ("read twice", coins_again),
    ("pow must", operand(pow=3)),
    ("has degree", keys("sumcheck", last=9)),
    ("share rounds", same_rounds),
    ("too much work", keys("work", bits=41)),
    ("unknown key", keys("commit", len=1), keys("commit", rows=5)),
]


def said(machine, program, change, *options):
    change(lines := [*map(json.loads, open(program))])
    (path := OUT / f"changed{program.suffix}").write_text("".join(json.dumps(x, separators=(",", ":")) + "\n" for x in lines))
    done = subprocess.run([machine, path, *options], capture_output=True)
    return (done.stdout + b"\n" + done.stderr).rstrip().rpartition(b"\n")[2].decode(errors="replace")


(OUT / "short").write_bytes(bytes(2))
thin, good = ROOT / "examples/stored/kit/proof.thin", True
files = *random_files(thin, OUT / "random"), "--values"
for machine, program, cases, options in (
    (VERIFIER, OUT / "tick/program", [("too soon", len), *BOTH], [OUT / "short", "--keep", OUT / "none"]),
    (VERIFIER, thin, [("too soon", len), *BOTH], [OUT / "short"]),
    (VERIFIER, thin, [("end ", len), *THIN], files),
):
    for words, *changes in cases:
        for i, change in enumerate(changes):
            fits = words in (last := said(machine, program, change, *options)) and (
                change is len or "key" in words or "NO:" not in last
            )
            fits or print("FAIL", machine.name, words, i, last[-150:])
            good &= fits
print("ok" if good else "FAILED")
sys.exit(not good)
