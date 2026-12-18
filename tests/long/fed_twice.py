# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A circuit may read one of two inputs that hold the same prime, and no other in place of another: python3 tests/long/fed_twice.py PROGRAM TAPE"""

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from plan.program import log2
from plan.taped import VERIFIER

program, tape = map(Path, sys.argv[1:])
texts = {end: [*map(json.loads, open(f"{program}{end}"))] for end in ("", ".thin")}
cards, (unit, blocks) = texts[""][0]["cards"], map(texts[""][0]["tape"].get, ("unit", "blocks"))
address = lambda r: r % cards << log2(sum(blocks) << unit) | (sum(blocks[:3]) << unit) + r // cards


def said(moved, change=None, ends=texts, more={}):
    """'moved' has inputs that are read in place of others. change(lines, i) gives the lines in place of the last spell of a pair, whose feed gets more keys."""
    with TemporaryDirectory(dir=tape.parent) as work:
        wires = np.fromfile(shutil.copytree(tape, other := Path(work, "other")) / "addresses", np.uint32)
        for old, new in moved.items():
            wires[wires == address(old)] = address(new)
        wires.tofile(other / "addresses")
        for end, lines in texts.items():
            spells = [i for i, x in enumerate(lines) if x.get("op") == "spell" and x["width"] == 64 and x["n"] == 1]
            i = max(i for i in spells if any(lines[j]["in"] == lines[i]["in"] for j in spells if j < i))
            new = change(lines, i, lines[spells[0]]) if change and end in ends else [lines[i]]
            fed = lines[i + 1] | more
            Path(f"{work}/p{end}").write_text("".join(json.dumps(x) + "\n" for x in (*lines[:i], *new, fed, *lines[i + 2 :])))
        words = VERIFIER, f"{work}/p", "--tape", work, "--tapes", tape.parent, "--other", other
        return subprocess.run(words, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True).stdout


def weighed(lines, i, _):
    w = lines[i]["w"]["b"]
    buf, const = (next(x for x in lines if x.get(key) == w) for key in ("name", "out"))
    return buf | {"name": "other w"}, const | {"out": "other w", "data": [2, *const["data"][1:]]}, lines[i] | {"w": {"b": "other w"}}


pairs = json.loads(re.search("hold one prime: (.*)", own := said({}))[1])
one, (a, b) = dict(pairs), pairs[-1]
assert "THE TAPES AGREE" in own and "THE TAPES AGREE" in said(one), own
print(len(pairs), "pairs")
for name, why, *how in (
    ("a neighbour", "differ at", one | {b: b - 1}),
    ("another pair's prime", "differ at", one | {b: pairs[0][1]}),
    ("two inputs behind a feed", "differ at", one | {a + 1: a + 2}),
    ("another prime", "differ at", one, other_prime := lambda lines, i, first: [lines[i] | {"in": first["in"]}]),
    ("other weights", "differ at", one, weighed),
    ("a second write", "differ at", one, lambda lines, i, first: [lines[i], lines[i] | {"in": first["in"]}]),
    ("the thin program alone", "other values", one, other_prime, [".thin"]),
    ("a feed at another place", "unknown key", one, None, (), {"at": a + 1}),
):
    assert why in (found := said(*how)) and "TAPES AGREE" not in found, f"{name}: {found[-300:]}"
    print("refused:", name)
print("ok")
