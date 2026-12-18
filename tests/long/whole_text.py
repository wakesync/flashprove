# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Under the settings of functions/planes/whole.py short and long programs have one frame of the weights, also from one text.
Curves and settings that don't suit the join are refused.

python3 tests/long/whole_text.py DIR
"""

import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace

import long_row
import from_text
import numpy as np
import row
import schema
from functions.ints.cells import exp_cells, lengthened
from functions.planes.small import refusal
from statement import curves
from statement.curves import is_exp

out, (model, more, _) = Path(sys.argv[1]).resolve(), row.TOYS["whole"]
(out / "weights").mkdir(parents=True, exist_ok=True)
row.toy_weights("whole", out / "weights")
settings = json.loads((out / "weights/settings.json").read_text())


def words(name, model, program, folder):
    own = more if model.get("spread") else row.SMALL
    return sys.executable, "-m", *row.planner(model | {"settings": folder}, program, out / name, own, True)


def planned(name, model, program="proof"):
    row.run(*words(name, model, program, out / "weights"), log=out / f"{name}.log")
    header, body = (out / name / f"{program}.jsonl").read_text().split("\n", 1)
    return json.loads(header), body


def said(length, slots):
    return from_text.model(out / "weights", out / f"{length}.texts", keys=f"[Key(length = {length}, slots = {slots})]")


def refused(name, why, model, i=1, **changes):
    layers = [
        {key: x for key, x in (layer | changes).items() if x != ()} if k == i else layer
        for k, layer in enumerate(settings["layers"])
    ]
    (folder := out / f"{name}.settings").mkdir(exist_ok=True)
    (folder / "settings.json").write_text(json.dumps(settings | {"layers": layers}))
    done = subprocess.run(list(map(str, words(name, model, "proof", folder))), capture_output=True, text=True)
    assert done.returncode and why in done.stderr, (name, done.stderr[-300:])


model |= {"safeguard": dict(question=3, clear=9)}
short = model | {"spread": False, "positions": 64}
n, slots = settings["chunk"], model["slots"]
records = ("long", model), ("short", short), ("full", short | {"positions": n}), ("once", model, "ranges")
texts = ("a", said(2 * model["positions"], slots)), ("b", said(64, 2 * slots)), ("c", said(n - 1, 2 * slots)), ("d", said(64, 2), "ranges")
with ThreadPoolExecutor(4) as pool:
    bare, named = ([*pool.map(lambda x: planned(*x), some)] for some in (records, texts))
for some in bare, named:  # A full chunk's last row is shut.
    assert len({x["model"] for x, _ in some}) == 1 and ["shut" in x for x, _ in some] == [False, False, True, False]
assert [x for _, x in bare] == [x for _, x in named]

wider, listed = settings["layers"][1]["exp"], settings["layers"][1]["join"]
exp, join = exp_cells(wider["cell"] + 1), {key: x for key, x in listed.items() if key != "weights"}
assert is_exp({"exp": wider, "join": listed})
assert not is_exp({"exp": wider, "join": join}) and not is_exp({"exp": exp, "join": listed})
assert is_exp({"exp": exp, "join": join}) and is_exp({"exp": exp_cells(15, True), "join": join})
flat = exp | {"forms": [exp["forms"][0], {"one": 500, "top0": 0}]}
assert not is_exp({"exp": flat, "join": join}) and not is_exp({"exp": exp, "join": join | {"live": 21}})
assert not is_exp({"exp": long_row.ints.made_up_settings(settings["shape"], 1)["layers"][0]["exp"], "join": join})


def turned(x, a=9, b=10):
    """The same curve, with two planes of the code in each other's places."""
    swap = lambda row: [row[{a: b, b: a}.get(i, i)] for i in range(len(row))]
    code = lambda y: y ^ ((y >> a ^ y >> b) & 1) * (1 << a | 1 << b)
    names = {f"code{a}": f"code{b}", f"code{b}": f"code{a}"}
    return x | {
        "cells": [[code(y), *rest] for y, *rest in x["cells"]],
        "lengths": swap(x["lengths"]),
        "rule": list(map(swap, swap(x["rule"]))),
        "forms": [{names.get(name, name): c for name, c in form.items()} for form in x["forms"]],
    }


assert is_exp({"exp": turned(exp), "join": join})
refused("turned", "octave", model, exp=turned(wider, 10, 11))
refused("unjoined", "join", model, join=())
refused("other", "one size", model, 0, join=join | {"keys": 256})
refused("past", "at most 512", short | {"positions": 544})
refused("heavier", "first segment", model, join=join | {"weights": [2**21, 2**22]})
assert not is_exp({"exp": exp, "join": join | {"weights": [2**22] * 23}})
refused("wraps", "wrap", model, join=join | {"finer": 22})
served, asked = lengthened(settings), SimpleNamespace(toy=False, cards=3)
assert "divide" in refusal(served, asked)
schema.refuses(schema.schema.check, lengthened(settings | {"layers": settings["layers"][1:]}))
first, last, weight, _ = curves.exp_steps(exp_cells(15))
late = first > 30 << 14
for wrong in weight * ~late, weight >> (first > 24 << 14), weight << late, np.where(late, weight > 0, weight):
    assert not curves.faint_keys_count((first, last, wrong), 47274)  # An octave is 2^15.
halves = [1 << e for e in range(22, -1, -1)]
steeper = [round(2 ** (22 - 9 * e / 8)) for e in range(21)]
assert is_exp({"exp": exp, "join": join | {"weights": halves}})
for wrong in halves[:-1], steeper, [*halves[:9], halves[9] * 65 // 64, *halves[10:]]:
    assert not is_exp({"exp": exp, "join": join | {"weights": wrong}})
print("ok")
