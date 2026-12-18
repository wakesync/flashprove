# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Require lines (statement/required.py).

    python3 tests/required.py             the costs are what plans count
    python3 tests/required.py toy DIR     members of a toy class that meet its limits prove, and are refused under less
"""

import json
import os
import sys
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

sys.path[:0] = str(Path(__file__).resolve().parent), str(Path(__file__).resolve().parent.parent)
from functions.ints.known import Misfit
from functions.menu import classes, counts
from functions.menu.rules import Menu, engine
from statement import required

TOY = {"activations": [dict(length=64, max=32, tail=[20, 10, 0], checkpoints=4, row_scalars=18)], "weights": dict(pair=[10, 8, 20], last=[0, 0, 0])}
CASES = [
    ("round", 1024, {"layers": 7}),
    ("round", 1024, {"layers": 2, "families": ["ints"], "ends": dict(vocabulary=2**15, lines=2**15, start=5)}),
    ("round", 1024, {"layers": 3, "families": ["super"], "grain": 384}),
    ("rooms", 4096, {"layers": 5, "families": ["super", "wide"]}),
    ("far", 16384, {"layers": 12}),
    ("far", 131072, {"layers": 8}),
]


def unlike(name, length, more):
    c = classes.in_room({key: x for key, x in classes.listed(name).items() if key != "pattern"} | more, length)
    free = dict.fromkeys((tree for tree, _ in counts.tiles(c)), [[bits, None] for bits in counts.BITS.values()]) | {"small": []}
    laid = Menu(c | {"tiles": free}, model := next(classes.samples(c)), steps=False, **engine(False) | c["engine"] | {"index_lines": ()})
    return [*counts.unlike(laid), *counts.unlike(Menu(c, model, trial=True, plan=False))]


def lowered(due):
    """With one limit less by one, in all ways."""
    if type(due) is int:
        return [due - 1] * (due > 0)
    pairs = enumerate(due) if type(due) is list else (x for x in due.items() if x[0] != "length")
    return [[*due[:k], y, *due[k + 1 :]] if type(due) is list else due | {k: y} for k, x in pairs for y in lowered(x)]


def toy(out):
    import narrowed
    from functions.menu.held import Held

    narrowed.main("plain", "rooms", *(names := ("narrow", "uneven")), json.dumps({"layers": 3, "folder": out, "require": TOY}))

    def fits(due, name):
        (c, _), model = (json.loads(Path(out, name, x).read_text()) for x in ("class.json", "model.json"))
        try:
            return Held(c | {"require": due}, model, Path(out, name))
        except Misfit as why:
            assert "at most" in str(why), why

    assert all(fits(TOY, x) for x in names) and not [due for due in lowered(TOY) if all(fits(due, x) for x in names)]


if __name__ == "__main__":
    if sys.argv[1:]:
        os.environ["FEW"] = "1"
        toy(sys.argv[2])
    else:
        with ProcessPoolExecutor(3, max_tasks_per_child=1) as pool:
            assert not any(found := [*pool.map(unlike, *zip(*CASES))]), found
        required.COSTS["ints/experts"] += "; A2 1"
        assert unlike(*CASES[1])
    print("ok")
