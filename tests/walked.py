# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's walk gives the planner's line-up in frames and bf16, but for numbers of the plan: python3 tests/walked.py KL [MODEL CONSTRAINTS [FOLDER]]"""

import re
import subprocess
import sys
from concurrent.futures import ProcessPoolExecutor
from importlib import import_module
from itertools import zip_longest
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from functions.menu import rules
from run import examples
from statement import derive, schemes, specified


def lineup(model):
    if model["function"] == "menu":
        return rules.lineup(model["frame"]).split()
    own = import_module(f"functions.{model['function']}.rules")
    made = own.planner(own.WIDE | {key: model[key] for key in model.keys() & {"shape", "turns", "long"}} | {"engine": {"fixes": model.get("fixes", {}), "index_lines": []}})
    made.ends()
    return planless(made.F.lineup.split())


def planless(words):
    """The head's lines as one number. The offset of long bf16's window is the plan's too, where the walk prints a stand-in. It is held to readable/."""
    words = words[:15] + words[16:] if words[0] == "far" else words
    at, more = dict(exact=(8, 3), hybrid=(15, 3), far=(8, 5)).get(words[0], (0, 0))
    return [*words[:at], int(words[at]) * int(words[at + 1]), *words[at + more :]] if at else words


def apart(paths):
    if schemes.missing(s := specified.given(*paths[:2], whole=False, beside=paths[2:])[0]) or derive.folds(s):
        return None
    with TemporaryDirectory() as files:
        [Path(files, name).write_bytes(x) for name, x in specified.named_files(paths[:2], paths[2:]).items()]
        theirs = subprocess.run([f"{sys.argv[1]}/kld", "walk", *paths[:2], files], capture_output=True, text=True).stdout
    pairs = zip_longest(*(re.split("[ ;]", " ".join(map(str, x))) for x in (lineup(derive.model(s)[0]), planless(theirs.split()))))
    return next((f"{paths[0]}: {x}, and Lean has {y}" for x, y in pairs if x != y), None)


if __name__ == "__main__":
    given = {tuple(examples.files_of(x)[:2]) for x in examples.plans() if "toy" not in x}
    given |= {(x, x.with_suffix(".constraints")) for x in ROOT.glob("tests/unseen/*.model")}
    with ProcessPoolExecutor(4, max_tasks_per_child=1) as pool:
        found = [*filter(None, pool.map(apart, [sys.argv[2:]] if sys.argv[2:] else sorted(given)))]
    for text in ROOT.glob("readable/Sets/Bf1616K128K/Terms.lean"):
        own = import_module("functions.far.format").OFFSET
        found += [f"{text} lacks the offset {own}"] * (re.findall(r"offset := (\d+)", text.read_text()) != [str(own)])
    print(*found or ["ok"], sep="\n")
