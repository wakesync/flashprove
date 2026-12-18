# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a made-up member of a spec, which ./fp commit takes as WEIGHTS. It tries keys, and answers nothing of use.

    python3 run/drawn.py MODEL CONSTRAINTS ... PAR OUT [--seed N]
"""

import argparse
import json
import os
import sys
from base64 import b64decode
from importlib import import_module
from itertools import count
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from own import sheltered
from run.made_up import CONTROLS, MUTE, respelled
from statement import derive, limits, spec, specified

if __name__ == "__main__":
    parser = argparse.ArgumentParser(usage=__doc__, allow_abbrev=False)
    parser.add_argument("texts", nargs="+")
    parser.add_argument("out", type=lambda path: sheltered(path).resolve())
    parser.add_argument("--seed", type=int, default=0)
    o, _ = parser.parse_args(), os.umask(0o77)
    o.out.exists() and parser.exit(3, f"{o.out} exists.\n")
    try:
        model = derive.derive(*(given := specified.given(*o.texts)))
    except specified.FAULTS as why:
        sys.exit(f"NO: {specified.spec.said(why)}")
    file = given[0].files.get(model["safeguard"].get("token_bytes"), b"")
    told = {int(number): b64decode(x) for x, number in map(bytes.split, file.splitlines())}
    len({*told.values()}) == len(told) or sys.exit("NO: the made-up tokenizer takes no two tokens with equal bytes")
    if (taken := {spec.start(given[0]), model["safeguard"]["clear"], *told}) & {*CONTROLS.values()}:
        CONTROLS.update(zip(CONTROLS, (i for i in count() if i not in taken)))
    lacking = range(spec.get(given[0].families[0].fields, "vocab")) if told else {spec.start(given[0]), *CONTROLS.values()} - {"any"}
    MUTE.extend(i for i in lacking if i not in told and i not in [spec.get(x, "expect") for x in limits.items(given[0], "Question", "Classifier", "Judge")])
    import_module(f"functions.{model['function']}.drawn").draw(model, given[0], part := Path(f"{o.out}.part"), o.seed)
    told and respelled(part, told)
    if derive.is_toy(given[1]):
        (path := part / "config.json").write_text(json.dumps(json.loads(path.read_text()) | {"toy": True}))
    elif model["function"] == "menu" and spec.of_kind(given[0].blocks, "Question"):
        import_module("functions.menu.drawn").answered(model, given[0], part)
    part.rename(o.out)
