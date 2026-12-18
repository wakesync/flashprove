# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class from a record to check.py's yes.

python3 tests/class_kit.py [again]
"""

import json
import os
import shutil
import sys
from functools import partial

os.environ.pop("KL", None)  # Lean's programs lack the family gained.
import client as toy
import menu
from client import FOLDER, KEEP, OUT, PLAN, WEIGHTS, expect, kit
from menu import classes
import record

ENGINE = {"block": 512, "weight_running": 2**18, "running_width": 128, "weight_tails": 2**12}


def planner(model, name, out):
    *words, given, toy = record.planner(model, name, out, True)
    return [*words, json.dumps((given := json.loads(given)) | {"engine": given["engine"] | ENGINE}), toy]


def plan(out, **model):
    own = {"function": "menu", "frame": str(OUT / "class"), "cards": 2} | toy.MOVES | model
    model = record.checked(own, OUT / "model")
    if not out.exists():
        kit.plan(model, out, partial(planner, model))
        out == PLAN or kit.sample(out, partial(planner, model))


toy.model, menu.CLASS["layers"] = menu.model, 2
if "again" not in sys.argv:
    shutil.rmtree(OUT, ignore_errors=True)
    for folder in FOLDER / "keep", OUT / "replay":
        folder.mkdir(parents=True)
    c = classes.made(
        menu.CLASS | {"slots": 2}, {"family": "ints", "settings": menu.settings_of("llama")} | classes.NO_ENDS
    )
    c |= {"rooms": c["rooms"] | {"parts": 4}, "usual": c["usual"] | {"gained": c["usual"]["ints"] | {"parts": 2}}}
    every = [menu.write(c, "near", WEIGHTS), *classes.samples(c)]
    c |= {"pages": [[along, *(n + -n % 8 or 8 for n in most)] for along, *most in menu.pages_for(c, *every)]}
    (OUT / "class.json").write_text(
        json.dumps(
            c
            | {
                "tiles": menu.tiles_for(
                    c, menu.engine(True) | ENGINE | {"toy": True, "tiles": ((7, None), (4, None))}, *every
                )
            }
        )
    )
plan(PLAN, settings="weights")
plan(maker := PLAN if toy.MOVES else OUT / "maker")  # A schedule shows the first model.
assert all(
    path.read_bytes() == (PLAN / path.relative_to(maker)).read_bytes()
    for name in ("*.thin", "0/*.thin")
    for path in maker.glob(name)
)
toy.row.with_tape(WEIGHTS, PLAN / "0")
if not (OUT / "kit").exists():
    toy.commit(OUT / "master", "master")
    toy.new_copy("proof", weights="ranges", safeguard="0/guard")
    kit.make(maker, FOLDER / "keep", OUT / "kit")
    toy.ask_lean()
    receipts = toy.prove_batch("weights/requests")
    toy.IDS.update({path.stem: path.read_bytes().hex() for path in KEEP.glob("public/*.id")})
    expect(6, "request 3: bits", toy.committed(*toy.told(OUT / "openings", OUT / "openings", *toy.thin())))
    expect(2, "line 1: yes", toy.own(json.loads(next(open(WEIGHTS / "requests"))), receipts[0]))
print("ok")
