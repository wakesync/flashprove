# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class with a short room and rooms of two and four chunks on toys, after tests/class_lengths.py. A greedy token is exact in every room
that takes its text (with Mamba, whose walk is coarser in the short room, in the others), under one ID, for the thin verifier and for check.py: python3 tests/class_far.py DIR [MEMBER ...]"""

import json
import os
import re
import shutil
import subprocess
import sys
from functools import partial
from pathlib import Path

import numpy as np

os.environ |= dict(TINY="1", FAR="2", PLANNERS="8")
import menu
import row
import kit
import record
from functions.ends.gumbel import UNIT
from functions.ends import revealed
from menu import classes
from plan import common, first_visit
from run.rooms import join

top, common.ROOM = Path(sys.argv[1]).resolve(), 2e9
ENGINE = {"block": 512, "weight_running": 2**18, "running_width": 128, "weight_tails": 2**12}
MEMBERS, ROOMS, CHUNK = sys.argv[2:] or ["llama", "uneven"], [["b", 2, 128], ["c", 2, 256], ["d", 2, 512]], 128
SAMPLES = os.environ.get("SAMPLES")  # whether the audit also reads all samples
out, moves = top / "plan", dict.fromkeys(["moves", "plans"] * bool(row.KL), True)
model = {"function": "menu", "frame": top / "class", "cards": 2, "packed": True, "rooms": ROOMS, "safeguard": {}} | moves


def planner(model, name, folder):
    *words, given, toy = record.planner(model, name, folder, True)
    return [*words, json.dumps((given := json.loads(given)) | {"engine": given["engine"] | ENGINE}), toy]


def said(*words):
    return subprocess.run([*words, "--toy"], stdout=subprocess.PIPE, text=True, env=os.environ | {"XDG_CACHE_HOME": str(top / "cache")}).stdout


def greedy(c, own, folder):
    """A text that ends in the second chunk and a short one, each with the function's own next token."""
    asked = [r | {"temperature": 0} for r in map(json.loads, open(folder / "requests"))]
    asked = [r | {"prompt": (r["prompt"] + r["reply"])[:n], "reply": [0]} for r, n in zip(asked[::-1], (200, 50))]
    private, menu.model.hybrid.function = json.loads((folder / "private.json").read_text())["config"], None
    F = menu.Menu(classes.in_room(c, 2 * CHUNK), own, True, plan=False).F
    F.calls = F.calls[: 1 + next(i for i, x in enumerate(F.calls) if x[0] == "ends_logits" and x[1]["rows"] == CHUNK)]
    (trace := menu.Trace(F, {})).run(menu.model.call, folder, F.program.header["config"] | private | {"request_lines": asked})
    X, lines = (trace.buffer(F.calls[-1][2][role]) for role in ("X", "weights"))
    args, X = F.calls[-1][1], X.reshape(2, 2, CHUNK, -1).swapaxes(0, 1).reshape(2, 2 * CHUNK, -1)
    for r, x in zip(asked, X):
        logits = args["gain"] * lines.reshape(-1, x.shape[1])[: args["used"]] @ x[len(r["prompt"]) - 1]
        yield r | {"reply": [int((logits >> classes.UNIT - UNIT).argmax())]}


if not (top / "class.json").exists():
    menu.CLASS |= {"layers": 2, "positions": CHUNK, "long": CHUNK, "fixed": 16}
    menu.SUPERS["uneven"] |= {"pattern": "M*ME", "downs": "F"}
    own = classes.finer(menu.CLASS, menu.settings_of("llama"))
    c = classes.made(menu.CLASS, {"family": "ints", "settings": own} | classes.NO_ENDS)
    every = [menu.write(c, name, top / name) for name in MEMBERS]
    every += [*classes.samples(c)][: None if SAMPLES else 1]
    c = menu.with_rooms(c, [x[1:] for x in ROOMS], every)
    options = menu.engine(True) | ENGINE | {"toy": True, "tiles": ((7, None), (4, None))}
    (top / "class.json").write_text(json.dumps(c | {"tiles": menu.tiles_for(classes.in_room(c), options, *every)}))
if not (out / "record").exists():
    first = model | {"settings": top}
    kit.plan(first, out, partial(planner, first))
    SAMPLES and kit.sample(out, partial(planner, first))
index, whole = top / "index", top / "kit"
for n, name in enumerate(MEMBERS, 1):
    home, keep, both, own = out / str(n), top / f"{name}.keep", top / f"{name}.both", model | {"settings": top / name}
    (home / "link.jsonl").exists() or kit.plan(own, out, partial(planner, own), str(n))
    both.mkdir(exist_ok=True), (top / f"{name}.replay").mkdir(exist_ok=True)
    for path in *(top / name).iterdir(), *home.glob("tape*"), home / "words":
        row.link_to(path, both / path.name)

    def prove(program, proof, keep, *words):
        words = "--keep", keep, "--weights", both, "--test-keys", "--replay", top / f"{name}.replay", *words
        row.run("cpu/prove", program, proof, "--model", menu.model.__file__, *words, log=top / "log")

    if not (keep / "safeguard.proof").exists():
        for step, folder, _ in row.setups(out, keep):
            prove(home / f"{step}.jsonl", folder / "unused", folder)
        kit.indexed(out, index, row.ROOT / "cpu/prove")
        [shutil.copy(x, keep) for x in index.glob("*.seal")]
        for stack, once in kit.ONCE.items():
            prove(home / Path(once).name, keep / f"{stack}.proof", keep, "--index", index / f"{Path(once).stem}.index")
    if not (made := top / "kits").exists():
        kit.make(out, keep, made)
        whole.mkdir(), join(made, whole)
    if not (chosen := top / f"{name}.greedy").exists():
        c, own = (json.loads(path.read_text()) for path in (top / "class.json", top / name / "model.json"))
        chosen.write_text(json.dumps([*greedy(c, own, top / name)]))
    (ids := top / f"{name}.ids").write_text(json.dumps({x.stem: x.read_bytes().hex() for x in keep.glob("public/*.id")}))
    found, verdicts = set(), {}
    for room, _, length in ROOMS:
        given, batches, texts = (top / f"{name}.{room}.{x}" for x in ("given", "batches", "texts"))
        files = ["--receipts", given / "all", "--openings", given / "lines", *["--layout", given / "layout"] * (length <= CHUNK)]
        asked = [r | {"limit": 1} for r in json.loads(chosen.read_text()) if len(r["prompt"]) < length - 8][: 4 * CHUNK // length]
        if not (given / "proof").exists():
            (given / "keep").mkdir(parents=True)
            for path in *keep.glob("*.proof*"), *keep.glob("public/*.names"):
                shutil.copy(path, given / "keep")
            (given / "room").write_text(room)
            texts.write_text("".join(json.dumps(r) + "\n" for r in asked))
            row.run(sys.executable, "batches.py", out / room / "proof.jsonl", texts, batches, log=top / "log")
            prove(home / room / "proof.jsonl", given / "proof", keep, "--requests", batches / "0", "--index", index / f"{room}.index", *files)
        told = said(first_visit.VERIFIER, made / room / "proof.thin", given / "proof", "--keep", keep, *files)
        assert told.splitlines()[-1].startswith("YES"), told
        found.add(re.search(r"^weights (\w+)", told, re.M)[1])
        alike = length > CHUNK or name not in menu.SUPERS  # The replies follow the finer walk, which this toy's short room lacks. No listed class has such a room.
        for r in map(json.loads, open(given / "all") if alike else ()):
            verdict = re.search(rf"request {r['number']}: bits (\d+)", told)[1]
            assert r["score"][:2] == [0, 0] and verdicts.setdefault(r["seed"], verdict) == verdict, (r["score"], verdict)
        print(name, room, told.splitlines()[-1], flush=True)
        booked = [r for r in asked if room == ROOMS[0][0] or 2 * len(r["prompt"]) > length]  # A client takes no other room.
        lines = revealed.told(map(json.loads, open(given / "all")), (given / "lines").read_text(), told)
        kept = [json.dumps(x) + "\n" for r in booked for x in lines if r["seed"] == x["seed"]]
        every = revealed.told(map(json.loads, open(given / "lines")), (given / "lines").read_text(), told)
        (bare := top / f"{name}.{room}.committed").write_text("".join(json.dumps(revealed.committed(x)) + "\n" for x in every))
        (given / "receipts").write_text("".join(kept)), texts.write_text("".join(json.dumps(r) + "\n" for r in booked))
        for role in [["--requests", texts]] * bool(booked and alike) + [["--committed", bare]]:
            print(last := said(sys.executable, row.ROOT / "check.py", whole, ids, given, *role).splitlines()[-1], flush=True)
            assert last.startswith("PASSED" if role[0] == "--requests" else "CONSISTENT")
    assert len(found) == 1
    assert said(first_visit.VERIFIER, made / ROOMS[2][0] / "proof.thin", top / f"{name}.{ROOMS[1][0]}.given/proof", "--keep", keep).splitlines()[-1].startswith("NO")
print("ok")
