# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class of two lengths on toys: members of three families prove in both rooms and in a further plan, each under one ID.

python3 tests/class_lengths.py DIR thin|thick [MODEL ...]

thin goes by kit.py, under tapes. thick plans each model by itself, for the class's whole programs, without schedules for Lean. A second run keeps what the first has planned and proved.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from functools import partial
from itertools import permutations
from multiprocessing import get_context
from pathlib import Path

os.environ |= dict(TINY="1", CELLS="1", LONG="0", PLANNERS="40")
import menu
import row
import kit
import record
from menu import classes
from plan import common, first_visit, master, members

top, common.ROOM = Path(sys.argv[1]).resolve(), 2e9
ENGINE = {"block": 512, "weight_running": 2**18, "running_width": 128, "weight_tails": 2**12}
MEMBERS, TAPE = ("llama", "uneven", "broader", "front"), None if row.KL else "12 8 30 100 45"
PLANS = {"plan": [["a", 4, 64, TAPE], ["b", 2, 128, TAPE]], "other": [["c", 3, 128, TAPE]]}
model = {"function": "menu", "frame": top / "class", "cards": 2, "packed": True, "safeguard": {}}
model |= dict.fromkeys(["moves", "plans"] * bool(row.KL and sys.argv[2] == "thin"), True)


def planner(model, name, folder):
    *words, given, toy = record.planner(model, name, folder, True)
    return [*words, json.dumps((given := json.loads(given)) | {"engine": given["engine"] | ENGINE}), toy]


def said(word, program, proof, keep, *words):
    kinds = (y for y in ("receipts", "openings", "layout") if Path(f"{proof}.{y}").exists())
    files = [x for y in kinds for x in (f"--{y}", f"{proof}.{y}")]
    told = subprocess.run(
        [first_visit.VERIFIER, program, proof, "--keep", keep, *files, *words, "--toy"], stdout=subprocess.PIPE, text=True
    ).stdout
    assert told.splitlines()[-1].startswith(word), ("false accept: " * (word == "NO") + told, program, proof)
    return told


def made():
    menu.CLASS |= {"layers": 2, "slots": 2, "positions": 128, "packed": True, "long": 128, "fixed": 16}
    menu.SUPERS["uneven"] |= {"pattern": "M*ME", "downs": "F"}
    own = classes.finer(menu.CLASS, menu.settings_of("llama"))
    c = classes.made(menu.CLASS, {"family": "ints", "settings": own} | classes.NO_ENDS)
    c = menu.broad.with_family(c, list(MEMBERS[2:]), top)
    every = [*(menu.write(c, name, top / name) for name in MEMBERS), *classes.samples(c)]
    pages = lambda n: [[*(x + -x % 8 or 8 for x in most)] for _, *most in menu.pages_for(c | {"positions": n}, *every)]
    c |= {"lengths": {str(n): dict(slots=slots, positions=n, pages=pages(n)) for _, slots, n, _ in PLANS["plan"]}}
    options = menu.engine(True) | ENGINE | {"toy": True, "tiles": ((7, None), (4, None))}
    return c | {"tiles": menu.tiles_for(classes.in_room(c), options, *every)}


def dealt(name, room, length, program):
    texts, batches = (top / f"{name}.{room}.{x}" for x in ("texts", "batches"))
    asked = [*map(json.loads, open(top / name / "requests"))]
    texts.write_text("".join(json.dumps(r) + "\n" for r in asked if len(r["prompt"] + r["reply"]) < length - 8))
    row.run(sys.executable, "batches.py", program, texts, batches, log=top / f"{name}.log")
    return batches / "0"


def whole(name, plan):
    """The same without tapes. Each room is laid as tests/menu.py lays a model, in DIR/ROOM/MODEL."""
    home, own = top / f"{name}.plan", model | {"settings": top / name}
    write = lambda own, name, home, *more: kit.run([*planner(own, name, home), *more], os.environ | dict(TAPE="", THIN=""))
    if not (home / "ranges.jsonl.class").exists():
        home.mkdir(exist_ok=True)
        find = lambda n, folder: write(own | {"positions": int(n)}, "proof", folder, "--words")
        members.find_words(home, classes.listed(top / "class")["lengths"], find, 0)
        write(own, "ranges", home)
    for room, slots, length, _ in PLANS[plan]:
        if not (proof := (out := top / room / name) / "out/batch.proof").exists():
            write(own | {"slots": slots, "positions": length}, "proof", home / room)
            (out / "words").mkdir(parents=True, exist_ok=True)
            for path in (top / name).iterdir():
                path.name == "requests" or row.link_to(path, out / path.name)
            for path in *home.glob("ranges.jsonl*"), *home.glob(f"{room}/*.jsonl*"):
                shutil.copy(path, out / path.name.replace("ranges", "once").replace("proof", "program").replace(".jsonl", ""))
            for path in "words/all", "program.words":
                shutil.copy(out / "once.words", out / path)
            shutil.copy(dealt(name, room, length, out / "program"), out / "requests")
            (out / "layout").touch()
            words, log = ("--model", menu.model.__file__), top / f"{name}.log"
            files = [x for y in ("receipts", "openings", "layout") for x in (f"--{y}", f"{proof}.{y}")]
            if (first := top / "a" / name) == out:
                row.run(sys.executable, "tests/prove.py", out, out / "out", "cpu/prove", *words, log=log)
                [shutil.copy(out / "out" / x[2:], y) for x, y in zip(files[::2], files[1::2])]
            else:  # It takes both secret stacks as they are.
                shutil.copytree(first / "out", out / "out", ignore=shutil.ignore_patterns("index.*", "batch.*"))
                shutil.copy(first / "safeguard.once", out)
                (out / "replay").mkdir()
                words += "--test-keys", "--keep", out / "out/keep", "--weights", out, "--replay", out / "replay"
                index = master.alone(out / "setup", "index", out / "index")
                row.run("cpu/prove", index, out / "out/unused", *words, log=log)
                row.run("cpu/prove", out / "program", proof, *words, "--requests", out / "requests", *files, log=log)
        words = "--words", out / "once.words"
        said("YES", out / "once.class", out / "out/weights.proof", out / "out/keep", *words)
        alike.setdefault(room, set()).add(record.digest(out / "program.class", out / "once.class"))
        yield out / "program.class", proof, out / "out/keep", *words


def proved(name, plan):
    """Yields each room's thin program, proof and keep. The further plan takes the first one's master."""
    out, own = top / plan, model | {"rooms": PLANS[plan], "settings": top / name}
    home, ahead = out / (n := str(1 + MEMBERS.index(name))), name + ".other" * (plan != "plan")
    keep, both, replay = (top / f"{ahead}.{x}" for x in ("keep", "both", "replay"))
    (home / "link.jsonl").exists() or kit.plan(own, out, partial(planner, own), n)
    index = top / f"{plan}.index"
    both.mkdir(exist_ok=True), replay.mkdir(exist_ok=True), (keep / "master").mkdir(parents=True, exist_ok=True)
    for path in *(top / name).iterdir(), *home.glob("tape*"), home / "words":
        row.link_to(path, both / path.name)

    def prove(program, proof, keep, *words):
        words = "--keep", keep, "--weights", both, "--test-keys", "--replay", replay, *words
        row.run("cpu/prove", program, proof, "--model", menu.model.__file__, *words, log=top / f"{ahead}.log")

    if not (keep / "safeguard.proof").exists():
        [row.link_to(x, keep / "master" / x.name) for x in top.glob(f"{name}.keep/master/weights.*") if ahead != name]
        for step, folder, _ in row.setups(out, keep):
            (ahead, step) == (f"{name}.other", "master") or prove(home / f"{step}.jsonl", folder / "unused", folder)
        kit.indexed(out, index, row.ROOT / "cpu/prove")
        [shutil.copy(x, keep) for x in index.glob("*.seal")]
        for stack, once in kit.ONCE.items():
            prove(home / Path(once).name, keep / f"{stack}.proof", keep, "--index", index / f"{Path(once).stem}.index")
    (kits := top / f"{plan}.kit").exists() or kit.make(out, keep, kits)
    for stack, once in kit.ONCE.items():
        said("YES", kits / PLANS[plan][0][0] / f"{Path(once).stem}.thin", keep / f"{stack}.proof", keep)
    for room, _, length, _ in PLANS[plan]:
        if not (proof := top / f"{name}.{room}.proof").exists():
            files = [x for y in ("receipts", "openings", "layout") for x in (f"--{y}", f"{proof}.{y}")]
            batch = dealt(name, room, length, out / room / "proof.jsonl")
            prove(home / room / "proof.jsonl", proof, keep, "--requests", batch, "--index", index / f"{room}.index", *files)
        yield kits / room / "proof.thin", proof, keep


if not (top / "class.json").exists():
    (job := get_context("fork").Process(target=lambda: (top / "class.json").write_text(json.dumps(made())))).start(), job.join()
for plan, rooms in PLANS.items() if (thin := sys.argv[2] == "thin") else ():
    if not (top / plan / "record").exists():
        first = model | {"rooms": rooms, "settings": top}
        kit.plan(first, top / plan, partial(planner, first))
        kit.sample(top / plan, partial(planner, first))
alike = {}
for name in sys.argv[3:] or MEMBERS:
    found, scores, all_rooms = set(), {}, [x for plan in PLANS for x in (proved if thin else whole)(name, plan)]
    for program, proof, *rest in all_rooms:
        found.add(re.search(r"^weights (\w+)", told := said("YES", program, proof, *rest), re.M)[1])
        print(name, told.splitlines()[-1], flush=True)
        for r in map(json.loads, open(f"{proof}.receipts")):
            scores.setdefault(repr([r[key] for key in ("seed", "prompt", "reply")]), []).append(r["score"])
    assert len(found) == 1, found
    assert max(map(len, scores.values())) >= 3 and all(x == x[:1] * len(x) for x in scores.values()), scores
    for (program, *_), (_, *rest) in permutations(all_rooms, 2):
        said("NO", program, *rest)
assert all(len(x) == 1 for x in alike.values()), "the class's programs depend on the model"
print("ok")
