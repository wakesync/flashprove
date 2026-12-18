# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class of three families that kit.py plans from its first sample, and six made-up models that join it, for tests/rehearse.py.

TINY=1 CELLS=1 [LONG=0 [FAR=2 JOIN='{"own": 2}']] python3 tests/joined.py KL
With LONG the class has two length keys, a and b, and with FAR two families and requests of two chunks in b. tests/rehearse.py takes MEMBER/KEY.
SET has more settings of the engine, such as {"slopes": 1024}.
"""

import json
import os
import shutil
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor
from difflib import SequenceMatcher
from functools import partial
from multiprocessing import get_context
from pathlib import Path
from unittest.mock import patch

import menu
import kit
import record
from functions.ends import once as second
from functions.menu import rules
from plan import link, members
from plan.engine import Table
from plan.first_visit import header_of
from plan.program import Program

FAR, LONG, SET = menu.FAR, "LONG" in os.environ, json.loads(os.environ.get("SET", "{}"))
OUT = menu.ROOT / f"out/joined{'-long' * LONG}{'-far' * bool(FAR)}{'-set' * bool(SET)}"
PLAN, MADE = OUT / "plan", OUT / "made"
MEMBERS = ("narrow" if FAR else "first", "fuller", "uneven", "broader", "short", "front")[: 3 if FAR else 4 if LONG else None]
ROOMS = [["a", 2, 128], ["b", 2, 256]] if FAR else [["a", 4, 64], ["b", 2, 128]] * LONG
REQUIRE = dict(weights=dict(pair=[64] * 3, last=[64] * 3))
REQUIRE["activations"] = [
    dict(length=x[2], max=64, tail=[64] * 3, checkpoints=16, row_scalars=128, merge=512) for x in ROOMS or [[0, 0, 64]]
]
REQUIRE |= {"causal_heads": 64} if FAR else {}
TAPES = {} if LONG or SET else dict(proof="12 5 44 72 44", ranges="12 5 52 88 34", guard="11 2 45 38 7")
NAMES = dict(setup="setup", proof="program", ranges="once", guard="safeguard.once", link="weights.link")
NAMES["guard-link"] = "safeguard.link"
made = defaultdict(lambda: defaultdict(list))


def described(name=None):
    """The record of the class, or of a member."""
    return dict(
        function="menu", frame=str(MADE), safeguard={}, moves=True, plans=True, settings=MADE / name if name else PLAN
    ) | (dict(rooms=ROOMS, packed=True) if ROOMS else {})


def plan(number=None, name=None):
    kit.plan(model := described(name), PLAN, partial(record.planner, model, toy=True), number, TAPES)


def lines(path):
    return Path(path).read_bytes().partition(b"\n")[2]


def again(name, home, member, work):
    """Plans the kit's program once more, in this process, and asks for the same text. Returns its buffers, tables and streams."""
    room, _, kind = name.rpartition("/")
    (work / room).mkdir(parents=True)
    path, setup, header = (
        work / f"{name}.jsonl",
        home / f"{'guard.' * ('guard' in name)}setup.jsonl",
        header_of(members.own(PLAN, home, name)),
    )
    sizes = "tape" in header and " ".join(map(str, [header["tape"]["unit"], *header["tape"]["blocks"]]))
    made.clear()
    if name == "guard":
        second.plan(setup, "plans", thin=sizes).write(path)
    elif "link" in name:
        link.plan(setup, "weights" if name == "link" else "safeguard", f"{path}.moves", plans=True, thin=True)
    else:
        for found in (home if member else PLAN).glob("proof.jsonl.*"):
            found.suffix in (".words", ".names", ".axes", ".share") and shutil.copy(found, work)
        (work / "proof.jsonl.grounds").touch()
        own = described(member) | ({"follows": str(PLAN / f"{name}.jsonl")} if member else {})
        argv, sys.argv = sys.argv, [*map(str, kit.in_room(partial(record.planner, own, toy=True), own, name, work))]
        shared = {"COMMON": json.dumps({"room": "ab".index(room)})} if room else {}
        with patch.dict(os.environ, {"TAPE" if kind == "proof" else "THIN": sizes} | shared):
            rules.main(menu.Ranges if name == "ranges" else None)
        sys.argv = argv
    kept = members.own(PLAN, home, name)
    assert lines(path) == lines(kept), f"{kept} is another program"
    for text in (
        ()
        if member
        else (x for x in path.parent.glob("*.moves*") if x.suffix not in (".texts", ".bound", ".keyed"))
    ):
        assert text.read_bytes() == kept.with_name(text.name).read_bytes(), f"{text.name} isn't the class's"
    [own] = (x for x in made.values() if str(path) in x["write"])
    return own


def noted(kind, name, what):
    def new(self, *more, old=getattr(kind, name), **named):
        out = old(self, *more, **named)
        made[more[0] if kind is Table else self][name].append(what(self, out, *more))
        return out

    setattr(kind, name, new)


def lay(kl, member, name, out):
    """Fills the folder for tests/prove.py with the member's programs and the class's schedules.
    Returns what the member has in place of the first sample's buffers, tables and streams."""
    kit.settle(Path(kl).resolve())
    member, _, room = member.partition("/")
    home, name = PLAN / str(1 + MEMBERS.index(member)), f"{room}/" * bool(room and name == "proof") + name
    for path in *(MADE / member).iterdir(), *home.glob("tape*"), home / "words":
        room and path.name in ("requests", "layout") or (out / path.name).symlink_to(path)
    for old, new in NAMES.items():
        at = f"{room}/{old}" if room and old == "proof" else old
        own = [x for x in home.glob(f"{at}.jsonl*") if not {".moves", ".seal"} & {*x.suffixes}]
        for path in *own, *(first := members.own(PLAN, PLAN / "0", at)).parent.glob(f"{first.name}.moves*"):
            (out / path.name.replace(f"{old}.jsonl", new)).symlink_to(path)
    for x, folder in ("guard", home), ("index", PLAN / room):
        (out / f"{x}.setup").symlink_to(folder / f"{x}.setup.jsonl")
    if room:
        (out / "tape").symlink_to(PLAN / room / "0/tape")
        asked = map(json.loads, open(MADE / member / "requests"))
        (out / "asked").write_text("".join(json.dumps({key: r[key] for key in r.keys() - {"number", "extra"}}) + "\n" for r in asked))
        subprocess.run([sys.executable, "batches.py", out / "program", out / "asked", out / "batches"], check=True)
        shutil.copy(out / "batches/0", out / "requests")
    for old, new in ("once", "weights.link"), ("safeguard.once", "safeguard.link"):
        shutil.copy(out / f"{old}.moves.bound", out / f"{new}.moves.bound")
    noted(Program, "new", lambda p, a, *_: a.buffer.name)
    noted(
        Program, "random", lambda p, a, *_: next(x for x in reversed(p.lines) if a.buffer in x.writes).fields["label"]
    )
    noted(Program, "write", lambda p, _, path: str(path))
    noted(Table, "__init__", lambda t, *_: t)
    words = name, home, member, out / "own.again"
    with get_context("fork").Pool(1) as pool:  # A schedule after another plan in one process gets another text.
        own = "link" in name and pool.apply(again, words)
    first = again(name, PLAN / "0", None, out / "first.again")
    own = own or name != "guard" and again(*words)
    assert own or lines(home / "guard.jsonl") == lines(PLAN / "0/guard.jsonl")
    own, stem = own or first, lambda x: x.rpartition(".")[0]
    runs = SequenceMatcher(None, *([*map(stem, x["new"])] * ("link" in name) for x in (first, own)), False)
    found = {first["new"][i + k]: own["new"][j + k] for i, j, n in runs.get_matching_blocks() for k in range(n)}
    for key in "random", "__init__":
        found |= zip(first[key], own[key], strict=True)
    assert all((t.name, t.shape, t.R) == ((u := found[t]).name, u.shape, u.R) for t in first["__init__"])
    print(sum(x != y for x, y in found.items() if not isinstance(x, Table)), "buffers and streams have other numbers")
    return found


if __name__ == "__main__":
    lengths = dict(slots=2, lengths=[x[1:] for x in ROOMS], long=128, positions=128) if ROOMS else {}
    MADE.with_suffix(".json").exists() or menu.main(
        "made", *MEMBERS, json.dumps(dict(layers=2, folder=str(MADE)) | lengths | ({} if FAR else dict(packed=True)))
    )
    c = json.loads((file := MADE.with_suffix(".json")).read_text())
    host = [2, 1, 1, int(not FAR), c.get("most_picks", 4), c.get("grain", 256), 1, ROOMS[-1][2] if ROOMS else 64]
    file.write_text(json.dumps(c | {"engine": c["engine"] | SET, "host": host, "require": REQUIRE}))
    kit.settle(Path(sys.argv[1]).resolve())
    plan()
    with ThreadPoolExecutor() as pool:
        [*pool.map(plan, "123456", MEMBERS)]
