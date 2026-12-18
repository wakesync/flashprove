# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The list names published pins and kits, and a made-up plan is listed until a file changes: python3 tests/published.py DIR"""

import os
import re
import sys
from argparse import Namespace
from contextlib import redirect_stdout
from functools import partial
from pathlib import Path
from signal import alarm

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import kit as kit_py
from own import scratch, take
from plan.taped import working
from plan.thin import WRITTEN
from run import lean, published, setup

kits = (published.ROOT / "client/kits.txt").read_text()
for _, _, kit, name, _, _, *pins in published.rows("plan"):
    assert pins and {*pins} <= {*lean.PINS} and kit in kits, name
first, *labels = (published.ROOT / "client/src/road/labelled.txt").read_text().splitlines()
due = [f"{kind} {y}" for x, index in WRITTEN.values() for kind, y in (("program", x), ("index", index), ("link", x))[: 2 + (len(x) > 64)]]
assert not re.search(r"\w{64}", first) and sorted(re.sub("^[0-9a-f]{64} ", "", x) for x in labels) == sorted({*due} - {"index -"}), "a label has one file of a kind"

plan = (work := scratch(sys.argv[1])) / "plan"
texts = dict.fromkeys(["proof.jsonl", "0/tape/addresses", "0/root.jsonl", "0/root.jsonl.moves"], 5000)
texts |= {"proof.jsonl.class": 0, "proof.jsonl.moves.plans": 2500, "proof.jsonl.moves.real.plans": 1500}
for name, n in (texts | {"samples/0/proof.jsonl": 9, "0/guard.jsonl.seal": 9}).items():
    (plan / name).parent.mkdir(parents=True, exist_ok=True)
    (plan / name).write_bytes(os.urandom(n))
(plan / "record").mkdir()
(plan / "record/record.json").write_text('{"function": "menu"}')
(par := plan / "record/par").write_text(bare := "{\n  shown = [a]\n}\n")
(plan / "tape").symlink_to("0/tape")
(plan / "0/first").symlink_to("../tape/addresses")
published.LIST = work / "list"
published.pins, published.kit_of = lambda out: (lean.PINS[:1], lean.PINS[-1:]), lambda *_: ("ab"[(plan / "0/root.jsonl").exists()], "-")


def refuses(why, call, *words):
    try:
        call(*words)
    except (SystemExit, OSError) as end:
        assert why in str(end), end
    else:
        raise AssertionError(f"false accept: {why}")


with open(published.LIST, "w") as file, redirect_stdout(file):
    published.lines(plan, plan)
    (plan / "0/root.jsonl").rename(work / "root")
    published.lines(plan, plan)
    (work / "root").rename(plan / "0/root.jsonl")
(plan / "record/record.json").write_text('{"safeguard": {}, "function": "menu"}')
for name in "1", "proof.jsonl.fit", "examined", "proof.jsonl.own", "0/setup.jsonl.own", "0/.own", "0/own", "10":
    (plan / name).touch()
    assert bool(published.listed(plan)) == (name in ("1", "proof.jsonl.fit", "examined")), name
    (plan / name).unlink()
for name in "0/tmpab_01234", "tmpab_01234", "record/tmpab_01234":
    (plan / name).mkdir(parents=True), (plan / name / "seal").touch()
    assert bool(published.listed(plan)) == (name[0] == "0") and (plan / name in published.handed(plan)) == (name[0] != "0")
    (plan / name / "seal").unlink(), (plan / name).rmdir()
for was, now in ("  s", "   linked = 7 # x\n s"), ("\n", "\r\n"), ("]", ", roots]"), ("]", ", roots]\n  linked = 7"):
    par.write_bytes(bare.replace(was, now).encode())
    assert bool(published.listed(plan)) == now.endswith("7"), now
with working(plan / "ranges.jsonl") as left:
    Path(left, "head").touch()
    assert published.listed(plan)
for to in work, "0/guard.jsonl.seal", "proof.jsonl.moves.plans":
    (plan / "setup.jsonl").symlink_to(to)
    assert not published.listed(plan)
    refuses("no plain file", published.lines, plan, plan)
    (plan / "setup.jsonl").unlink()
(plan / "0/root.jsonl").rename(work / "root")
assert published.listed(plan)[2] == "a"
(work / "root").rename(plan / "0/root.jsonl")
assert published.listed(plan)[2] == "b"
published.pins = lambda out: (["0"], [])
refuses("isn't listed", published.lines, plan, plan)
told = published.LIST.read_text()
published.LIST.write_text(told.replace("plan", "sampled"))
assert published.sampled(plan) and not published.listed(plan)
refuses("wasn't planned here", setup.trusted, plan, False)
published.LIST.write_text(told)

# Setup takes a listed plan from anyone, but nothing that the sum leaves out.
(plan / "1").mkdir()
(plan / "1/master.jsonl").touch()
vars(setup).update(o=Namespace(plan=plan), of_class=True, toy=False)
assert setup.trusted(plan, False)
assert not {"1", "master.jsonl", "root.jsonl.moves", "guard.jsonl.seal"} & {x.name for x in setup.taken(True)}
for name in "setup1.jsonl", "0/twin.jsonl":
    (plan / name).mkdir()
    (plan / name / "x.seal").touch()
    refuses("no part", setup.taken)
    (plan / name).rename(work / name[2:])
(plan / "0/twin.jsonl").symlink_to("../later.seal/twin.jsonl")
refuses("no plain file", setup.taken)
(plan / "later.seal").mkdir()
(plan / "later.seal/twin.jsonl").touch()
setup.known = True
refuses("no part", setup.programs, work / "copy")
(plan / "0/twin.jsonl").unlink()
(plan / "0/ranges.jsonl").touch()
refuses("has changed", setup.programs, work / "other")
(work / "other/0/ranges.jsonl").unlink()
assert published.copied(work / "other") and (work / "other/record/record.json").read_text() == '{"function": "menu"}\n'
assert published.spelled(b'{"safeguard": {}, "function": "menu"}') == b'{"function": "menu"}\n'
refuses("wasn't planned here", setup.trusted, plan, False)
refuses("wasn't planned here", published.strangers, plan, False)
assert published.strangers(work / "other", False) == "b"
(piped := work / "piped").mkdir(), os.mkfifo(piped / "a.jsonl")
refuses("wasn't planned here", published.strangers, piped)
refuses("No verifier key", published.held, plan / "record", "b")
take(plan)
assert not setup.trusted(plan, False) and not published.strangers(plan, False)

# A step among many may ask for room itself.
alarm(60)
kit_py.abreast([int] * 200, [(partial(kit_py.held, 1e15, int), 0)])
print("ok")
