# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rooms that share weights and safeguard (plan/common.py), on a toy: two with tapes, and two equal ones without, which share an index.

python3 tests/common.py DIR [plans]    With plans it proves nothing. A second run keeps what the first has planned and proved.
"""

import re
import os
import shutil
import subprocess
import sys
from contextlib import suppress
from functools import partial
from pathlib import Path
from unittest.mock import patch

import row
import kit
from plan import common, first_visit
from plan.audit import together

TOP, KIND = Path(sys.argv[1]).resolve(), "ten"
WEIGHTS, OUT, HOME, KEEP, KIT = (TOP / name for name in ("weights", "out", "out/0", "keep", "kit"))
ROOMS = [["a", 2, 64], ["b", 1, 128], ["c", 1, 64]]
MODEL = row.TOYS[KIND][0] | {"settings": WEIGHTS, "rooms": ROOMS}
PLANNER = partial(row.planner, MODEL, more=row.TOYS[KIND][1], toy=True)
common.ROOM = 2e9


def prove(program, proof, keep, *more, weights=TOP / "all"):
    (TOP / "replay").mkdir(exist_ok=True)
    row.run(
        "cpu/prove",
        program,
        proof,
        "--keep",
        keep,
        "--weights",
        weights,
        "--test-keys",
        "--model",
        "functions/ints/model.py",
        "--replay",
        TOP / "replay",
        *more,
        log=TOP / "log",
    )


def linked(folder, *tapes):
    """The weights, with these rooms' tapes in the places from 0 on."""
    folder.mkdir(exist_ok=True)
    for name, path in [(x.name, x) for x in (*WEIGHTS.iterdir(), HOME / "tapes")] + [
        (f"tape{i}", OUT / x / "0/tape") for i, x in enumerate(tapes)
    ]:
        (folder / name).is_symlink() or (folder / name).symlink_to(path)
    return folder


def expect(word, program, proof, *more):
    said = subprocess.run([first_visit.VERIFIER, program, proof, "--toy", *more], stdout=subprocess.PIPE, text=True).stdout
    print("/".join(program.parts[-2:]), proof.name, "says", said.splitlines()[-1])
    assert said.splitlines()[-1].startswith(word), "false accept" * (word != "YES")
    return said


def fails(what, report):
    print(f"{what}:", report.splitlines()[-1])
    assert "FAILS" in report


if not OUT.exists():
    WEIGHTS.mkdir(parents=True, exist_ok=True)
    row.toy_weights(KIND, WEIGHTS)
    kit.plan(MODEL, OUT, PLANNER)
a, b, c = (OUT / x / "proof.jsonl" for x in "abc")
names, guard = common.indexes(OUT), (HOME / "guard.jsonl", HOME / "guard.jsonl.index")
assert [*names.values()][:3] == ["a.index", "b.index", "c.index"]
for x in a, b, c:
    assert "AUDIT FAILS: no" not in (report := together([x, *guard, *kit.index_of(x)])), report
with patch("plan.audit.report.findings", lambda *_: os._exit(0)), suppress(SystemExit):
    assert not together([a, *guard]), "an audit that broke off has passed"
fails("no index's proof", together([a, *guard]))
fails("no check of the guard's index", together([a, guard[0], *kit.index_of(a)]))
fails("b's index", together([a, *guard, *kit.index_of(b)]))
fails("c's index", together([a, *guard, *kit.index_of(c)]))
if "plans" in sys.argv:
    sys.exit()

if not (KEEP / "safeguard.proof").exists():
    linked(TOP / "all", *"abc")
    for name, folder, _ in row.setups(OUT, KEEP):
        prove(HOME / f"{name}.jsonl", folder / "unused", folder)
    kit.indexed(OUT, KEEP, row.ROOT / "cpu/prove")
    for stack, name in kit.ONCE.items():
        prove(OUT / name, KEEP / f"{stack}.proof", KEEP, "--index", KEEP / names[OUT / name])
KIT.exists() or kit.make(OUT, KEEP, KIT)

ids = {
    re.search(
        r"^safeguard (\w+)", expect("YES", KIT / "a/guard.thin", KEEP / "safeguard.proof"), re.M
    )[1]
}
for name, slots, positions, *_ in ROOMS:
    program, proof = OUT / name / "proof.jsonl", TOP / f"{name}.proof"
    files = ["--receipts", TOP / f"{name}.receipts", "--openings", TOP / f"{name}.openings"]
    if not proof.exists():
        [*map(Path.unlink, (TOP / f"{name}.batches").glob("[0-9]*"))]
        row.run(sys.executable, "batches.py", program, WEIGHTS / "requests", TOP / f"{name}.batches", log=TOP / "log")
        prove(program, proof, KEEP, "--index", KEEP / names[program], "--requests", TOP / f"{name}.batches/0", *files)
    for own in KIT / name / "proof.thin", program:
        ids.add(re.search(r"^safeguard (\w+)", expect("YES", own, proof, "--keep", KEEP, *files), re.M)[1])
        expect("NO VERDICT", own, proof, "--keep", KEEP, "--seal", KEEP / f"{'ba'[name != 'a']}.index.seal")
assert len(ids) == 1
later = shutil.copytree(KEEP, TOP / "later", dirs_exist_ok=True)
prove(HOME / "guard-link.jsonl", TOP / "safeguard.link", later, "--index", KEEP / "guard.index")
expect("YES", KIT / "a/guard-link.thin", TOP / "safeguard.link")
expect("NO:", KIT / "b/proof.thin", TOP / "a.proof", "--keep", KEEP)
print("ok")
