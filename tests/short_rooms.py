# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rooms of two lengths and a lone plan have one ID for the weights and one for the safeguard, and refuse each other's proofs, indexes and texts, on a toy.

python3 tests/short_rooms.py DIR ten|exact [packed]      A second run keeps what the first has planned and proved.
"""

import json
import re
import shutil
import subprocess
import sys
from functools import partial
from itertools import permutations
from pathlib import Path

import row
import kit
from plan import common, first_visit

top, kind, TAPE = Path(sys.argv[1]).resolve(), sys.argv[2], "12 5 24 80 9"  # One size lets the rooms' tapes be crossed.
weights, (model, more, name) = top / "weights", row.TOYS[kind]
model |= {"settings": weights, "turns": 128} | dict.fromkeys(sys.argv[3:], True)
plans = {"rooms": model | {"rooms": [["a", 2, 64, TAPE], ["b", 1, 128, TAPE]]}, "lone": model}
common.ROOM = 2e9


def prove(program, proof, keep, both, *words):
    model = "--model", f"functions/{name}/model.py", "--replay", top / "replay"
    words = "--keep", keep, "--weights", both, "--test-keys", *model, *words
    row.run("cpu/prove", program, proof, *words, log=top / "log")


def beside(both, out, crossed=False):
    both.mkdir(exist_ok=True)
    for path in *weights.iterdir(), *out.glob("0/tape*"):
        row.link_to(path, both / ({"tape0": "tape1", "tape1": "tape0"}.get(x := path.name, x) if crossed else path.name))
    return both


def commit(out, keep, both):
    for step, folder, _ in row.setups(out, keep):
        prove(out / f"0/{step}.jsonl", folder / "unused", folder, both)
    kit.indexed(out, keep, row.ROOT / "cpu/prove")
    for stack in kit.ONCE:
        prove(out / kit.ONCE[stack], keep / f"{stack}.proof", keep, both, "--index", keep / common.indexes(out)[out / kit.ONCE[stack]])


def files(proof):
    return [x for y in ("receipts", "openings", *["layout"] * len(sys.argv[3:])) for x in (f"--{y}", f"{proof}.{y}")]


def said(word, *words):
    told = subprocess.run([first_visit.VERIFIER, *words, "--toy"], stdout=subprocess.PIPE, text=True).stdout
    assert told.splitlines()[-1].startswith(word), ("false accept: " * (word == "NO") + told, words)
    return told


if not weights.exists():
    weights.mkdir(parents=True)
    row.toy_weights(kind, weights, "turns=128")
    texts = [*map(json.loads, open(weights / "requests"))]
    (top / "b").write_text(json.dumps(texts[0] | {"prompt": (texts[0]["prompt"] * 90)[:80], "reply": [3] * 9}) + "\n")
(top / "replay").mkdir(exist_ok=True)
ids, made = {"weights": set(), "safeguard": set()}, []
for plan, record in plans.items():
    out, keep, own = (top / f"{plan}.{x}" for x in ("plan", "keep", "kit"))
    (out / "record").exists() or kit.plan(record, out, partial(row.planner, record, more=more, toy=True))
    both = beside(top / f"{plan}.weights", out)
    if not (keep / "safeguard.proof").exists():
        commit(out, keep, both)
    own.exists() or kit.make(out, keep, own)
    for program in kit.batches(out):
        room = program.parent.relative_to(out)
        proof, batches = (top / f"{plan}.{room.name}.{x}" for x in ("proof", "batches"))
        if not proof.exists():
            texts = top / "b" if room.name == "b" else weights / "requests"
            row.run(sys.executable, "batches.py", program, texts, batches, log=top / "log")
            prove(program, proof, keep, both, "--index", keep / common.indexes(out)[program], "--requests", batches / "0", *files(proof))
        told = said("YES", own / room / "proof.thin", proof, "--keep", keep, *files(proof))
        [ids[stack].add(re.search(rf"^{stack} (\w+)", told, re.M)[1]) for stack in ids]
        made.append((own / room, proof, keep))
assert [*map(len, ids.values())] == [1, 1], ids
for once in *kit.ONCE.values(), *kit.LINKS:
    assert len({(top / f"{plan}.plan/{once}.thin").read_bytes() for plan in plans}) == 1

for (own, _, keep), (other, proof, theirs) in permutations(made, 2):
    for stacks in keep, theirs:
        said("NO", own / "proof.thin", proof, "--keep", stacks, *files(proof))
    if (own / "proof.seal").read_bytes() != (other / "proof.seal").read_bytes():
        said("NO", other / "proof.thin", proof, "--keep", theirs, "--seal", own / "proof.seal", *files(proof))

out, false = top / "rooms.plan", top / "false"
crossed = beside(top / "crossed", out, True)
if not (false / "a.proof").exists():  # An index with another room's tape gets no yes, and serves no batch.
    false.mkdir(exist_ok=True)
    prove(out / "a/index.setup.jsonl", false / "unused", false, crossed)
    shutil.copy(false / "index.seal", false / "a.index.seal")
    words = "--index", false, "--requests", top / "rooms.a.batches/0", *files(false / "a.proof")
    prove(out / "a/proof.jsonl", false / "a.proof", top / "rooms.keep", crossed, *words)
try:
    sys.exit("false accept: a seal" * (not kit.seals(out, false)))
except SystemExit as why:
    assert "verifier fails" in str(why), why
for room in "ab":
    said("NO", top / f"rooms.kit/{room}/proof.thin", false / "a.proof", "--keep", top / "rooms.keep", *files(false / "a.proof"))
print("ok")
