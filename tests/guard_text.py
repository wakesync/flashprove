# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
"""From a block's text to the client, on the toy of tests/client.py. Safeguards that differ from the text get no yes.

python3 tests/guard_text.py
"""

import json
import re
import shutil

import client as toy
from client import FOLDER, KEEP, OUT, PLAN, WEIGHTS, expect, first_visit, kit, row, safeguard
import from_text
from functions.ends import spelled

GUARDS = """constraints S for Toy {
  start_token = 5
  tokenizer = file(0x%s)
  code = Regex("7.?9", on = prompt, control = read)
  topic = Probe(at = layer[1].input, pool = last_token, threshold = -1000000000)
  cut = Piece
  %s
  flag = topic and not code
  reveal = [flag, cut, score]
}
"""


def lay(**changed):
    safeguard.write(WEIGHTS, **right | changed)
    shutil.rmtree(OUT / "master", ignore_errors=True)
    toy.commit(OUT / "master", "master")


shutil.rmtree(OUT, ignore_errors=True)
for folder in FOLDER / "keep", OUT / "replay":
    folder.mkdir(parents=True)
toy.write_weights(WEIGHTS, toy.made_up_settings(shape := toy.SIZES["small"][0], 2), 2, 64)
(head := WEIGHTS / "head/lines").write_bytes(bytes(head.stat().st_size))
(texts := OUT / "texts").mkdir()
(texts / spelled.digest(file := spelled.written({i: b"%x" % i for i in range(1248) if i != 5}))).write_bytes(file)
rules = GUARDS % (spelled.digest(file), re.search(r"score = [^)]*\)", (from_text.EXAMPLES / "toy.constraints").read_text())[0])
shared = dict(batching="shared", keys="[Key(length = 64, slots = 2)]", shown="[batch_count, places, lengths, renewals]")
model = from_text.model(WEIGHTS, texts, rules, **shared) | toy.MOVES
kit.plan(model, PLAN, lambda name, out: row.planner(model, name, out, row.SMALL, True))

probes = toy.random.integers(-99, 99, (3, 1, shape["width"])) * [[[0]], [[1]], [[0]]]
right = dict(
    probes=probes,
    thresholds=[-(10**9)],
    counts=[1],
    question=[3],
    steps=spelled.steps(["7.?9", None], [False, True], file, 1280)[0],
)
safeguard.write(WEIGHTS, **right)
row.with_tape(WEIGHTS, PLAN / "0")
lay()
toy.new_copy("proof", weights="ranges", safeguard="0/guard")
kit.make(PLAN, FOLDER / "keep", OUT / "kit")
toy.ask_lean()
requests = [
    {"prompt": prompt, "reply": [0] * 4, "seed": "11" * 32, "temperature": 0, "extra": 1, "number": i}
    for i, prompt in enumerate(([5, 7, 9], [5, 7, 5, 9]))
]
(OUT / "batch").write_text("".join(json.dumps(r) + "\n" for r in requests))
receipts = toy.prove_batch()
toy.IDS.update({path.stem: path.read_bytes().hex() for path in KEEP.glob("public/*.id")})
expect(0, "exact; bits: none set", toy.own(requests[0], receipts[0]))
expect(0, "exact; bits: policy", own := toy.own(requests[1], receipts[1]))
told = (path := OUT / "kit/spec").read_text()
path.write_text(told.replace("layer[1]", "layer[0]"))
expect(3, "other texts", own)

for changed in (
    dict(probes=probes[[1, 1, 0]]),
    dict(thresholds=[0]),
    dict(counts=[2]),
    dict(steps=spelled.steps(["7.?9", None], [True, True], file, 1280)[0]),
):
    lay(**changed)
    try:
        toy.new_copy("proof", safeguard="0/guard")
    except SystemExit:  # A proof that fails by itself asks nothing.
        pass
    print(
        said := first_visit.run(
            first_visit.VERIFIER, OUT / "kit/guard.thin", FOLDER / "keep/safeguard.proof", "--toy", ends=[1]
        ).splitlines()[-1]
    )
    assert "check fails" in said
print("ok")
