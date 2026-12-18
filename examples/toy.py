# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A small made-up model from spec to verdict: plans, commits, proves one batch and makes the verifier key.

    python3 examples/toy.py DIR [--gpus 1|2] [--long]

start.py demo builds what it needs and calls it. DIR/example is then laid out like examples/stored.
With --long one request lies on two cards (spec/LONG.md).
DIR is new or empty. A second call goes on where the first stopped. A toy shows only that the programs work.
If the variable KL names Lean's programs (run/lean.py), the keys have schedules and are kept, so that check.py, called by hand, asks Lean's tool for toys too. The checks of start.py demo go without it.
"""

import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests"), str(ROOT / "tests/long")
import kit
import row
from functions.ends.revealed import told
from own import begun, set_aside, sheltered, usage
from plan.first_visit import VERIFIER
from record import STACKS
from run import examples
from statement import derive

if "".join(sys.argv[1:2])[:1] in "-":
    usage(__doc__)
if "--long" in sys.argv:
    import long_row  # It gives row.py other toys.

top, by = begun(sheltered(sys.argv[1]).resolve()), "cards" if "--gpus" in sys.argv else "cpu"
any(top.glob("[!.]*")) or (top / ".scratch").touch()
cards, kind = int(sys.argv[sys.argv.index("--gpus") + 1]) if by == "cards" else 2, "whole" if "--long" in sys.argv else "ten"
weights, plan, example = top / "weights", top / "plan", top / "example"
home, given, request = (
    plan / "0",
    example / "given",
    {"prompt": [5, 7, 9], "reply": [0] * 4, "seed": "11" * 32, "temperature": 0},
)
request["prompt"] += [7 * i % 1000 for i in range(507)] * (
    kind != "ten"
)  # Its reply goes on from the first card to the second.

if not (home / "batches/0").exists():
    print("planning", flush=True)
    set_aside(top, weights, plan)
    weights.mkdir(parents=True)
    (_, requests), (model, more, _) = row.toy_weights(kind, weights), row.TOYS[kind]
    if (kind, cards) == ("ten", 2):
        model = derive.recorded(*examples.listed("toy"), examples.laid())
    model = {"settings": weights} | kit.laid(model, plan) | {"cards": cards} | dict.fromkeys(["moves", "plans"] * bool(row.KL), True)
    (head := weights / "head/lines").write_bytes(
        bytes(head.stat().st_size)
    )  # All logits are equal, so the greedy token is 0.
    requests.write_text(json.dumps(request) + "\n")
    kit.plan(model, plan, lambda name, out: row.planner(model, name, out, more, True))
    row.lay(plan, weights, requests)
if not (home / f"batch.{by}.proof").exists():
    print("proving", flush=True)
    row.prove_toy(plan, kind, "0", by)
if not (example / "kit.txz").exists():
    set_aside(top, example)
    (given / "keep").mkdir(parents=True)
    for path in *(home / by / "public").glob("*.names"), *(home / by).glob("*index.seal"):
        shutil.copy(path, given / "keep")
    for path in home.glob(f"*.{by}.proof*"):
        if path.suffix == ".proof":
            shutil.copy(path, given / ("proof" if "batch" in path.name else "keep/" + path.name.replace(f".{by}", "")))
    (example / "ids").write_text(
        json.dumps({path.stem: path.read_bytes().hex() for path in (home / by / "public").glob("*.id")}) + "\n"
    )
    (example / "requests").write_text(json.dumps(request | {"limit": 4}) + "\n")
    kit.make(plan, given / "keep", example / "kit")
    words = [f"--{kind}={x}={given}/keep/{x}.{end}".split("=", 1) for x in STACKS for kind, end in (("head", "proof"), ("names", "names"))]
    words += ["--seal", example / "kit/proof.seal"], ["--openings", openings := home / f"openings.{by}"]
    words = VERIFIER, example / "kit/proof.thin", given / "proof", "--toy", *sum(words, [])
    own = [json.loads(next(line for line in open(home / f"receipts.{by}") if request["seed"] in line))]
    [own] = told(own, openings.read_text(), subprocess.check_output(words, text=True))
    (given / "receipts").write_text(json.dumps(own) + "\n")
    [x.unlink() for x in given.glob("keep/*.seal")]  # Only the kit's maker reads them.
    row.KL and row.run(sys.executable, "run/lean.py", "keep", plan)
