# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Long programs plan from texts, with a classifier too, and take no judge. The weights' frame is the same in all.

python3 tests/long/long_text.py DIR
"""

import json
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

import long_row
import from_text
import row
from functions.ends import once as guard_once, spelled
import record
from plan.audit import audit

out, (model, more, _) = Path(sys.argv[1]).resolve(), row.TOYS["whole"]
(out / "weights").mkdir(parents=True, exist_ok=True)
row.toy_weights("whole", out / "weights")


def planned(name, model, program="proof"):
    row.run(
        sys.executable,
        "-m",
        *row.planner(model | {"settings": out / "weights"}, program, out / name, more, True),
        log=out / f"{name}.log",
    )
    return json.loads(next(open(out / name / f"{program}.jsonl")))


def body(name):
    return (out / name / "proof.jsonl").read_text().split("\n", 1)[1]


model |= {"safeguard": dict(question=3, clear=9)}
halved = {"slots": 2, "positions": 512, "safeguard": dict(question=3, clear=9, classifier=40, window=300)}
rules = (from_text.EXAMPLES / "toy.constraints").read_text().replace("after_question", "after_question, window = 300")
rules = rules.replace("piece = ", "classified = Classifier(prompt_length = 40, expect = 9) piece = ").replace("piece,", "classified, piece,")
said = from_text.model(out / "weights", out / "texts", rules, keys="[Key(length = 1024, slots = 2)]")
with ThreadPoolExecutor(5) as pool:
    first = ("usual", model), ("halved", model | halved), ("once", model, "ranges"), ("said", said), ("said-once", said, "ranges")
    frames = [x["model"] for x in pool.map(lambda x: planned(*x), first)]
    assert len({*frames[:3]}) == len({*frames[3:]}) == 1 and body("said") == body("halved")
judge = dict(question=3, clear=9, patterns=0, judge=36, names=[["answer", 1], ["cut", 3]], shown=[1])
try:
    record.checked(model | {"safeguard": judge}, out / "judge")
except SystemExit as no:
    assert "not for long" in str(no), no
else:
    sys.exit("taken")
(tapes := out / "spelled/tapes").mkdir(parents=True, exist_ok=True)  # Public expressions
(tapes / (tokens := spelled.digest(file := spelled.written({i: b"%x" % i for i in range(99, 999)})))).write_bytes(file)
planned("spelled", model | {"safeguard": dict(question=3, clear=9, expressions=["ab", None], token_bytes=tokens)})
guard_once.plan(out / "spelled/setup.jsonl").write(guard := out / "spelled/guard.jsonl")
assert "passed" in (report := audit(guard)), report
print("text ok")
