# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Steps of tests/reference_road.sh, on toys.

    python3 tests/reference_road.py lay OUT TEXT ...                 writes them in canonical form, with their files; a class's file gives its model
    python3 tests/reference_road.py frame MODEL CLASS                gives the class's file this model of tests/narrow
    python3 tests/reference_road.py plan TEXTS OUT SETTINGS [HOST]   plans each key's batch from these texts alone, in OUT/NAME
    python3 tests/reference_road.py judged PAIRS DIR                 compares a judge's bits with what eval printed
    python3 tests/reference_road.py told RECEIPTS COMPUTED           compares scores and bits of verified receipts with what eval printed
"""

import json
import os
import re
import sys
from pathlib import Path

sys.path[:0] = str(Path(__file__).resolve().parent.parent), str(Path(__file__).resolve().parent)
"LONG_ROW" in os.environ and sys.path.append(sys.path[1] + "/long")
import kit
import record
import row
from statement import derive, keys, spec, specified
from written import lines

"LONG_ROW" in os.environ and __import__("long_row")


def batch(model, out, name="proof"):
    kind = next((x for x in row.TOYS.values() if x[0]["function"] == model["function"]), ({}, row.QUICK))
    name = "total" if out.name.endswith("-total") else name
    row.run(sys.executable, "-m", *row.planner(model, name, out, kind[1], True), log=out.with_suffix(".log"))


def lay(out, model, *paths):
    out.mkdir(exist_ok=True)
    if model.suffix == ".json":
        c, model = json.loads(model.read_text()), out / "model"
        model.write_text(re.sub(r"coefs = (by_layer\()?file\(\w+\)(?(1)\))", "coefs = private", c["pattern"]))  # The toy's have another shape.
        [(out / name).write_bytes(spec.filed(x)[0]) for name, x in c.get("files", {}).items()]
    texts, files = specified.texts(*specified.given(model, *paths)), specified.named_files([model, *paths])
    [(out / name).write_bytes(x) for name, x in ({name: x.encode() for name, x in texts.items()} | files).items()]


def frame(model, host):
    from narrowed import framed

    host.write_text(json.dumps((c := json.loads(host.read_text())) | {"pattern": framed(model.read_text(), c)}))


def plan(texts, out, settings, host=None):
    model = kit.laid(derive.recorded(*specified.given(*map(texts.joinpath, keys.names(texts))), texts, host), out)
    model |= {} if model["function"] == "ints" else {"settings": Path(settings)}
    for name, (own, _) in (record.rooms(model) or {"one": (model, None)}).items():
        (out / name).mkdir(parents=True)
        batch(own, out / name)
        host and batch(own, out / name, "ranges")  # It has all words.
        assert keys.names_texts(out / name / "proof.jsonl", model["specs"], name.replace("one", "").removesuffix("-total")), "the program names other texts"


def judged(pairs, top):
    """A text without a place has the bit 1."""
    told = {r["number"]: x["verdict"] & 1 for r, x in zip(lines(top / "one/requests"), lines(top / "one/told"))}
    due = [told[x[1]] if x else 1 for x in json.loads(pairs.read_text())]
    print("judged:", due, found := [x["bits"]["second"] for x in lines(top / "computed")])
    sys.exit(due != found or None not in json.loads(pairs.read_text()))


def told(receipts, computed):
    pairs = [*zip(lines(receipts), lines(computed), strict=True)]
    wrong = [(a, b) for a, b in pairs if a["score"][2] > (own := b["score"] or a["score"])[2] or (a["score"][:2], a["bits"]) != (own[:2], sum(x << i for i, x in enumerate((b["bits"] or {}).values())))]
    print(f"{len(wrong)} of {len(pairs)} receipts differ", *wrong[:2])
    sys.exit(bool(wrong) or not pairs)


if __name__ == "__main__":
    globals()[sys.argv[1]](*map(Path, sys.argv[2:4]), *sys.argv[4:])
