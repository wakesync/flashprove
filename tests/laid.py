# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A plan is refused if Lean's digest of its layout leaves a tensor out: python3 tests/laid.py DIR

A stand-in for klb knows three names."""

import json
import os
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
import kit
from own import scratch

(top := scratch(sys.argv[1])).mkdir(exist_ok=True)
(klb := top / "klb").write_text("#!/bin/sh\ngrep -E '^. [a-z]+ (a|b|g) ' \"$3\" | sha256sum | cut -c1-64\n")
klb.chmod(0o700)
kit.settle(top)


def said(batch="ab", once=None, guard="g", toy=False, more=(), frame="m"):
    (out := top / str(len(os.listdir(top)))).mkdir()
    for name, own in ("proof", "m"), ("ranges", frame):
        (out / f"{name}.jsonl").write_text(json.dumps({"toy": toy, "model": own, "safeguard": ""}) + "\n")
    for name, kind, names in (
        ("proof.jsonl.model", "weight", batch),
        ("ranges.jsonl.model", "weight", once or batch),
        ("proof.jsonl.safeguard", "guard", guard),
    ):
        (out / f"{name}.laid").write_text(name + "\n" + "".join(f"0 {kind} {x} + {i}\n" for i, x in enumerate(names)))
    [(out / name).touch() for name in more]
    try:
        kit.publish({"function": "exact"}, out)
    except SystemExit as end:
        try:
            kit.make(out, out, out / "kit")
        except SystemExit as second:
            assert "isn't finished" in str(second) and not (out / "record").exists(), second
        return str(end)
    return ""


assert said() == said("acb", toy=True) == said("acb", more=["proof.jsonl.class"]) == ""
assert "'c'" in said("acb") and "'h'" in said(guard="gh") and "'h'" in said(guard="hg", more=["proof.jsonl.class"])
assert "different ways" in said(once="ba") and "different ways" in said(frame="n")
kit.FIXED = {kit.digest(b"m0 weight c + 0\n")}
assert said("c") == "" and "'d'" in said("d")
print("ok")
