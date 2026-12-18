# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A request may end before the shut row, and gets no yes on it (spec/ENDS.md section 6).

PYTHONPATH=.:tests python3 tests/shut.py DIR
"""

import json
import subprocess
import sys
from itertools import product
from pathlib import Path

import numpy as np

import ends
import safeguard as toy
from functions.ends import layout, patterns, safeguard
from functions.ends.shape import Shape
from plan.function import Function

sizes = toy.SIZES | {"slots": 2, "rows": 64, "shut": 63}
for guarded, packed in product((1, 0), (0, 1)):
    (out := Path(sys.argv[1], f"{guarded}{packed}")).mkdir(parents=True)
    [*ends.write_weights(out, **sizes)]
    if guarded:
        probes = np.ones((2, len(toy.POOLS), sizes["length"]), int)
        safeguard.write(out, probes, toy.THRESHOLDS, toy.COUNTS, toy.QUESTION, patterns.made_up(sizes["lines"], toy.SOUGHT))
    F = toy.function(2, packed, 9, **sizes) if guarded else ends.function(Function("ends", 2), packed=packed, **sizes)
    F.finish(out / "program", setup=out / "setup")
    most, extra = (shape := Shape(out / "program")).most, shape.extra
    assert most == (63 - extra if guarded else 64)
    for n in most, 64 - extra + (not guarded):
        requests = [{"prompt": [1, 2], "reply": [3] * (k - 2), "seed": "1" * 64, "temperature": 0} for k in (n, 9, 9, 9)]
        requests = layout.batch(requests, 4, 2, extra) if packed and n <= 64 else requests
        if packed and n > 64:  # Slots that are shared take such a request at their first span.
            requests = [r | {"number": 2 * i} for i, r in enumerate(requests)]
        (out / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
        given = lambda *kinds: [out / "proof", "--keep", out, *(x for kind in kinds for x in (f"--{kind}", out / kind))]
        words = [*given("receipts", "layout", "requests", *["openings"] * guarded), "--test-keys", "--weights", out, "--replay", out, "--model", toy.__file__]
        n == most and subprocess.run(["tests/commit.py", out / "setup", *words], check=True)
        subprocess.run(["cpu/prove", out / "program", *words], check=True)
        for kind in (["receipts", *["openings"] * guarded], ["openings"])[: 1 + guarded]:
            said = subprocess.run(["verifier/target/release/verifier", "--toy", out / "program", *given("layout", *kind)], capture_output=True, text=True)
            assert said.returncode == (n > most), (guarded, packed, n, kind, said.stdout[-300:])
print("ok")
