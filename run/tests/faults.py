# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""All routes, a renewal, and batches on the second copy: python3 run/tests/faults.py SITE. It uses up the first copy, so take a site for trials."""

import json
import sys
import tempfile
import time
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent.parent)
from run.shift import USUAL, Site

private = (site := Path(sys.argv[1]).resolve()) / "private"
left, words = [], json.loads((private / "site.json").read_text()).get("prover", USUAL).split()
shift = Site(
    site,
    Path(tempfile.mkdtemp(dir=private)),
    words,
    lambda folder, batch, keep, name: left.append((keep.name, name)),
    twice=2,
    strict=True,
)
try:
    for step in shift.walk, lambda: shift.prove([[*map(json.loads, shift.known.splitlines())] for _ in range(4)]):
        began = time.time()
        step()
        print(f"{time.time() - began:.0f} s", flush=True)
        (private / "keep/served").write_text("." * 10**5)
finally:
    shift.stop()
assert len({*left}) == 4 and {keep for keep, _ in left} == {"keep.1"} and not (private / "keep/key").exists()
print("passed")
