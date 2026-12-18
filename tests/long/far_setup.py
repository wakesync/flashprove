# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Prints a digest of the far function's setup program, which must be the same for all lengths and sizes.

python3 tests/long/far_setup.py
"""

import json
import sys
from hashlib import blake2b, sha256
from itertools import product
from pathlib import Path
from tempfile import NamedTemporaryFile

sys.path[0] = str(Path(__file__).resolve().parents[2])
from functions.far import rules, tokens

found = set()
for module, length, size in product((tokens, rules), (16384, 131072), ("25MB",)):
    model = module.planner(module.WIDE | {"length": length}, size)
    ends = model.ends()
    model.all_words()
    model.start(ends)
    for layer in range(model.config["layers"]):
        model.weights(layer)
    F, header = model.F, model.F.program.header
    for key in "model", "safeguard":
        layouts = sorted(w.layout() for w in F.commitments if (w.name == "safeguard") == (key == "safeguard"))
        header[key] = f"{header.get(key, '')}, laid as {blake2b(repr(layouts).encode(), digest_size=32).hexdigest()}"
    with NamedTemporaryFile() as file:
        F.setup().write(file.name)
        first, rest = open(file.name).read().split("\n", 1)
    first = {key: x for key, x in json.loads(first).items() if key != "config"}
    found.add(digest := sha256((json.dumps(first) + rest).encode()).hexdigest()[:16])
    print(module.__name__, length, size, digest, flush=True)
assert len(found) == 1
