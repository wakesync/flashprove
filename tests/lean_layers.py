# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's eval against the reference on some layers of examples/fastest.model, at full width and on made-up weights.

    python3 tests/lean_layers.py KLE DIR TOKENS EXPERTS VOCAB LAYER ...

An expert takes 0.5 GB in DIR. It needs the file of fitted numbers that the model names.
"""

import sys
from pathlib import Path
from time import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
from lean_eval import differs
from reference import held, int_transformer, lean, member
from reference.opening import Opening
from statement import specified
from statement.arrays import Missing


def weights(x):
    for key, y in x.items() if type(x) is dict else enumerate(x * (type(x) is list)):
        yield from y.values() if key == "W" else weights(y) if type(y) in (dict, list) else ()


program, out, *numbers = sys.argv[1:]
(n, experts, vocab, *layers), out, draw = map(int, numbers), Path(out), np.random.default_rng(1)
try:
    s = specified.load(ROOT / "examples/fastest.model")
    m = member.Fill(s, s.families[0]).model({})
except Missing as why:
    sys.exit(f"not run without the file of fitted numbers: {why}")
int_transformer.workers().submit(int)
m |= dict(layers=[m["layers"][i] for i in layers], vocab=vocab, unused=m["unused"][:vocab], depth=len(layers), start_token=0)
for _, block in m["layers"]:
    block |= dict(experts=experts) if block["is"] == "MoE" else {}
for w in weights(held.weighted(m, Opening(out / "weights"))):
    (path := out / "weights" / w.name).parent.mkdir(parents=True, exist_ok=True)
    top = 24 if w.digits == 1 else 0 if path.name in ("o", "down", "routed_down") else 4 if "first" in path.name else 20
    with open(path, "wb") as file:
        for most in [127] * (w.digits - 1) + [top]:
            draw.integers(-most, most + 1, np.prod(w.shape), dtype=np.int8).tofile(file)
due, began = member.run(m, tokens := [0, *map(int, draw.integers(0, vocab, n - 1))]), lean.laid(out, m) and time()
taps, logits, flags = lean.passed(program, out, tokens)
found = [y for i, x in enumerate(zip(taps, due.taps, strict=True)) for y in differs(f"tap {i}", *x)]
found += differs("logits", logits, due.logits(np.arange(n))) + differs("saturation", flags, due.capped | due.clamped & (np.arange(n) > 0))
print(f"{n} tokens, {time() - began:.0f} s:", "; ".join(found) or "equal")
sys.exit(bool(found))
