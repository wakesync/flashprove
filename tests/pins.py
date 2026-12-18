# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One-time proofs in bf16 with the fix pins (statement/FIXES.md, section 3), on made-up weights. They must fail for other models of the frame.

python3 tests/pins.py [thin] [paired | mixed] [free] [K/N]

With free the fix is left out, and the frame takes them all. A batch is proved too. The other words are those of strict.py.
"""

import sys
from pathlib import Path

import numpy as np

sys.path[:0] = [str(Path(__file__).resolve().parent)]
import strict
from functions.exact.frame import pieces
from statement.fixed import in_four
from statement.turns import UNIT, floats

EPSILON = sum(in_four(192 * 2**64 // 10**5))
MODEL = dict(width=190, epsilon=EPSILON, used=200, groups=[3, 4])
LAYERS = {
    "": [dict(dense=1, rows=[0]), dict(dense=0, rows=[0, 2]), dict(dense=0, rows=[2])],
    "paired": [dict(dense=1), dict(dense=0), {}, dict(dense=0)],
    "mixed": [dict(rows=[2]), dict(picks=[2, 2]), dict(dense=0, picks=[3, 0])],
}


def cases(kind, fixes, one_entry, norms):
    row = lambda i, j: {
        f"layer{i}/turn_{side}": pieces((x if x.ndim > 1 else x[:, None, None] * np.eye(2)[0] + np.zeros((64, 64, 2))) / 2**UNIT, 2)
        for side, x in zip("kq", [*floats(fixes, 64, 64, 8).values()][j])
    }
    numbers = lambda width, e: np.stack([pieces(width, 4), pieces([x / 2**64 for x in in_four(e)])[:, 0]])
    picks = lambda i, n: {f"layer{i}/{key}": pieces(np.arange(32) < n) for key in ("live", "scale")}
    if kind == "mixed":
        yield "fewer picks", picks(1, 1), False
        yield "more picks", picks(1, 3), False
        yield "fewer in an idle layer", picks(2, 2), False
        yield "another row beside the scan", row(0, 1), False
        yield "idle neurons called dense", {"layer2/dense": pieces([1] * 8)}, False
        return
    yield "experts without their share", one_entry("layer1/rest/router", 1, 256, -1) | {"layer1/dense": pieces([1] * 8)}, False
    yield "a dense layer with a share", {"layer0/dense": pieces([0] * 8)}, False
    yield "the last bit of epsilon", dict.fromkeys(norms, numbers(192, EPSILON + (EPSILON & -EPSILON))), False
    yield "a larger width", dict.fromkeys(norms, numbers(200, EPSILON)), True
    yield "more tokens", {"head/unused": pieces(np.arange(256) >= 201)}, False
    yield "another K", dict(heads=6, sources=2), False
    yield "as many heads as keys", dict(heads=2, sources=2), True
    yield "a smaller width", dict(width=128), False
    if not kind:
        yield "a row of the layer's", row(1, 2), True
        yield "a row of no layer", row(1, 1), False
        yield "a row of another layer", row(0, 2), False


if __name__ == "__main__":
    kind = next((x for x in LAYERS if x in sys.argv), "")
    fixes = dict(pins=MODEL | dict(layers=LAYERS[kind])) | ({} if kind == "paired" else dict(query_factor=[dict(slope=0.1, step=48, offset=1)]))
    strict.main("pins", fixes, lambda *given: cases(kind, *given), dict(blocks="M*E", chosen=2, kinds=["M*", "*E", "MGE"]) if kind == "mixed" else {})
    print("ok")
