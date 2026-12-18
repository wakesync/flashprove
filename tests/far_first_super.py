# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A request's first chunk gets what a short request gets under the same walk, bit for bit, and super's later rows are close to softmax over all earlier keys.

    FAR=2 python3 tests/far_first_super.py [MODEL ...]
"""

import json
import sys

import numpy as np

import menu as toys
from alike import alike
from functions.menu.deal import chunks_of
from functions.super.format import FALL_OCTAVES, FALL_STEP, HEAD


def traced(c, own, out, requests):
    toys.model.hybrid.function = None
    made = toys.Menu(c, own, True, plan=False)
    trace, private = toys.Trace(made.F, {}), json.loads((out / "private.json").read_text())["config"]
    trace.run(toys.model.call, out, made.F.program.header["config"] | private | {"request_lines": requests})
    return {a.name: trace.buffer(a.array).reshape(c["cards"], 2, c["positions"], -1) for a in made.F.stores if a.axes[:4] == made.T}


def exact(c, stores, layer):
    """The largest distance of o from softmax, over the size of v."""
    chunks, n = chunks_of(c["cards"], c["chunks"]), c["chunks"] // 2
    order = np.argsort(chunks[:n].ravel())
    q, k, v, o = (
        stores[f"{layer}/attention/{x}"][:n].reshape(2 * n, c["positions"], -1)[order].reshape(2 * n * c["positions"], -1, HEAD).astype(float)
        for x in ("project/q", "project/k", "project/v", "average/o")
    )
    k, v = (np.tile(x, (1, q.shape[1] // x.shape[1], 1)) for x in (k, v))
    scores = np.einsum("qhc,khc->hqk", q, k) - 2.0**40 * np.triu(np.ones((len(q), len(q))), 1)
    P = 2 ** (FALL_OCTAVES * (scores - scores.max(-1, keepdims=True)) / 2**FALL_STEP)
    return abs(np.einsum("hqk,khc->qhc", P / P.sum(-1, keepdims=True), v) - o).max() / v.std()


ends = {"ends": {"used": 1248, "stops": [7]}}
c = toys.classes.made(
    toys.CLASS, *({"family": "ints", "settings": toys.classes.finer(toys.CLASS, toys.settings_of(x))} | ends for x in toys.INTS)
)
for name in sys.argv[1:] or ["uneven"]:
    own = toys.write(c, name, out := toys.ROOT / "out/far_first_super" / name)
    requests, rows = list(map(json.loads, open(out / "requests"))), c["positions"] - 5
    long = traced(c, own, out, requests)
    short = [r | {"reply": r["reply"][: rows - 1 - len(r["prompt"])]} for r in requests]
    short = [short[card // (step := c["chunks"] // 2)] for card in range(c["cards"])] * 2
    with alike(c["join"]):
        short = traced({key: x for key, x in c.items() if key != "chunks"}, own, out, short)
    same = [x for x in long if x.endswith(("/x", "/o", "/o/value")) and x in short]
    other = {x: np.argwhere(long[x][::step, 0, : rows - 1] != short[x][::step, 0, : rows - 1])[:3].tolist() for x in same}
    assert same and not any(other.values()), f"a first chunk differs: {other}"
    print(name, len(same), "stores agree")
    for layer in (x.split("/")[0] for x in long if x.endswith("attention/average/o")):
        steps = [int(((np.tile(top := long[f"{layer}/attention/row_top"], long[x].size // top.size) - long[x]) >> FALL_STEP).max()) for x in long if x == f"{layer}/attention/near/top"]
        print(layer, "distance", round(far := exact(c, long, layer), 4), "largest near e", steps)
        assert far < 0.05
