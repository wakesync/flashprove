# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""On the Python model: a request's first chunk is as in the class without chunks, but for its last row, and far layers follow softmax over all earlier keys.

    FAR=2 TINY=1 python3 tests/far_first.py [MODEL ...]
"""

import json
import sys

import numpy as np

import menu
from menu import Menu, Trace, classes, model
from functions.ints.settings import HEAD
from functions.menu.deal import chunks_of

menu.CLASS["positions"] = 128
names, ends = sys.argv[1:] or ["llama", "narrow"], {"ends": {"used": 1248, "stops": [7]}}
c = classes.made(
    menu.CLASS, *({"family": "ints", "settings": classes.finer(menu.CLASS, menu.settings_of(x))} | ends for x in menu.INTS)
)
if wide := [x for x in names if x in menu.broad.MODELS]:
    c = menu.broad.with_family(c | {"group": 1}, wide, menu.ROOT / "out/far_first")
cards, n, chunk = c["cards"], c["chunks"], chunks_of(c["cards"], c["chunks"])


def stores(settings, own, out):
    F, private = Menu(settings, own, True, plan=False).F, json.loads((out / "private.json").read_text())["config"]
    F.calls = [x for x in F.calls if x[0] in ("fetch", "await", "menu_gather", "menu_same") or x[0].startswith("ints")]
    given = (trace := Trace(F, {})).buffer(next(x for x in F.calls if x[0] == "ints_norm")[2]["sum"])
    given[:] = np.random.default_rng(2).integers(-(2**21), 2**21, given.shape)  # in place of the ends
    trace.run(model.call, out, F.program.header["config"] | private)
    return {a.name: trace.buffer(a.array) for a in F.stores}


def by_request(x):
    """To (request, position, head, coordinate)."""
    x = x.reshape(cards // (n // 2), n, c["positions"], -1, HEAD)
    order = np.argsort(chunk.reshape(len(x), n), 1)
    return np.take_along_axis(x, order[..., None, None, None], 1).reshape(len(x), -1, *x.shape[-2:]).astype(float)


for name in names:
    own = menu.write(c, name, out := menu.ROOT / "out/far_first" / name)
    long, short = stores(c, own, out), stores({key: x for key, x in c.items() if key != "chunks"}, own, out)
    same = [key for key in short if key in long and key.endswith(("/q", "/k", "/v", "o/value", "middle", "end", "/x"))]
    for key in same:
        a, b = (x[key].reshape(cards, 2, c["positions"], -1)[chunk == 0][:, :-1] for x in (long, short))
        assert a.any() and (a == b).all(), key
    print(name, len(same), "stores have the same first chunk")
    for i, layer in enumerate(own["settings"]["layers"]):
        q, k, v, o = (by_request(long[f"layer{i}/{key}"]) for key in ("q", "k", "v", "o/value"))
        k, v = (np.tile(x, (1, 1, q.shape[2] // x.shape[2], 1)) for x in (k, v))
        t = np.arange(q.shape[1])
        more, exp = layer.get("more", {}), layer["exp"]
        far, step = layer.get("far", bool(more)), 2 << exp["cell"] if "cell" in exp else 1 << exp["low"] - 3
        seen = (t[:, None] >= t) & (far | (t[:, None] // c["positions"] == t // c["positions"]))
        seen &= t[:, None] - t < (more.get("window") or len(t))
        scores = np.einsum("rthc,rshc->rhts", q, k) * layer["q"]["boost"] / step * (1 + bool(more))
        if more.get("joined"):
            scores = np.repeat(scores.reshape(len(q), -1, 2, len(t), len(t)).sum(2), 2, 1)
        if more.get("angles", -1) >= 0 and not i:  # Both runs have the same input here.
            rates = np.reshape(own["settings"]["angles"][more["angles"]][1], (2, 1, -1))
            angles = t[:, None, None, None, None] // c["positions"] * c["positions"] * rates
            y = by_request(short["layer0/q"]).reshape(*q.shape[:2], -1, 2, 2, HEAD // 2)
            y = np.cos(angles) * y + np.sin(angles) * np.stack([-y[..., 1, :], y[..., 0, :]], -2)
            print("q is turned by its chunk, up to", off := np.abs(y.reshape(q.shape) - q).max(), "in", np.abs(q).max())
            assert off < 1.5 + np.abs(q).max() / 500
        weights = np.where(seen, 2 ** (scores - np.where(seen, scores, -np.inf).max(-1, keepdims=True)), 0)
        weights /= weights.sum(-1, keepdims=True)
        exact = np.einsum("rhts,rshc->rthc", weights, v) * np.c_[layer["o"]["scale"]] / 2 ** layer["o"]["shift"]
        late, error = t >= c["positions"], np.abs(o + 128 - exact).mean((0, 2, 3)) / np.abs(exact).mean()
        earlier = (weights * (t[:, None] // c["positions"] > t // c["positions"])).sum(-1)[..., late].mean()
        top = long[f"layer{i}/row_top"].reshape(-1, 1, q.shape[2])
        lowered = np.bincount(((top - long[f"layer{i}/near/top"].reshape(len(top), -1, q.shape[2])) // step).ravel())
        print("rows by the steps that lower their own chunk's top:", lowered[:30])
        print(f"layer {i}: error {error[~late].mean():.4f} in the first chunk, {error[late].mean():.4f} later; weight on earlier chunks {earlier:.3f}")
        assert error[late].mean() < 2 * error[~late].mean() + 0.01 and (earlier > 0.02) == far
