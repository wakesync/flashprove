# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes room in a wide layer for its worst case, so that every text has a proof (FUNCTION.md, "The wide frame")."""

from copy import copy
from math import isqrt

import numpy as np

from functions.ints.known import Misfit
from functions.ints.settings import GROUP, HEAD, Steps, head_squares, holds, least_reach, stream_code, weight_digits
from functions.ints.wide import FINER, FramedWideRanges, bounds, head_caps, longest, usual
from plan.check import Trace


def longest_line(folder, key, settings, layer, run=None, counts=1):
    """A run of so many entries counts as a line."""
    if not (folder / key).exists():
        return 0
    digits = np.memmap(folder / key, np.int8, "r").reshape(
        weight_digits(key, settings, layer), -1, settings["shape"]["width"], 1
    )
    digits = digits.reshape(
        len(digits), -1, digits[0].size // (settings["shape"]["width"] * (settings["shape"]["experts"] if run else 1))
    )
    most = 0
    for first in range(0, digits.shape[1], 4096):
        w = sum(x.astype(np.float64) * 256**k for k, x in enumerate(digits[:, first : first + 4096])) * counts
        most = max(most, int(np.add.reduceat(w * w, range(0, w.shape[1], run or w.shape[1]), 1).max()))
    return isqrt(most - 1) + 1 if most else 0


def find_lines(layer, shape, small, own, folder):
    more = layer["more"] = usual(shape) | layer["more"]
    counts = np.repeat(layer["halves"][0]["counts"], GROUP)[: more["dense"]]
    more["lines"] = {key: longest_line(folder, key, small, own) for key in ("o", "second_o")} | {
        "down": longest_line(folder, "down", small, own, counts=counts),
        "routed_down": longest_line(folder, "routed_down", small, own, shape["block"]),
    }


def find_reach(layer, settings, small, folder):
    """That of the heads without a norm, on inputs with the constant channels."""
    code, times = stream_code(small), -(-settings["sum"] ** 2 // head_caps(settings)[1])
    for name in (name for name in "qk" if "weights" not in layer["more"]["norms"][name]):
        lines = np.fromfile(folder / name, np.int8).reshape(-1, HEAD, code.features, small["shape"]["width"])
        grams = np.array([(y := (code.gauge @ w.astype(float)).reshape(HEAD, -1)) @ y.T for w in lines]).astype(
            np.int64
        )
        first = (
            np.tensordot([1, 256, 65536], np.fromfile(folder / "first_k", np.int8).reshape(3, -1), 1)
            if name == "k"
            else None
        )
        own = least_reach(head_squares(grams, times, layer[name]["scale"][: len(lines) * HEAD // 2], first))
        layer[name]["reach"] = np.resize(own, len(layer["o"]["scale"])).tolist()


def hold_queries(layer, bound, positions):
    """A head whose scores could pass the bound gets a norm on q, with so large an epsilon that it only shortens long queries.
    Returns, for each such head, by how much it would have passed."""
    q, k, more = layer["q"], layer["k"], layer["more"]
    if 0 < more["window"] < positions:
        bound = bound // 3 - (1 << layer["exp"]["low"])
    step = (more["amplitude"] + any(more["frequencies"])) / 2 ** (q["shift"] - FINER)
    room = ((bound // q.get("boost", 1) >> more["joined"]) / (step * np.array(k["reach"]) + 12) - 12) / step
    over, scales = q["reach"] / room, np.tile(np.reshape(q["scale"], (-1, HEAD // 2)), 2)
    if (held := over > 1).any():
        if "weights" in more["norms"]["q"]:
            raise Misfit("a score could pass its bound")
        roots = 1.01 * np.maximum(
            scales / room[:, None], scales.max(1, keepdims=True) * 2**0.5 * step / holds(2)
        )  # The second keeps q to its digits.
        root = int(2**10 / roots[held].max())
        more["norms"]["q"] = {
            "weights": np.ceil((roots * root) ** 2 * held[:, None]).astype(int).ravel().tolist(),
            "eps": root**2 - 1,
            "target": root << FINER,
        }
        q["reach"] = np.minimum(q["reach"], room).astype(int).tolist()
    return over[held & scales.any(1)]


def make_room(before, layer, shape, most):
    """Changes the layer and the norm before it in place. Returns the names of the steps that it took."""
    (half,), more, steps = layer["halves"], layer["more"], set()
    curve = [
        Steps(half["stages"]).peaks(group, most * group["gate"] + (1 << group["cut"]))[2] for group in half["groups"]
    ]
    while True:
        found, norms = bounds(before, layer, shape, most, 2**15, curve), more["norms"]
        if found["middle"] > min(holds(6), longest(layer["inner"])):
            raise Misfit("attention's output could leave its digits")
        if found["end"] <= min(holds(7), longest(layer["outer"])):
            return steps
        constants = layer["keep"], more["aside"], norms["down"]["target"] * bool(found["down"])
        if any(x % 2 for x in constants) or norms["down"].get("on"):
            raise Misfit("a layer's end could leave its digits")
        # With twice the unit for V2, shares and the factor lose a bit.
        outer = layer["outer"]
        more |= {"aside": more["aside"] // 2, "total": [2 * x for x in more["total"]], "near": 2 * more["near"]}
        norms["down"] = norms["down"] | {"target": norms["down"]["target"] // 2}
        outer |= {"gain": 2 * outer["gain"], "eps": outer["eps"] // 4, "floor": outer.get("floor", 0) // 2}
        layer["keep"] //= 2
        steps.add("coarsen_end")


class Checked(FramedWideRanges):
    """Holds a model's words to the one-time proof's bounds, ahead of that proof."""

    def __init__(self, model):
        vars(self).update(vars(model), blank=model)
        self.committed = {
            f"{layer}/words/{name}": self.F.public(*word)
            for layer, words in self.words.items()
            for name, word in words.items()
        }
        self.F = copy(self.F)
        self.F.rule = lambda a: self.at_most(a * a, 0, 0)
        for i, layer in enumerate(self.settings["layers"]):
            self.name = f"layer{i}"
            self.state_bounds(layer)

    def at_most(self, a, b, bits):
        if np.min(Trace(self.F, {}).evaluate(room := b - a, room.axes)) < 0:
            raise Misfit(f"the words of {self.name} would fail the one-time proof")
