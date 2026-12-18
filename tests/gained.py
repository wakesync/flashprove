# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up models of functions/gained, beside those of tests/menu.py.

    python3 tests/gained.py close|check|open|plan|rooms|once|calls|unique|forced [MODEL ...] ['{...}']

close compares the Python model's logits with those in floats. The others are those of tests/menu.py.
"""

import json
import sys
import zlib
from pathlib import Path

import numpy as np
import torch

sys.path[:0] = str(Path(__file__).resolve().parent.parent), str(Path(__file__).resolve().parent)
from functions.gained.convert import convert
from functions.gained.format import CAP_CUT, CAP_UNIT
from functions.gained.released import Floats

MODELS = {
    "near": dict(width=256, cap=30, shapes=[(2, 4, 128, 256, 32, 0), (1, 4, 256, 512, 0, 1)]),
    "odd": dict(width=384, cap=None, shapes=[(1, 4, 256, 256, 0, 0), (3, 4, 128, 256, 32, 1), (1, 8, 128, 512, 0, 0)]),
    "medium-gained": dict(width=768, cap=30, shapes=[(2, 8, 256, 1024, 64, 0), (4, 4, 512, 1024, 0, 1)]),
}


class MadeUp(Floats):
    epsilon, start, stops, lines = 1e-6, 2, [7], 1024

    def __init__(self, width, cap, shapes):
        self.width, self.cap, self.frequencies = (
            width,
            cap,
            [[1e4 ** (-i / 256) for i in range(256)], [1e6 ** (-i / 256) * (i < 48) for i in range(256)]],
        )
        self.shapes = [dict(zip("queries key_heads head dense window angles".split(), shape)) for shape in shapes]

    def drawn(self, name, *shape):
        return torch.randn(shape, generator=torch.Generator().manual_seed(zlib.crc32(name.encode())))

    def loud(self, name):
        return (1.0 * self.drawn(name, self.width)).exp()

    def head(self):
        return (
            self.drawn("head", self.lines, self.width)
            * self.drawn("sizes", self.lines, 1).div(4).exp()
            / self.width**0.5
        )

    def embedding(self):
        return self.head() * self.width**0.5

    def last_gain(self):
        return (6 if self.cap else 2) / self.loud("o")

    def layer(self, i):
        s, d = self.shapes[i], self.width
        keys, n = s["key_heads"] * s["head"], s["dense"]
        shapes = dict(
            q=(s["queries"] * keys, d),
            k=(keys, d),
            v=(keys, d),
            o=(d, s["queries"] * keys),
            gate=(n, d),
            up=(n, d),
            down=(d, n),
        )
        w = {
            key: self.drawn(f"{i}{key}", *shape) * self.drawn(f"{i}{key}s", shape[0], 1).div(4).exp() / shape[1] ** 0.5
            for key, shape in shapes.items()
        }
        gains = {
            key: (0.2 * self.drawn(f"{i}{key}", s["head"])).exp() * x
            for key, x in (("q_gain", 0.7), ("k_gain", 12 / s["head"]))
        }
        return (
            w
            | gains
            | {
                "before_heads": 1 / self.loud("o") if i else torch.ones(d),
                "before_neurons": 0.3 / self.loud("o"),
                "o_gain": self.loud("o") * self.drawn(f"{i}sign", d).sign(),
                "down_gain": self.loud("o") / 2,
                "o_keep": self.drawn(f"{i}keep", d).sign(),
                "down_keep": torch.full((d,), 0.8),
            }
        )


def close(c, own, name, out):
    from functions.menu import model
    from functions.menu.rules import Menu
    from plan.check import Trace

    made, requests, model.hybrid.function = (
        Menu(c | {"safeguard": None}, own, True, plan=False),
        list(map(json.loads, open(out / "requests"))),
        None,
    )
    trace, floats = Trace(made.F, {}), MadeUp(**MODELS[name])
    trace.run(
        model.call,
        out,
        made.F.program.header["config"]
        | json.loads((out / "private.json").read_text())["config"]
        | {"request_lines": requests},
    )
    X = next(a for a in made.F.stores if a.name == "head/input")
    X = (
        torch.tensor(trace.evaluate(X, X.axes).astype(float))
        .view(c["cards"], c["slots"], c["positions"], -1)
        .transpose(0, 1)
        .flatten(0, 1)
    )
    lines = torch.from_numpy(np.fromfile(out / "own/head/lines", np.int8)).view(2, floats.lines, -1).double()
    sums = X @ (lines[0] + 256 * lines[1]).T
    ours = (
        floats.cap * (sums / 2 ** (CAP_CUT + CAP_UNIT)).tanh() if floats.cap else sums * own["config"]["gain"] / 2**21
    )
    tokens = torch.tensor(
        [[floats.start, *(r["prompt"] + r["reply"] + [0] * c["positions"])[1 : c["positions"]]] for r in requests]
    )
    *_, last = floats.streams(tokens)
    true = floats.logits(last)
    print(name, "logits' rms", float(true.std()), "error", error := float((ours - true).std()))
    assert error < 0.03 * true.std()


if __name__ == "__main__":
    import menu

    menu.main(*sys.argv[1:], *([] if any(x in MODELS for x in sys.argv) else ["near", "odd"]))
