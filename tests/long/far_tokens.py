# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Small made-up models and requests for the far function's tests, as in tests/exact.py."""

import json

import exact
from functions.exact import rules
from functions.far.frame import Filler
from functions.far.tokens import TOY

exact.KINDS["sheer"] = lambda shape: 9 * exact.KINDS["usual"](shape)
SMALL = {"length": 128, "ends": {"lines": 2048, "at_once": 1}, "safeguard": {"question": 3, "clear": 9}}


class Unchecked(Filler):
    def check(self, name, words):
        pass


def filler(c, checkpoint, folder):
    """The setting turning lists which layers turn q and k. Such weights serve batches, and have no one-time proof."""
    path, turning = checkpoint / "config.json", c.pop("turning", None)
    path.write_text(json.dumps(json.loads(path.read_text()) | {"no_rope_layers": turning}))
    return (Unchecked if turning else Filler)(c, checkpoint, folder)


def write(folder, config, kind):
    exact.Filler = filler
    exact.write_weights(c := rules.TOY | TOY | config, folder, exact.KINDS[kind])
    texts = exact.rng.integers(
        c.get("model", {}).get("vocabulary", c["ends"]["lines"]),
        size=(c["cards"] * c["slots"] * c["positions"] // c["length"], c["length"]),
    )
    most = c["length"] - (c.get("safeguard") or {}).get("question", -1)
    ends = [most, most - c["positions"] + 2, 40]
    requests = [
        {
            "prompt": x[: 9 + 30 * i],
            "reply": x[9 + 30 * i : ends[i % 3] - 1] + [2],
            "seed": "07" * 32,
            "temperature": 256,
        }
        for i, x in enumerate(texts.tolist())
    ]
    (folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
    return c
