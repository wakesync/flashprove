# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function on a small made-up model.

    python3 tests/exact.py FOLDER [setting=value ...] [a kind of weights] [pass | once]
    python3 tests/prove.py FOLDER OUT cpu/prove --model functions/exact/model.py

writes weights and programs, and proves. With "pass" the program has only the calls that need no coins.
With "once", which needs ends, the weights' format is proved too.
The setting model holds the model's sizes where they are under the frame's.
"""

import json
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.ends import layout, patterns, safeguard
from functions.exact.frame import Filler, made_up, pieces
from functions.exact.once import Once
from functions.exact.rules import Exact, settings

SMALL = {
    "cards": 2,
    "slots": 1,
    "positions": 64,
    "layers": 2,
    "width": 128,
    "heads": 4,
    "sources": 2,
    "neurons": 128,
    "experts": 4,
    "ends": None,
}
rng = np.random.default_rng(0)


def spread(shape, low, high):
    return rng.choice([-1, 1], shape) * 2 ** rng.uniform(low, high, shape)


KINDS = {
    "usual": lambda shape: rng.normal(0, 0.1 if shape[1:] else 1, shape),
    "rare": lambda shape: np.where(rng.random(shape) < 0.002, spread(shape, -134, 4), KINDS["usual"](shape)),
    "steep": lambda shape: 4 * KINDS["usual"](shape),
    "wild": lambda shape: spread(shape, -134, 127.99),
    "sparse": lambda shape: spread(shape, -134, 127.99) * (rng.random(shape) < (0.01 if shape[1:] else 1)),
    "tiny": lambda shape: spread(shape, -134, -120) if shape[1:] else spread(shape, 100, 127.99),
    "huge": lambda shape: abs(spread(shape, 127.99, 127.999)),
    "ties": lambda shape: rng.integers(-2, 3, shape) / 4 * (rng.random(shape) < (0.02 if shape[1:] else 1)),
    "zero": np.zeros,
}


def write_weights(c, folder, kind):
    sizes = {key: c[key] for key in ("layers", "width", "heads", "sources", "neurons", "experts")} | {
        "vocabulary": c["ends"]["lines"] if c["ends"] else 8
    }
    sizes |= c.pop("model", {})
    made_up(folder / "checkpoint", lambda name, shape: kind(shape), **sizes)
    (filler := Filler(c, folder / "checkpoint", folder)).fill()
    write_texts(c, folder, kind, filler, sizes)


def write_texts(c, folder, kind, filler, sizes):
    slots, spans = c["cards"] * c["slots"], c["positions"] // 32
    if not c["ends"]:
        x = kind((slots * c["positions"], c["width"])) * (np.arange(c["width"]) < sizes["width"])
        return filler.write(f"input{len(x)}/x", pieces(x))
    texts = rng.integers(sizes["vocabulary"], size=(slots, c["positions"] + 1))
    texts[:, 0] = filler.frame["ends"].get("start", texts[:, 0])
    if question := (c.get("safeguard") or {}).get("question", 0):
        probes, texts = (
            rng.integers(-99, 99, (c["layers"] + 1, n := len(c["safeguard"].get("pools", "1")), c["width"])),
            texts[:, : -1 - question],
        )
        safeguard.write(folder, probes, [0] * n, [1] * n, range(question), patterns.made_up(c["ends"]["lines"]))
    requests = [{"prompt": x[:9], "reply": x[9:], "seed": "07" * 32, "temperature": 256} for x in texts.tolist()]
    if c.get("packed"):
        requests = layout.place(
            [r | {"reply": r["reply"][:n]} for r in requests for n in (c["positions"] // 2 - 24, 3)],
            slots,
            spans,
            question,
        )
        (folder / "layout").write_bytes(layout.layout_bytes(requests, c["cards"], c["slots"], spans))
    (folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))


if __name__ == "__main__":
    folder, config = Path(sys.argv[1]), SMALL | settings(sys.argv)
    write_weights(config, folder, KINDS[min(KINDS.keys() & sys.argv, default="usual")])
    engine = config.pop("engine", {})
    F = Exact(config, plan="pass" not in sys.argv, **engine).run()
    if F.plan:
        F.finish(folder / "program", setup=folder / "setup")
    else:
        F.program.write(folder / "program")
    if "once" in sys.argv:
        Once(config, **engine).run().finish(folder / "once")
