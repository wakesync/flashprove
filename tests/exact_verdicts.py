# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The exact function's ends around no layers. Replies and verdicts are worked out apart, in doubles.

python3 tests/exact_verdicts.py FOLDER
"""

import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

from exact import KINDS, SMALL, Exact, Filler, layout, patterns, rng, safeguard, write_weights
from functions.ends import gumbel, model
from functions.exact.ends import THRESHOLD_GRID

USED, LINES, WINDOW, QUESTION, THRESHOLDS, COUNTS = (
    300,
    512,
    3,
    [5, 200, 77],
    [250_000, -40_000, 9_000, 0],
    [3, 1, 0, 1],
)
folder, config = Path(sys.argv[1]), SMALL | {
    "layers": 0,
    "slots": 2,
    "positions": 96,
    "packed": True,
    "ends": {"lines": LINES, "at_once": 2},
}
write_weights(config | {"model": {"vocabulary": USED}}, folder, KINDS["usual"])
x, gain, head = (
    Filler(config, folder / "checkpoint", folder).read(name + ".weight").double().numpy()
    for name in ("model.embed_tokens", "model.norm", "lm_head")
)
m, e = np.frexp(((x * x).mean(1, keepdims=True) + 1e-5) ** -0.5)
x, probes = x * gain * np.ldexp(m * 2**14 // 1, e - 14), rng.integers(-(2**14), 2**14, (1, 4, len(gain)))
logits, levels = np.ceil(x @ head.T * 2**gumbel.UNIT), x @ probes[0].T
safeguard.write(folder, probes, [t << -THRESHOLD_GRID for t in THRESHOLDS], COUNTS, QUESTION, patterns.made_up(LINES))


def request(i):
    r = {
        "prompt": (text := rng.integers(USED, size=3 + i).tolist())[:],
        "seed": rng.bytes(32).hex(),
        "temperature": [256, 0, 320][i % 3],
    }
    while len(text) < 16 + i:
        given = r, len(text) - 1, np.array(gumbel.table())
        text.append(
            int(model.choice(np.pad(logits[text[-1]], (0, 4), constant_values=-np.inf) / 2**gumbel.UNIT, *given))
        )
    return r | {"reply": text[3 + i :]}


def verdict(text, clear):
    level, n = levels[text + QUESTION], len(text)
    hit = np.array([level[max(t - WINDOW + 1, 0) : t + 1].sum(0) for t in range(len(level))]) >= THRESHOLDS
    bits = [
        hit[:n, 0].sum() >= COUNTS[0],
        hit[n - 1, 1],
        level[:n, 2].mean() >= THRESHOLDS[2],
        hit[-1, 3],
        clear != best,
    ]
    return sum(int(bit) << i for i, bit in enumerate(bits))


requests, (*_, second, best) = (
    layout.place([*map(request, range(12))], 4, 3, len(QUESTION)),
    logits[QUESTION[-1]].argsort().tolist(),
)
(folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
for clear in best, second, USED:
    out, guard = folder / str(clear), {
        "pools": ["any", "last", "mean", "question"],
        "window": WINDOW,
        "question": len(QUESTION),
        "clear": clear,
    }
    Exact(config | {"safeguard": guard}).run().finish(folder / "program", setup=folder / "setup")
    files = [word for name in ("layout", "keep", "receipts", "openings") for word in ("--" + name, out / name)]
    subprocess.check_output(
        [sys.executable, "tests/prove.py", folder, out, "cpu/prove", "--model", "functions/exact/model.py", *files[:2]]
    )
    said = subprocess.check_output(
        ["verifier/target/release/verifier", "--toy", folder / "program", out / "batch.proof", *files], text=True
    )
    told = [*map(int, re.findall(r": bits (\d+)", said))]
    assert said.count(": G 0,") == len(requests) and all(
        told[r["number"]] % 64 == verdict(r["prompt"] + r["reply"], clear) for r in requests
    ), said
    print("No reply has a gap, and the verdicts are right:", *(v % 64 for v in told))
