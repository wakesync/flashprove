# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's ends around no layers, on requests at the edges of chunks and rooms. Replies and verdicts are worked out apart, in doubles.

    python3 tests/long/far_verdicts.py FOLDER [--tie]

Tokens come in equal pairs. The all-clear word is the first of the best pair, or with --tie the second, which doesn't clear.
"""

import json
import re
import subprocess
import sys
from pathlib import Path

import numpy as np

import exact
from far_tokens import Filler, write
from functions.ends import gumbel, model, patterns, safeguard
from functions.ends.shape import PIECE
from functions.exact.ends import THRESHOLD_GRID
from functions.far.tokens import Tokens

USED, LINES, WINDOW, QUESTION, THRESHOLDS, COUNTS = (
    300,
    512,
    50,
    [5, 200, 77],
    [250_000, -40_000, 9_000, 0],
    [30, 1, 0, 1],
)
guard = {"pools": ["any", "last", "mean", "question"], "window": WINDOW, "question": len(QUESTION), "clear": 9}
folder, rng, TIE, SOUGHT = Path(sys.argv[1]), exact.rng, "--tie" in sys.argv, (rb"^[1-3]|\b9", rb"[a-f]$")
exact.KINDS["pairs"] = lambda shape: exact.KINDS["usual"](shape)[np.arange(shape[0]) & -len(shape)]
config = write(
    folder,
    {
        "layers": 0,
        "slots": 4,
        "length": 128,
        "ends": {"lines": LINES, "at_once": 1},
        "safeguard": guard,
        "model": {"vocabulary": USED},
    },
    "pairs",
)
x, gain, head = (
    Filler(config, folder / "checkpoint", folder).read(name + ".weight").double().numpy()
    for name in ("model.embed_tokens", "model.norm", "lm_head")
)
m, e = np.frexp(((x * x).mean(1, keepdims=True) + 1e-5) ** -0.5)
x, probes = x * gain * np.ldexp(m * 2**14 // 1, e - 14), rng.integers(-(2**14), 2**14, (1, 4, len(gain)))
logits, levels = np.ceil(x @ head.T * 2**gumbel.UNIT), x @ probes[0].T
guard["clear"] = int(logits[QUESTION[-1]].argmax()) + TIE
safeguard.write(
    folder, probes, [t << -THRESHOLD_GRID for t in THRESHOLDS], COUNTS, QUESTION, patterns.made_up(LINES, SOUGHT)
)


def request(prompt, n, temperature):
    r = {
        "prompt": (text := rng.integers(USED, size=prompt).tolist())[:],
        "seed": rng.bytes(32).hex(),
        "temperature": temperature,
    }
    while len(text) < n:
        text.append(
            int(
                model.choice(
                    np.pad(logits[text[-1]], (0, 4), constant_values=-np.inf) / 2**gumbel.UNIT,
                    r,
                    len(text) - 1,
                    np.array(gumbel.table()),
                )
            )
        )
    return r | {"reply": text[prompt:]}


def verdict(r):
    level, n = levels[(text := r["prompt"] + r["reply"]) + QUESTION], len(text)
    hit = np.array([level[max(t - WINDOW + 1, 0) : t + 1].sum(0) for t in range(len(level))]) >= THRESHOLDS
    bits = [hit[:n, 0].sum() >= COUNTS[0], hit[n - 1, 1], level[:n, 2].mean() >= THRESHOLDS[2], hit[-1, 3], TIE, 0]
    bits += [
        bool(re.search(pattern, b"".join(b"%x" % token for token in r[part])))
        for pattern in SOUGHT
        for part in ("prompt", "reply")
    ]
    return sum(int(bit) << i for i, bit in enumerate([*bits, r["seed"] == PIECE]))


Tokens(config).run().finish(folder / "program", setup=folder / "setup")
for k, lengths in enumerate(
    [
        [(1, 2, 256), (1, 125, 256), (124, 125, 0), (64, 65, 0)],
        [(63, 64, 256), (9, 62, 320), (65, 100, 0), (32, 96, 256)],
    ]
):
    requests, out = [request(*x) for x in lengths], folder / str(k)
    requests[2]["seed"] = PIECE
    (folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
    subprocess.check_output(
        [sys.executable, "tests/prove.py", folder, out, "cpu/prove", "--model", "functions/far/tokens_model.py"]
    )
    files = [word for name in ("keep", "receipts", "openings") for word in ("--" + name, out / name)]
    said = subprocess.check_output(
        ["verifier/target/release/verifier", "--toy", folder / "program", out / "batch.proof", *files], text=True
    )
    told = [*map(int, re.findall(r": bits (\d+)", said))]
    assert said.count(": G 0,") == len(requests) and told == [*map(verdict, requests)], said
    print("No reply has a gap, and the verdicts are right:", *told)
