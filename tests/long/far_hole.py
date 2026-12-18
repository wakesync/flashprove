# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A model in whose first layer only dead keys raise some rows' references. Only the total program proves it.

python3 tests/long/far_hole.py FOLDER [total=true]
"""

import json
import sys
from pathlib import Path

import numpy as np

sys.path += map(str, Path(__file__).resolve().parents[:2][::-1])
import exact
from far import kind
from far_plain import hole
from far_tokens import SMALL, write
from functions.exact.frame import made_up, pieces
from functions.exact.rules import settings
from functions.far.rules import TOY


def draw(name, shape):
    x = exact.KINDS["usual"](shape)
    if "embed" in name:  # Two large channels fix the norm. Three others spell the key's score.
        scores = (-128 * np.resize(hole() + [200 * 256] * shape[0], shape[0]) - 64) / 2**15
        x[:, :3], x[:, 3:5] = (pieces(scores, 3).astype(np.uint32) << 16).view(np.float32), 2**13
    if "layers.0.input" in name:
        x[:] = 1
    if "layers.0.self_attn.k" in name:
        x = 2**10 * np.tile(np.eye(128, shape[1]) * (np.arange(shape[1]) < 3), (shape[0] // 128, 1))
    if "layers.0.self_attn.q" in name:
        x = 251 / 256 * np.outer(np.arange(shape[0]) % 128 < 3, np.arange(shape[1]) == 3)
    return x


exact.made_up = lambda folder, _, **sizes: made_up(folder, draw, **sizes)
folder, small = Path(sys.argv[1]), {
    "layers": 2,
    "slots": 1,
    "strips": 1,
    "turning": [0, 1],
    "safeguard": None,
    "ends": {"lines": 256, "at_once": 1},
}
config = write(folder, SMALL | TOY | small | settings(sys.argv), "usual")
(folder / "requests").write_text(
    json.dumps({"prompt": [*range(100)], "reply": [1, 2], "seed": "07" * 32, "temperature": 256}) + "\n"
)
kind(config)(config).run().finish(folder / "program", setup=folder / "setup")
