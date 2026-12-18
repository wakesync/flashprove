# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Weights and requests for run/tests/rooms.py. The first program refuses just the requests with token 7, or with that which token= names, and the second one has it.

python3 tests/long/far_mate.py FOLDER [token=N] [setting=value ...]
"""

import json
import sys
from pathlib import Path

sys.path += map(str, Path(__file__).resolve().parents[:2][::-1])
import exact
from far_tokens import SMALL, write
from functions.exact.frame import made_up
from functions.exact.rules import settings
from functions.far.rules import TOY

words = [word for word in sys.argv if not word.startswith("token=")]
token = int(next((word[6:] for word in sys.argv if word.startswith("token=")), 7))


def draw(name, shape):
    x = exact.KINDS["usual"](shape)
    if "embed" in name:
        x[:, 0], x[token, 0] = 0, 30
    if "layers.0.input" in name:
        x[0] = 1
    if "layers.0.self_attn.q" in name or "layers.0.self_attn.k" in name:
        x[:, 0] *= 100
    return x


exact.made_up = lambda folder, _, **sizes: made_up(folder, draw, **sizes)
write(folder := Path(words[1]), {"slots": 2, "everywhere": True} | SMALL | TOY | settings(words), "usual")
requests = [
    {key: [token + 1 if x == token else x for x in r[key]] for key in ("prompt", "reply")}
    | {key: r[key] for key in ("seed", "temperature")}
    for r in map(json.loads, open(folder / "requests"))
]
requests[1]["prompt"][3] = token
(folder / "requests").write_text("".join(json.dumps(r) + "\n" for r in requests))
