# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""functions/menu/score.py on requests of several chunks: a made-up hybrid model stays near its floats, in all chunks.

    FAR=2 python3 tests/far_score.py
"""

import sys

sys.path.append(__file__.rpartition("tests")[0] or ".")
import own  # ahead of torch
import torch
import menu as toys
from functions.menu import classes, score
from functions.menu.fill import SUPER_START

ends = {"ends": {"used": 1248, "stops": [7]}}
c = classes.made(
    toys.CLASS, *({"family": "ints", "settings": classes.finer(toys.CLASS, toys.settings_of(x))} | ends for x in toys.INTS)
)
toys.write(c, "super", folder := toys.ROOT / "out/far-score")
made = toys.quick.MadeUp(toys.quick.SMALL | toys.SUPERS["super"] | {"ends": {"lines": 1024}})
rows = {"random": [[SUPER_START, *x] for x in torch.randint(11, 1000, (3, c["positions"] * c["chunks"] - 9)).tolist()]}
score.LONG = c["positions"]
print(score.told(figures := score.score(c, made, folder, rows)))
assert all(part["function"][1] < 0.02 for _, part in score.parts_of(figures))
print("ok")
