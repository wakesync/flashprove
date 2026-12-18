#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""tests/row.py with the toy whole (two chunks)."""

import os
import sys
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parent))  # The toys replace the first entry.

import row
import whole
from whole import ints


def rooms(slots):
    return whole.rooms(slots, 2, 128, 12) | dict(keeps=0, away=False)


def planner(model, program, out, more, toy, planner=row.planner):
    return planner(
        model, program, out, {key: x for key, x in more.items() if program != "ranges" or key not in rooms(0)}, toy
    )


def toy_weights(kind, folder):
    chunk = row.TOYS[kind][0]["positions"]
    whole.write(folder, shape := ints.SIZES["small"][0], 1, 2 * chunk - 4, layers := 2, chunk, finer=9, keys=128)
    ints.safeguard.write(
        folder,
        ints.random.integers(-99, 99, (layers + 1, 1, shape["width"])),
        [0],
        [1],
        [3, 1, 4],
        ints.safeguard.made_up(1280),
    )
    return folder, folder / "requests"


guard = row.GUARD | {"window": 2}
row.TOYS = {
    "whole": (
        dict(function="ints", cards=2, slots=1, positions=512, spread=True, group=4, safeguard=guard),
        row.SMALL | rooms(1),
        "ints",
    )
}
row.planner, row.toy_weights, row.__file__ = planner, toy_weights, __file__

if __name__ == "__main__":
    os.environ.update({key: os.environ.get(key, "auto") for key in ("TAPE", "THIN")})
    getattr(row, sys.argv[1])(Path(sys.argv[2]).resolve(), *sys.argv[3:])
