# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes a toy of long requests with the kernel's schedules, as tests/prove.py reads them.

    python3 tests/long/long_moves.py OUT [--cards 2] [--slots 1] [--positions 1024] [--layers 4] [--chunk 512] [--keys N] [--set '{"moves": "plans"}']
    python3 tests/prove.py OUT OUT/out cpu/prove --model functions/ints/model.py

A card's spans must be a power of two.
"""

import argparse
import json
from pathlib import Path

import whole
from plan import thin
from whole import ints
from toy import KERNEL
from functions.ends import once, safeguard
from functions.ints.small import SmallRanges
from functions.planes.small import SmallWhole

ONLY_BATCH = (
    "apart",
    "frugal",
    "matrices",
    "reuse",
    "slopes",
    "twice",
    "room",
    "at_once",
    "keeps",
    "away",
    "late",
    "rooms",
)


def toy(out, cards=2, slots=1, positions=1024, layers=4, guarded=True, one_time=True, chunk=512, keys=0, **more):
    shape, length = ints.SIZES["small"][0], cards * positions - 4 * guarded
    settings = whole.write(out, shape, slots, length, layers, chunk, keys=keys)[1]
    if guarded:
        safeguard.write(
            out,
            ints.random.integers(-99, 99, (layers + 1, 1, shape["width"])),
            [0],
            [1],
            [3, 1, 4],
            safeguard.made_up(1280),
        )
    more = KERNEL | {"toy": True, "safeguard": {"question": 3, "clear": 9} if guarded else None} | more
    rooms = whole.rooms(slots * shape["queries"] * shape["key_heads"] // cards, 1, chunk)
    F = SmallWhole(settings, cards, slots, positions, **rooms | more).named()
    F.finish(out / "program", setup=out / "setup")
    F.ranges = lambda **thin: SmallRanges(
        settings, cards, 1, 32, **{key: x for key, x in more.items() if key not in ONLY_BATCH} | thin
    ).named()
    if one_time:
        thin.compile_all(out / "program", [out], [out / "setup"])
        F.ranges().finish(out / "once")
        if guarded:
            once.plan(out / "setup", more["moves"]).write(out / "safeguard.once")
    return F


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("out", type=Path)
    for name, default in ("cards", 2), ("slots", 1), ("positions", 1024), ("layers", 4), ("chunk", 512), ("keys", 0):
        parser.add_argument(f"--{name}", type=int, default=default)
    parser.add_argument("--set", type=json.loads, default={})
    o = vars(parser.parse_args())
    print(toy(**o.pop("set"), **o).report().splitlines()[-1])
