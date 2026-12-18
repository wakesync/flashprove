# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Requests of odd lengths in rooms of several sizes (functions/planes/WHOLE.md), on made-up weights: a row's input to the head is the same in every room.

python3 tests/long/long_rooms.py [rules]    also tests all rules on each trace, which is slow
"""

import sys
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from whole import ints, model, rooms, write
from functions.planes.small import SmallWhole
from plan.check import Trace
from plan.equation import SHORT

CARDS = 2


def heads_input(folder, settings, positions, requests):
    """By request and position."""

    def call(name, args, bufs, config):
        model.call(name, args, bufs, config)
        if name == "ends_logits":
            seen.append(
                bufs["X"]
                .reshape(CARDS, len(requests), positions, -1)
                .swapaxes(0, 1)
                .reshape(len(requests), CARDS * positions, -1)
                .copy()
            )

    shape, seen = settings["shape"], []
    F = SmallWhole(
        settings,
        CARDS,
        len(requests),
        positions,
        plan=False,
        toy=True,
        group=4,
        **rooms(len(requests), shape["queries"] * shape["key_heads"] // CARDS, 128, 40) | SHORT,
    ).F
    (trace := Trace(F, {})).run(call, folder, F.program.header["config"] | {"request_lines": requests})
    assert "rules" not in sys.argv or not [*trace.faults()]
    return seen[0]


if __name__ == "__main__":
    folder, shape = ints.ROOT / "out/rooms", ints.SIZES["small"][0]
    settings = write(folder, shape, 1, 32, chunk=384, keys=128)[1]
    lengths = [(1, 2), (384, 385), (1, 769), (767, 768)]  # of the prompt and the whole; a chunk has 384 positions
    texts = [[5, *ints.random.integers(1248, size=n - 1).tolist()] for _, n in lengths]
    requests = [
        {"prompt": x[:p], "reply": x[p:], "seed": "11" * 32, "temperature": 256} for x, (p, _) in zip(texts, lengths)
    ]
    with ProcessPoolExecutor(4) as pool:
        small, large = (
            [*pool.map(heads_input, *zip(*((folder, settings, positions, requests[i : i + 2]) for i in (0, 2))))]
            for positions in (384, 768)
        )
    for a, b, (_, n) in zip(np.concatenate(small), np.concatenate(large), lengths, strict=True):
        assert (a[: n - 1] == b[: n - 1]).all() and a[: n - 1].any()
    print("rooms ok")
