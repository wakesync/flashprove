# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The kernel's schedule and plans for tables that are coded bit by bit, have summed entry rules or places cut anew, and for a fold with limbs.

PYTHONPATH=.:tests python3 tests/coded.py FOLDER [CARDS]
PYTHONPATH=.:tests python3 tests/prove.py FOLDER OUT cpu/prove --model tests/coded.py
"""

import sys
from functools import cache
from pathlib import Path

import numpy as np

import toy
from plan.function import Function, axes
from plan.tensors import size


def write_weights(F, folder):
    random = np.random.default_rng(0)
    for w in (w for commitment in F.commitments for w in commitment.values()):
        digits = np.zeros((w.array.buffer.digits, size(w.axes)), np.int8)
        digits[0] = random.integers(-7, 8, size(w.axes))
        (folder / w.name).parent.mkdir(parents=True, exist_ok=True)
        digits.tofile(folder / w.name)


@cache
class Coded(toy.Toy):
    def __init__(self, cards, plan):
        settings = toy.KERNEL | dict(moves=plan and "plans", limbs=4, widest_rider=160)
        self.F, self.passes = F, _ = (
            Function("coded", cards, config={"cards": cards}, plan=plan, toy=True, **settings),
            {},
        )
        head, pos, group, few, many, lane = axes(head=2, pos=16, group=4, few=3, many=26, lane=32)
        for self.name in "first", "second", "third":
            weights, tables = (
                F.weights(
                    self.name, {str(slot): ((F.card, head, pos, group), (slot, lane), 1) for slot in (few, many)}
                ),
                [],
            )
            F.fetch(weights)
            F.wait(weights)
            for i, (slot, hashed, rows) in enumerate(
                [(few, True, 0), (few, True, 0), (few, True, 50), (many, False, 0)]
            ):
                t = F.table(
                    f"{self.name}/{i}",
                    (head, pos, group),
                    slot,
                    lane,
                    dict(hot=4, low=5, top=1, again=1),
                    (head, group),
                    hashed,
                    rows=rows,
                )
                a, b, c, d = (t.hot[k : k + 1] for k in range(4))
                t.never(t.top, 1 - t.again, t.again, 1 - t.top)
                t.never(a + b + c + d - 1, a + b + c + d - 1)
                self.lay(
                    t, x := weights[str(slot)], lambda x: dict(hot=1 << x % 4, low=x // 4 % 32, top=x < 0, again=x < 0)
                )
                (F if hashed else t).rule(b + 2 * c + 3 * d + 4 * t.low - 128 * t.again - x)
                if hashed:
                    F.code_bits(t, [b + d, c + d, t.top, t.again, *(t.low[k : k + 1] for k in range(5))])
                tables.append(t)
            F.hash(*tables[:3])
            F.tick(*tables)
            F.tick(open=[weights])


def call(name, args, bufs, config):
    Coded(config["cards"], False).passes[name](**bufs)


if __name__ == "__main__":
    folder, F = Path(sys.argv[1]), Coded(int(*sys.argv[2:] or [2]), True).F
    write_weights(F, folder)
    F.finish(folder / "program", setup=folder / "setup")
