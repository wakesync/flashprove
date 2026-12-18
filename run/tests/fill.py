# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Every layout of run/fill.py is whole and allowed, and holds each request once.

PYTHONPATH=. python3 run/tests/fill.py
"""

from random import choice, randint

from batches import Batches
from functions.ends.layout import first_keys, spans_of
from run.fill import SEED, deal, filled, layout

FILLER = {"prompt": [1] * 17, "reply": [2] * 3, "seed": SEED, "temperature": 0}


def shape_of(cards, slots, spans, longest):
    shape = Batches.__new__(Batches)
    vars(shape).update(
        cards=cards,
        slots=cards * slots,
        spans=spans,
        longest=longest,
        extra=28,
        ahead=0,
        filler=FILLER | {"prompt": [0]},
    )
    return shape


def packed(left, shape):
    while left:
        batch, left = shape.take(left)
        yield filled(batch, shape, FILLER)


def layouts(batches, requests, shape):
    assert sorted(r["seed"] for batch in batches for r in batch if r["seed"] != SEED) == sorted(
        r["seed"] for r in requests
    )
    for batch in batches:
        first = [r["number"] for r in batch for _ in range(min(spans_of(r, r["extra"]), shape.spans))]
        assert (
            all(r["extra"] >= shape.extra and first.index(r["number"]) == r["number"] for r in batch)
            and len(first) == shape.slots * shape.spans
        )
        assert all(
            x // shape.spans == j // shape.spans
            and x % shape.spans >= first_keys(shape.spans, shape.longest)[j % shape.spans]
            for j, x in enumerate(first)
        )
        yield tuple(first)


for spans, longest in [(48, 32), (32, 32), (12, 8), (8, 8), (1, 1)] * 200:
    shape, most = shape_of(randint(1, 3), randint(1, 3), spans, longest), 32 * max(longest, 8) - 29
    requests = [
        {"prompt": [1], "reply": [1] * randint(1, choice([30, most // 3, most])), "seed": str(i), "temperature": 0}
        for i in range(randint(0, 60))
    ]
    [*layouts([*packed(requests, shape)], requests, shape)]
    places = layout(shape, FILLER, [len(r["reply"]) + 1 for r in requests[::2]])
    batches, left = deal([r | {"turn": 0} for r in requests], places, len(requests) + 1, shape, FILLER)
    assert not left and (spans == 1 or len({*layouts(batches, requests, shape)}) == 1)

shape = shape_of(1, 4, 8, 8)
longest = [
    {"prompt": [1], "reply": [1] * 227, "seed": str(i), "temperature": 0, "turn": i, "account": i // 99}
    for i in range(100)
]
assert "99" not in {r["seed"] for r in deal(longest, layout(shape, FILLER), 2, shape, FILLER)[1]}
