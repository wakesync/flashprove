# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's numbers, beside those of ../exact/format.py."""

from decimal import Context, Decimal, localcontext

from functions.exact import format as exact
from functions.exact.format import *
from functions.exact.gadgets import bits, dot, spelled, states

FINE, CELL = 15, 8  # Products are rounded to 2^-FINE octaves, and weights go by cells of 2^-CELL.
WIDE_CELL = 2 ** (FINE - CELL)
OCTAVES, STEP, REACH = 168, 8, 126  # A reference counts STEP octaves. This prover takes those up to REACH in size.
DEAD = OCTAVES << CELL
WEIGHT_GRID, MEAN_GRID = -11 - OCTAVES, -24
with localcontext(Context(prec=50)):
    CURVE = [int(4096 * Decimal(2) ** (Decimal(-2 * c - 1) / 2 ** (CELL + 1)) + Decimal("0.5")) for c in range(2**CELL)]

SITES = {"far_mixed": Entry(STORE, MEAN_GRID + WEIGHT_GRID + GRID, TOP, 4)}
assert not KNOWN_SITES.keys() & SITES
KNOWN_SITES |= SITES
WORDS = exact.WORDS | {
    "query": {"factor": 1, "above": 1, "under": 6, "over": 6},
    "total": {"factor": 2, "above": 2, "under": 6, "over": 6, "margin": 6},
}

NO_SOURCE = 2**16  # in the list picks

# The chain's pushes (FUNCTION.md).
LABELS, OFFSET = (130_560, 16_896), 80 << CELL


# The total program has RUNGS of 16, each with the middle of its table and the most that the next one below reads. The least is BOTTOM.
RUNGS, BOTTOM, TOP_BITS = 64, -70, 258
STEPS = [(2_144, 2_885), (2_144, 245), (2_144, 80), *[(2_144, 69)] * (RUNGS - 4), (8_448, 69)]
TOTAL_CODE, TOTAL_BITS = {"high": 16, "low": 15, "both": 4, "power": 12, "rank": 65}, 19
UPPER, WHOLE = {
    "q": 68,
    "k": 66,
}, 277  # states of the link's ranks div 4; the sum of two ranks from which a product is whole


def pushes(c):
    if c.get("total"):
        labels = [[47_616, 49_664], 16_896, 7_168, *[4_608] * (RUNGS - 2), 16_896]
        return {
            "mid": 8_448,
            "offset": 2_304,
            "pushes": [
                {"labels": n, "classes": 1 + (i == 0), "lift": 1 if i else 2_304, "back": 1 + (i == 2)}
                for i, n in enumerate(labels)
            ],
        }
    labels, offset = c.get("labels", LABELS), c.get("offset", OFFSET)
    middle = labels[1] // (2 * WIDE_CELL) * WIDE_CELL
    lifts = 2**18, max(HEAD * WIDE_CELL // 2 + 1 - middle, 1)
    return {
        "mid": middle,
        "offset": offset,
        "pushes": [{"labels": n, "classes": 1 + (i == 0), "lift": lifts[i]} for i, n in enumerate(labels)],
    }


CODE_BITS, TIED = 20, {"mantissa": 2, "power": 1}  # stored forms and their digits
KEY_ZERO = 400  # far_values adds this power of two.
KEYS = {"lift": 8, "longest": 34, "room": 34}
SQUARE_UNIT = 36  # A square times the longest counts 2^-SQUARE_UNIT.
REACH_UNIT = 2 * (3 - SCORE_UNIT) + SQUARE_UNIT


class Codes:
    """Those of q and k (CALLS.md). A number of rank i > 0 lies in [2^(i - least), 2^(i + 1 - least)), once it is lifted."""

    def __init__(self, c):
        self.ranks, self.least, self.floor = 28, {"q": 14, "k": 28}, {"q": 12, "k": 18}
        self.lift_zero, self.reach = 99, c.get(
            "reach", REACH
        )  # the word lift of keys that stay as they are; a smaller reach is for tests
        assert self.reach <= REACH, "push 0's lift covers no more"
        self.fields = {"high": 15, "low": 15, "both": 4, "power": 6, "rank": self.ranks - 1, "slack": 8}
        self.squared = {"scale": 4, "top": 2}
        self.queries = dict.fromkeys(("plus", "minus", "left"), 7) | {"square": 45, "room": 62}
        self.shifts = {"coarse": FINE - CELL, "fine": 0}  # of a query's rank in the link

    def read(self, t, side):
        """States a code's entry rules. Returns its forms."""
        high, low, powers, rank = (states(t, getattr(t, name)) for name in ("high", "low", "power", "rank"))
        sign = sum(high[8:])
        for bit, both in zip(spelled(t.low), bits(t.both)):
            t.bit(bit + sign - 2 * both)
        t.never(powers[0], sign)
        t.never(powers[1], 1 - sign)
        t.never(powers[0] + powers[1], 1 - rank[0])
        t.never(1 - rank[0], t.slack)
        signs = [1] * 8 + [-1] * 8
        return dict(
            mantissa=dot(high, [s * (128 + i % 8 * 16) for i, s in enumerate(signs)])
            + dot(low, range(16))
            - 2 * t.both,
            power=dot(powers, [2, 2, 2, 4, 8, 16, 32]),
            lacking=256 * (powers[0] - powers[1]),
            exponent=dot(powers, [0, *range(6)]) - dot(rank, range(self.ranks)) + t.slack,
            scale=dot(rank, [4 ** max(i - self.floor[side], 0) for i in range(self.ranks)]),
            top=dot(high, [(i % 8 + 9) ** 2 for i in range(16)]),
        )

    def hashed(self, t):
        """The bits that its root takes."""
        ranked = [a + b for a, b in zip(spelled(t.rank) + [0] * 3, bits(t.slack))]
        return [*spelled(t.low), *spelled(t.high), *spelled(t.power), *ranked, sum(bits(t.rank))]

    def link_table(self):
        """The rounded product of two mantissas, by the sum of two ranks from the first at which it isn't 0."""
        shift = sum(self.least.values()) + 14 - SCORE_UNIT - FINE
        first, last = shift - 16, 2 * (self.ranks - 1)
        return first, [
            [[(a * b << s + 1 >> shift) + 1 >> 1 for b in range(128, 256)] for a in range(128, 256)]
            for s in range(first, last + 1)
        ]


def read_total(t):
    (zero, *high), low, powers, rank = (states(t, getattr(t, name)) for name in ("high", "low", "power", "rank"))
    for bit, both in zip(spelled(t.low), bits(t.both)):
        t.bit(bit + sum(high[8:]) - 2 * both)
    t.never(zero, 2 - low[0] - powers[0])
    t.never(powers[0], 2 - zero - rank[0])
    t.never(rank[-1], sum(x for p, x in enumerate(powers) if p % 4 > 1))
    return dict(
        mantissa=dot(high, [(128 + i % 8 * 16) * (-1) ** (i // 8) for i in range(16)])
        + dot(low, range(16))
        - 2 * t.both,
        power=dot(powers[1:], [2**i for i in range(12)]),
        level=dot(rank, range(len(rank))) - dot(powers, [p // 4 for p in range(13)]),
    )


def hashed_total(t):
    high = bits(t.high)
    return [
        *spelled(t.low),
        *(sum(x for i, x in enumerate(high) if i >> b & 1) for b in range(4)),
        *spelled(t.power),
        *spelled(t.rank),
    ]


def config():
    return exact.config(exact.SITES | SITES) | {"curve": CURVE}
