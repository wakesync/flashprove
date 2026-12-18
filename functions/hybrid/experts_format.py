# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The experts' cells and numbers (FUNCTION.md)."""

from bisect import bisect
from decimal import Context, Decimal, localcontext
from itertools import count, pairwise

from functions.exact.format import GRID, NORMED_GRID, NORMED_TOP, TOP
from functions.exact.gadgets import POINT, STORE, Entry, Exp, Sign, bits, dot, hot, power, spelled, states, under


class Square(Sign):
    """max(S, 0)^2. A cell is an integer c of 8 to 11 bits times 16^key, and the value is the square of its middle, size^2 F1 F2.
    Small cells have fewer bits and round toward 0. All under 0 is dead, and all from 2^15 on has the last cell's value.
    """

    fields = {"side": 1, "low": 11, "tops": 1, "end": 3, "e2": 6}
    unit, keys = -20, range(7)
    E1, E2, F1, F2 = [power(-20)] * 7, [16**k for k in keys], [power(-42)] * 7, [256**k for k in keys]

    def read(self, t):
        (_, small, dead, huge), e2, tops = states(t, t.end), states(t, t.e2), sum(bits(t.low)[7:])
        t.never(small + dead, 1 - e2[0])
        t.never(huge, 1 - e2[-1] + t.side)
        t.never(dead, 1 - t.side)
        t.never(dead + huge, t.low)
        t.never(small, tops)
        t.bit(tops - 1 + small + dead + huge - 2 * t.tops)
        return dict(
            side=t.side,
            outer=dead + huge,
            level=dot(e2, count()),
            E1=self.E1[0],
            E2=dot(e2, self.E2),
            F1=self.F1[0],
            F2=dot(e2, self.F2),
            edge=t.low + t.side + 2048 * huge - dead,
            size=2 * t.low + 1 + 4094 * huge - small - dead,
        )

    def hashed(self, t):
        return [t.side, *bits(t.low), t.end[1], *spelled(t.e2)]

    def code(self, S):
        n = max(-1, min(S >> POINT + self.unit - 1, 4096 << 24))
        key = min(max(n.bit_length() - 9, 0) // 4, 6)
        return key, n >> 4 * key

    def numbers(self, key, n):
        return dict(outer=n in (-1, 4096), edge=n + 1 >> 1, size=max(n & -2, 0) if n < 256 else min(n | 1, 4095))

    def planes(self, key, n):
        low, end = max(n >> 1, 0) % 2048, 2 if n < 0 else 1 if n < 256 else 3 * (n == 4096)
        return {"side": n & 1, "low": low, "tops": (low >> 7).bit_count() > 2, "end": hot(end), "e2": hot(key)}


class Squared(Entry):
    """high is a multiple of 8. The plane room says that the key and the level's lower digit add up to less than 8, in an inner cell."""

    def __init__(self, *numbers):
        super().__init__(SQUARE, *numbers)
        self.fields = {name: self.fields.get(name, 1) for name in (*SQUARE.fields, "d", "k2", "room", "k1")}
        self.width += 1

    def read(self, t):
        forms, upper, (e2, k1, k2) = (
            super().read(t),
            self.high // 8 - 1,
            ([1 - sum(bits(e)), *bits(e)] for e in (t.e2, t.k1, t.k2)),
        )
        t.never(1 - forms["outer"], sum(k1[:upper]))
        under(t, [e2[0] - t.end[1], *e2[1:-1], e2[-1] - t.end[2], 0, forms["outer"]], k2, 8, t.room)
        t.never(k1[upper], t.room)
        return forms

    def planes(self, key, n, k, D):
        return super().planes(key, n, k, D) | {"room": key + k % 8 < 8 and n not in (-1, 4096)}


class Sigmoid(Exp):
    """1 / (1 + e^-S), which never falls. It is 0 under -88 (key 0), and 1 from 18 on (the last key). The other keys are pieces with
    cells of 2^-13. A piece is E (a + x) (b + x), at the middle x of the cell, through its ends and its middle. Where that has no
    real a and b, a = b, and the ends lie lower by half of what the middle then errs."""

    unit = line_unit = -13
    runs = (
        (32, -960),
        (16, -256),
        (8, -160),
        (4, -128),
        (2, -78),
        (1, -16),
        (2, -8),
        (4, 32),
        (8, 128),
        (16, 192),
        (32, 288),
    )  # sixteenths: a width, and where it ends

    def __init__(self):
        def true(t):
            return 1 / (1 + (Decimal(-t) / 16).exp())

        def parabola(t, u, y, z):
            width, middle = 1024 * (u - t), true(Decimal(t + u) / 2)
            curve, slope = 2 * (y + z - 2 * middle) / width**2, (4 * middle - 3 * y - z) / width
            return curve, slope, slope**2 - 4 * curve * y

        knots, self.keys, last = [-16 * 88], [(-88 * 8192 - 1, 1, 0, 0, 0, 0)], 0
        for width, end in self.runs:
            knots += range(knots[-1] + width, end + 1, width)
        with localcontext(Context(prec=60)):
            errs = [
                ((true(t).sqrt() + true(u).sqrt()) ** 2 / 4 / true(Decimal(t + u) / 2) - 1)
                * (parabola(t, u, true(t), true(u))[2] < 0)
                for t, u in pairwise(knots)
            ]
            ends = [true(t) * (1 - min(a, b) / 2) for t, a, b in zip(knots, errs[:1] + errs, errs + [0])]
            for (t, u), (y, z) in zip(pairwise(knots), pairwise(ends)):
                curve, slope, real = parabola(t, u, y, z)
                a, b = (
                    round(
                        (slope + sign * real.sqrt()) / 2 / curve if real >= 0 else 1024 * (u - t) / ((z / y).sqrt() - 1)
                    )
                    for sign in (-1, 1)
                )
                shift = 220 + 10 * (t >= 32) - int(y / abs(a * b) * 2**200).bit_length()
                E = max(round(y / abs(a * b) * 2**shift), -(-last // abs((a + 1) * (b + 1) * power(-shift)))) * (
                    1 if b > 0 else -1
                )
                self.keys.append((512 * t, 512 * (u - t), a + 1, b + 1, E, -shift))
                last = E * (a + 1024 * (u - t) - 1) * (b + 1024 * (u - t) - 1) * power(-shift)
        assert last <= power(0)
        self.keys.append((18 * 8192, 1, 1, 1, 1, 0))  # start and width in cells, a + 1, b + 1, E2 and E1's exponent
        self.starts, self.widths, self.a, self.b, self.E2, shifts = map(list, zip(*self.keys))
        self.E1, self.grid, self.fields = (
            list(map(power, shifts)),
            min(shifts),
            {"side": 1, "offset": 14, "e1": len(self.keys) - 1},
        )

    def read(self, t):
        e1 = states(t, t.e1)
        t.never(e1[0], 1 - t.side)
        t.never(e1[-1], t.side)
        for j, plane in enumerate(bits(t.offset)):
            t.never(plane, dot(e1, [int(width <= 2**j) for width in self.widths]))
        return dict(
            side=t.side,
            outer=e1[0] + e1[-1],
            E1=dot(e1, self.E1),
            E2=dot(e1, self.E2),
            line=dot(e1, self.starts) + t.offset + t.side,
            size=dot(e1, self.a) + 2 * t.offset,
            rate=dot(e1, self.b) + 2 * t.offset,
        )

    def hashed(self, t):
        return [t.side, *bits(t.offset), *spelled(t.e1)]

    def code(self, S):
        n = min(S >> POINT + self.unit - 1, 2 * self.starts[-1])
        key = bisect(self.starts, n >> 1, 1) - 1
        return key, n - 2 * self.starts[key] if key else 1

    def numbers(self, key, n):
        return dict(
            outer=self.widths[key] == 1,
            line=self.starts[key] + (n + 1 >> 1),
            size=self.a[key] + (n & -2),
            rate=self.b[key] + (n & -2),
        )

    def planes(self, key, n):
        return {"side": n & 1, "offset": n >> 1, "e1": hot(key)}


class Either(Sign):
    """Whether the sum is negative."""

    fields = {"side": 1}

    def read(self, t):
        return dict(side=t.side, outer=1, below=t.side)

    def code(self, S):
        return 0, int(S < 0)

    def planes(self, key, n):
        return {"side": n}


SQUARE, SIGMOID, EITHER = Square(), Sigmoid(), Either()
POOL_BITS, PICKS = 10, 32  # at most so many experts, and picks
SQUARE_GRID, SQUARE_TOP, SCORE_GRID = -42, 30, SIGMOID.grid
RANK_TOP = TOP + 3  # The word edge is raised by this power of two.
SHARE_GRID, LEAST = -24, -66  # of a token's factor; 2^LEAST is added to the scores' total
SCALE_GRID, SCALE_TOP = -64, 56  # of the words scale and lift

SITES = {
    "latent": Entry(STORE, NORMED_GRID, NORMED_TOP, 2),
    "sigmoid": Entry(SIGMOID, NORMED_GRID, NORMED_TOP, 3),
    "rank": Entry(EITHER, SCORE_GRID, RANK_TOP, 3),
    "share": Entry(STORE, GRID + SHARE_GRID + SCORE_GRID, TOP, 3),
    "picked": Squared(2 * GRID, 2 * TOP + 11, 2),
    "shared": Squared(NORMED_GRID, NORMED_TOP, 3),
    "gathered": Entry(STORE, 2 * GRID + SQUARE_GRID, 2 * TOP + SQUARE_TOP + 18, 3),
    "wide_stream": Entry(STORE, 2 * GRID, 2 * TOP + 16, 3),
    "normed_stream": Entry(STORE, NORMED_GRID, NORMED_TOP + 2, 3),
}
WORDS = {
    "rank": {
        "edge": 11,
        "total": 6,
        "factor": 3,
        "under": 6,
        "over": 6,
        "last": 32,
        "lower": 32,
        "spare": 32,
        "higher": 32,
    },
    "pick": {"score": 6, "share": 7, "rise": 1, "seat": 1},
}
CONFIG = {"sigmoid_keys": SIGMOID.keys}
