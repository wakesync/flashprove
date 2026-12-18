# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Picks a tick's check matrix (spec/MATRIX.md) and the group size of its draw."""

from dataclasses import dataclass, replace
from functools import cache
from math import ceil, log2, sqrt
from pathlib import Path

DRAW_BITS = 113  # a draw misses e + 1 places with chance at most 2^-113
FAILURE_BITS = 130  # a certified matrix has a word of weight at most 3e with chance at most 2^-130
FIRST_SUM_PRICE = 0.75  # for a byte, written and read
SLOT_PRICE, DRAW_PRICE = 0.03, 2.5  # for adding an empty slot's bit, and for laying a slot, over 32 lanes
BIT_PRICE = 2  # for a bit that rides in the next tick
HELD_PRICE = 0.2  # for a bit of a check sum that is only held


@dataclass(frozen=True)
class Matrix:
    slots: int
    dealings: tuple  # (k, block) for each
    range: int
    g: int  # the draw takes one place from each group of at most g
    width: int
    sides: int = 1  # so many matrices of these sizes are stacked
    hashed: int = (
        16  # of a block's check sums; the prover holds the others for the samples (spec/PROTOCOL.md, section 7)
    )

    @property
    def sums(self):
        return [16 * ceil(first_sums(self.slots, k) / block) for k, block in self.dealings]

    @property
    def m(self):
        return sum(self.sums)

    @property
    def certified(self):
        return self in ladder("fixed.txt")

    def widened(self):
        """The same matrix, with a width that every check sum fits."""
        largest = self.sides * max(block * (self.range // 2) << k - 2 for k, block in self.dealings)
        return replace(self, width=(largest + 2).bit_length() + 1)

    def fields(self):
        """The fields of the instruction "matrix", but for out, fixed and the signs."""
        dealings = [dict(k=k, block=block) for k, block in self.dealings]
        return dict(slots=self.slots, dealings=dealings, range=self.range, width=self.width)


def first_sums(slots, k):
    return (k + 1) * (slots >> k)


def errors(g):
    """The least e such that a draw from groups of g seldom misses e + 1 places."""
    return ceil(DRAW_BITS / -log2(1 - 1 / g)) - 1


def round_up(n, step):
    return ceil(n / step) * step


def fixed_rows(name="fixed.txt"):
    return [tuple(map(int, line.split())) for line in Path(__file__).with_name(name).read_text().splitlines()[1:]]


@cache
def ladder(name="ladder.txt"):
    """All that fixed.py found, by which ticks are sized, or those of fixed.txt, which programs take. Lines also serve one side."""
    lines = [
        Matrix(row[0], (row[1:3], row[3:5], row[5:7]), row[7], row[8], row[10], row[11], *row[14:])
        for row in fixed_rows(name)
    ]
    return lines + [replace(x, sides=1).widened() for x in lines]


def cost(x, places, sum_price=BIT_PRICE, copy_price=BIT_PRICE, shelves=1):
    """What the choice of a matrix costs for one row of bits."""
    first = sum(first_sums(x.slots, k) for k, _ in x.dealings)
    return (
        FIRST_SUM_PRICE * first
        + (sum_price * x.hashed + HELD_PRICE * (16 - x.hashed)) / 16 * x.m * x.width * shelves / x.sides
        + copy_price * places / x.g
    )


def pick(
    places, rows=256, toy=False, sum_price=BIT_PRICE, copy_price=BIT_PRICE, sides=1, rungs=(), reuse=False, closed=False
):
    """The cheapest matrix for a tick. Every cost grows with the rows alike, so they only rule out the largest cubes, past 256."""
    if toy:
        slots = round_up(places, 64)
        wide, narrow = (round_up(first_sums(slots, k) / 2, 4) for k in (6, 5))  # Each side has a block.
        width = 1 + ceil(log2(200 * sqrt(sides * wide)))
        return Matrix(slots, ((6, wide), (5, narrow), (5, narrow + 4)), 16, 4, width, sides, 11)
    choices = [
        x
        for x in rungs or ladder()
        if x.sides == sides
        and x.slots >= places
        and (rows <= 256 or x.dealings[1][0] <= 10)
        and (x.certified or not closed)
    ]
    price = lambda x: cost(x.widened(), places, sum_price, copy_price, x.sides / sides)
    slot_price = SLOT_PRICE + DRAW_PRICE / rows if reuse else 0
    return min(choices, key=lambda x: price(x) + slot_price * x.slots)
