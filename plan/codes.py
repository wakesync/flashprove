# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Picks the shape of a commitment: the code's length, the rows' length and the number of positions. See spec/PROTOCOL.md, section 4."""

import math
from bisect import bisect
from functools import cache
from itertools import count, product
from typing import NamedTuple

from plan import onefold
from plan.program import PRIME, WOVEN_BLOCK, ceil_div, log2, round_up

SLACK = 1 / 1024  # how far the agreement is above the Johnson bound; up to rate 0.91 that is past unique decoding
FOLD_PRICE = 100  # for an element of a folded row, until it is opened in turn
HIDDEN = 3  # A leaf without salt ends in so many uniform values.
UNSALTED = 2**31  # positions at most of a tree of such leaves
BLOCK = 2**24  # positions that the prover encodes at a time, if it drops the code word
ROWS = 2048


class Code(NamedTuple):
    n: int
    t: int
    tails: int
    length: int  # of the longest row, without its tail
    used: int  # positions; n is the next power of two
    ways: int = 1  # so many cards' rows, tails included, are interleaved in one
    cosets: int = 1  # of the roots of unity, that the n positions fill
    points: int = 2  # outside the domain
    skip: int = 0  # The answers leave out so many first elements of a tail, in woven rows on each card.

    @property
    def on_cosets(self):
        return {"cosets": self.cosets} if self.cosets > 1 else {}


def miss(used, t, degree):
    """The chance that t positions all agree, just above the Johnson bound."""
    return ((1 + SLACK) * math.sqrt(degree / used)) ** t


def tested(code, degree, bits, works):
    return onefold.tested(
        code.used, degree, code.t, bits, works, (0,), PRIME, code.points * math.log2(PRIME / (2 * degree)), True
    )


def fold_error(code, degree, bits, points, toss=0, tosses=1):
    return onefold.errors(
        code.used,
        degree,
        2 ** (-bits / code.t),
        tuple(range(tosses)),
        PRIME,
        points * math.log2(PRIME / (2 * degree)),
        True,
    )[1][toss]


def code(used, length, bits, tails=None, ways=1, fold_bits=0):
    """The code with the fewest tested positions for rows of this length, or None if the code is too short."""
    t, points = 1, 6 if fold_bits else 2

    def own():
        return round_up(ceil_div(t + 2, ways) + ceil_div(points, ways), 4) if tails is None else tails

    while (agreement := miss(used, 1, degree := ways * (length + own()))) < 0.95:
        needed = math.ceil(bits / -math.log2(agreement))
        if fold_bits:  # The least slack that gives one fold this error, about.
            slack = 1.45 * (math.sqrt(used / degree) - 1) / 2 ** (128 - fold_bits)
            needed = max(needed, math.ceil(bits / -math.log2(math.sqrt(degree / used) * (1 + slack))))
        if needed <= t:
            tails = own()
            if fold_bits and bits >= 64:
                [(_, need)] = onefold.lines(used, degree, 2 ** (-bits / t), 1, PRIME)
                points = math.ceil((need + onefold.SAMPLE_BITS) / math.log2(PRIME / (2 * degree)))
            return Code(
                2 ** log2(used), t, tails, length, used, ways, points=points, skip=tails - ceil_div(points, ways)
            )
        t = needed


def runs(length, settings):
    """Whether weights with rows of this length go into the running fold."""
    return length == settings.weight_running


def pad(tails):
    """So many last elements of a kept row's tail hide its answers (ePrint 2026/391, section 9.2)."""
    return max(16, tails // 256)


def for_weights(length, settings):
    tested, cosets = (settings.weight_running, settings.weight_cosets) if runs(length, settings) else (length, 1)
    n = cosets * 2 ** min(log2(tested + settings.weight_tails) + settings.weight_rate_bits, 32)
    assert not settings.moves or cosets in (1, n >> 32), "the kernel's cosets have 2^32 points"
    return code(n, tested, settings.position_bits, settings.weight_tails)._replace(
        length=length,
        cosets=cosets,
        skip=max(settings.weight_tails - pad(settings.weight_tails), 0),
    )


def sized(entries, tensor, most, step=2**20):
    """The settings for so many entries of weights: the shortest code that takes them in ROWS rows, or else rows of up to 'most'.
    A tensor of this size fills whole rows. Tails have one step."""
    bits = next((k for k in range(24, 29) if entries <= ROWS << k), 0)
    row = (most := 2**bits if bits else most) - step
    if tensor >= 4 * most:
        row = next(tensor // k for k in count(ceil_div(tensor, row if 0 < bits < 26 else most)) if tensor % (k * step) == 0)
    row = max(row, 3 << (bits or 30) - 2)  # Else the safeguard's tails would be spent first.
    return {"weight_running": row} | ({"weight_cosets": 1, "weight_rate_bits": bits + 4 - log2(row + step)} if bits else {})


def proof_bytes(code, rows, cards, points=2):
    """The root, the answers, the columns, and the siblings to be expected."""

    def untouched(share):
        return max(0, 1 - share / part) ** code.t

    part = code.used / code.n
    siblings = sum(part * 2**d * (untouched(2**-d) - untouched(2 * 2**-d)) for d in range(1, log2(code.n) + 1))
    return 32 + 16 * (code.t + points) * rows * cards // code.ways + round(32 * siblings)


def time(n, rows, length, folds=2):
    """The price of the transforms, the blocks of the hash, the tree and the folded rows."""
    return (100 * rows + 145 * ceil_div(rows, 8) + 110) * n + folds * FOLD_PRICE * length


def dropping_time(code, rows, folds=2):
    """The same if the code word is dropped. Rows longer than a block are folded for each, and the opening reads them again."""
    row = 39 if code.length < BLOCK // 2 else 44 + 6 * ceil_div(code.length + code.tails, BLOCK)
    commit = ((row + 45) * rows + 165 * ceil_div(rows, 8) + 42) * code.used
    return commit + (10 * code.n + 21 * code.length) * rows + folds * FOLD_PRICE * code.length


def woven_time(code, rows, drop, folds=2):
    """The same for one long code. Its values cross between the cards once, and its folds don't."""
    n, used = code.n // code.ways, code.used // code.ways
    row = 41 if code.length + code.tails <= WOVEN_BLOCK else 32 + 11 * code.length / WOVEN_BLOCK
    commit = (row * rows + 205 * ceil_div(rows, 8) + 180) * used
    return commit + drop * (11 + code.t / 31) * n * rows + 5.5 * folds * FOLD_PRICE * code.length


def drops(code, rows, settings):
    return rows * code.n // code.ways > settings.largest_code


def row_length(arrays, rows):
    return sum(ceil_div(places, rows) * words for places, words in arrays)


@cache
def cut(branches, cards, settings, least_rows=1, salted=False):
    """Each row holds a run of places of each array, given as (places, words in a place), side by side.
    The rows must hold any branch's arrays, and a leaf at least so many values. Returns the code, the number of rows
    and their length, at the least cost."""

    @cache
    def length(rows):
        return max(row_length(arrays, rows) for arrays in branches)

    folds = settings.folds
    choices = []
    for used in {2**k for k in range(5, settings.code_bits + 1)}:
        forms = (cards, 1), (cards, 8)
        for sixteenths, (ways, step) in product(range(1, 14), forms):
            rows = bisect(
                range(2**16),
                False,
                lo=max(2, ceil_div(max(least_rows, HIDDEN) * ways, cards)),
                key=lambda rows: length(rows) <= used * sixteenths // 16,
            )
            rows = round_up(rows, step)  # A block of the hash holds eight values.
            if c := code(
                ways * used,
                length(rows),
                settings.position_bits,
                ways=ways,
                fold_bits=settings.fold_bits * (folds == 1),
            ):
                if ((drop := drops(c, rows, settings)) or c.used == c.n) and (salted or c.n <= UNSALTED):
                    if ways > 1:
                        cost = woven_time(c, rows, drop, folds)
                    else:
                        cost = dropping_time(c, rows, folds) if drop else time(c.n, rows, c.length, folds)
                    choices.append(
                        (cost + settings.byte_price * proof_bytes(c, rows, cards, c.points), c, rows, c.length)
                    )
    return min(choices)[1:]
