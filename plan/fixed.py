# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Certifies the ladder of fixed matrices (spec/MATRIX.md, part II): python3 -m plan.fixed PROCESSES [PART ...] > plan/ladder.txt

Every check sum fits its width. All 16 sums of a block give a distance over 3e, and the hashed ones a distance over 2e.
Eight cards have whole cubes, and two sides whole blocks. A line also serves one side.
"""

import sys
from dataclasses import replace
from itertools import product
from math import ceil, log2, sqrt
from multiprocessing import Pool

from plan.distance import failure_bits, word_bits
from plan.matrices import FAILURE_BITS, Matrix, cost, errors, first_sums, round_up

PRICES = 2.4, 2.2  # of a check sum's bit and of a copy's, in ticks of mixed widths


def shaped(slots, cubes, blocks, width, g, hashed, sides=2):
    """At least so many blocks a dealing, with the largest coefficients that the width allows."""

    def block(k):
        sums = first_sums(slots, k)
        return next(c for c in range(round_up(sums / blocks, 4), 0, -4) if ceil(sums / c) % 2 == 0)

    choices = (
        Matrix(slots, tuple((k, block(k)) for k in cubes), span, g, width, sides, hashed) for span in range(256, 1, -1)
    )
    return next(x for x in choices if x.widened().width <= width)


def tests(x):
    return (x, 2 * errors(x.g)), (replace(x, hashed=16), 3 * errors(x.g))


def fewest(test, shape, low, high):
    """The fewest blocks that rule out the heaviest words, or None."""

    def enough(blocks):
        x, weight = tests(shape(blocks))[test]
        return all(word_bits(x, (weight - u, u)) > 160 for u in (weight // 2, 0))

    if not enough(high):
        return None
    while high - low > high // 200 + 1:
        middle = (low + high) // 2
        low, high = (low, middle) if enough(middle) else (middle, high)
    return high


def rung(job):
    slots, g, largest, shares = job
    e, found = errors(g), []
    ladder = [(10, 11, 11), (10, 11, 10)] * (largest > 10) + [
        ((n + 2) // 3, (n + 1) // 3, n // 3) for n in range(3 * min(largest, 10), 14, -1)
    ]
    light = lambda cubes: word_bits(shaped(slots, cubes, 300, 30, g, 16), (8, 0)) > FAILURE_BITS + 0.05
    for cubes in filter(light, ladder):
        usual = round(14.3 + log2(slots / e) * 0.8)
        for width in range(usual - 1, usual + 2):
            if not (least := fewest(1, lambda n: shaped(slots, cubes, n, width, g, 16), 3 * e // 24, 3 * e // 11)):
                continue
            for hashed in shares:
                if blocks := fewest(0, lambda n: shaped(slots, cubes, n, width, g, hashed), least - 1, least * 5 // 4):
                    found.append(shaped(slots, cubes, blocks, width, g, hashed))
        if len({x.dealings[0][0] + x.dealings[1][0] + x.dealings[2][0] for x in found}) == 3:
            break
    for x in sorted(found, key=lambda x: cost(x, slots, *PRICES)):
        if (bits := min(failure_bits(*test) for test in tests(x))) >= FAILURE_BITS:
            return (x.slots, *sum(x.dealings, ()), x.range, g, x.m, x.width, 2, 3 * e + 1, int(bits), x.hashed)


def jobs(steps, least, most, largest, shares):
    sizes = (round_up(2 ** (i / 12), 8 << max(largest, 10)) for i in steps)
    return [
        (n, g, largest, shares)
        for n, g in product(sizes, (4, 8, 16, 32, 64, 128))
        if least < g * 95 / sqrt(2 * n) < most
    ]


PARTS = dict(
    usual=jobs(range(252, 313), 0.55, 1.6, 10, range(8, 13)) + jobs((311, 312), 0.52, 0.55, 10, range(8, 13)),
    large=jobs(range(290, 313), 0.52, 1.6, 11, range(8, 13)),  # of which the lines with k = 11 are kept
    last=jobs(range(216, 252, 4), 0.55, 4.4, 10, range(8, 13))
    + jobs(range(252, 270, 2), 1.6, 3.2, 10, range(8, 13)),  # copies are dear
)

if __name__ == "__main__":
    print("slots k block k block k block range g m width sides distance bits hashed".replace(" ", "\t"))
    with Pool(int(sys.argv[1])) as pool:
        todo = [job for part in sys.argv[2:] or PARTS for job in PARTS[part]]
        for row in filter(None, pool.imap_unordered(rung, todo)):
            print(*row, sep="\t", flush=True)
