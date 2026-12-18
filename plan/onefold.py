# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Errors of openings with one folded row (spec/SECURITY.md, 4.1)."""

from functools import cache
from math import ceil, inf, log2, sqrt

MARGIN = 1.25  # so many times the most pretenders on a line may pass
SHARED = 2  # The folds of a toss add up, and its positions don't.
SAMPLE_BITS = 136  # A root's outside points are unlucky with chance at most 2^-this.


def members(a, rate):
    return (a - rate) / (a * a - rate)


def bad_points(a, rate, n):
    """ePrint 2026/2056, Theorem 5.12."""
    return (2 * max(ceil(1 / (2 * (a / sqrt(rate) - 1))), 3) + 1) ** 3 / 3 * n / (rate - 1 / n)


@cache
def lines(n, k, end, count, field=0):
    """'count' lines, one after the other, raise the agreement to 'end' in equal steps. For each: how many of its coins may be unlucky,
    and the bits that the outside points need for it. The first agreement is the one with the least total.
    Given the field's size, a line is a uniform fold by ePrint 2026/3053, Lemma 3.7, and the first agreement takes an eighth of the slack.
    """

    def run(start, whole=True):
        for j in range(count):
            before, after = start + (end - start) * j / count, start + (end - start) * (j + 1) / count
            most = (1 - before) / (after - before)
            if field:
                yield MARGIN * most + 1, 3 * log2(3 * members(before, rate) * field / ((MARGIN - 1) * most)) + log2(
                    count
                )
                continue
            passing = MARGIN * most + 2
            yield (
                passing + members(before, rate) + 1,
                whole
                and 3 * log2(bad_points(after, rate, n) * members(after, rate))
                - log2(passing * (passing - 1) * (passing - most))
                + log2(count),
            )

    rate = k / n
    if end <= sqrt(rate):
        return [(inf, inf)] * count
    starts = (sqrt(rate) + (end - sqrt(rate)) * i / 32 for i in (range(4, 5) if field else range(1, 32)))
    return [*run(min(starts, key=lambda start: sum(coins for coins, _ in run(start, False))))]


def chain_bits(n, k, end, tosses, point_bits, field=0):
    """Line j follows toss tosses[j]. A toss may raise the expected number of bad triples by 2^this, given the points' bits."""
    return min(
        (
            (point_bits - SAMPLE_BITS - need) / u
            for (_, need), u in zip(lines(n, k, end, len(tosses), field), tosses)
            if u
        ),
        default=inf,
    )


def errors(n, k, end, tosses, q, point_bits, uniform=False):
    """That of the outside points, and that of each toss."""
    own, e = lines(n, k, end, len(tosses), q * uniform), chain_bits(n, k, end, tosses, point_bits, q * uniform)
    sample = max(2.0 ** min(need + (e * u if u else 0) - point_bits, 0) for (_, need), u in zip(own, tosses))
    return sample, [
        sum(coins for (coins, _), v in zip(own, tosses) if v == u) / q + (2.0**-e if u < max(tosses) else 0)
        for u in range(max(tosses) + 1)
    ]


@cache
def tested(n, k, t, bits, works, tosses, q, point_bits, uniform=False):
    """t positions were chosen to miss with chance 2^-bits. A lower agreement gives them more bits, and costs the folds some.
    The works are those ahead of the positions and of the folds."""

    def total(more):
        sample, each = errors(n, k, 2 ** (-(bits + more) / t), tosses, q, point_bits, uniform)
        return 2 ** -(bits + more + works[0]) + SHARED * (sum(each) / 2 ** works[1] + sample)

    return bits + min((i / 8 for i in range(32)), key=total) * (bits >= 64)
