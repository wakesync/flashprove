# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Entrywise products whose lanes are extended along nodes (MACHINE.md, section 6: "slopes")."""

from fractions import Fraction
from functools import cache
from math import prod

ROUNDS, DEGREE = 5, 17
EIGHT = (1, 1, 3), (3, 2, 6), (4, 1, 3), (3, 1, 3), (1, 0, 2), (2, 1, 2), (0, 1, 12), (-1, 1, 3)
FOUR = (0, 1, 1), (1, 0, 1), (1, 1, 1), (-1, 1, 2)


@cache
def factors(nodes):
    """Entry (l, j, i) is factor l of B_j at corner i."""
    n, s = range(len(nodes)), [scale for _, _, scale in nodes]
    d = [[u * y - x * v for x, y, _ in nodes] for u, v, _ in nodes]
    table = {
        (l, j, i): d[i][l] if l != j else Fraction(s[j], s[i] * prod(filter(None, d[i])))
        for l in n
        for j in n
        for i in n
    }
    assert all(prod(table[l, j, i] for l in n) == (i == j) for j in n for i in n)  # Soundness needs only this.
    return tuple(table.values())


def lane_weights(p, point):
    """What stands for eq of the point's first five rounds."""

    def along(axis, first, nodes):
        n = len(nodes)
        each = p.sum(f"l {axis}", p.const(factors(nodes), **{"l": n, axis: n, "i": n}), point.eq(first, i=n))
        return [each.at(l=l) for l in range(n)]

    terms = along("j", 0, EIGHT) + along("q", 3, FOUR)
    return p.sum("q j", p.sum("j", *terms[:4]), p.sum("j", *terms[4:8]), *terms[8:]).reshape(i=32)
