# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Rational constants, modulo the fixed prime and modulo a drawn one (spec/PROTOCOL.md, section 8)."""

from fractions import Fraction
from numbers import Integral

import numpy as np

from plan.rooms import Size

PRIME = 2**128 - 9 * 2**32 + 1
LATE_BITS = 125  # Numbers of so many bits are residues of every drawn prime.
POWERS = 8192  # of two, from which late constants are made; 1 is in the middle


class Scalar(int):
    """A residue of the fixed prime that remembers the rational number for which it stands."""

    def __new__(cls, x):
        self = super().__new__(cls, residue(x))
        self.exact = x
        return self


def rational(x):
    if type(x) is Size and (x.parts is None or x.masks):
        raise ValueError("a size with a room is no number")
    if not (isinstance(x, (Integral, np.bool_)) or type(x) is Fraction):
        raise ValueError(f"{x} is no exact number")
    return (
        x
        if type(x) is int
        else x.exact if type(x) is Scalar else x if type(x) is Fraction and x.denominator > 1 else int(x)
    )


def times(a, b):
    return Scalar(rational(a) * rational(b))


def residue(x):
    return (x.numerator * pow(x.denominator, -1, PRIME) if type(x) is Fraction else int(x)) % PRIME


def pieces(numbers):
    """Each dyadic number as a sum of equally many products of a factor and a signed power of two. Returns their count,
    the factors and the powers' numbers. Returns None if the numbers are residues as they stand."""
    numbers = list(map(rational, numbers))
    if all(type(x) is int and 0 <= x < 2**LATE_BITS for x in numbers):
        return None
    rows = [[] for _ in numbers]
    for x, row in zip(numbers, rows):
        assert x.denominator.bit_count() == 1, f"an exact rule has the constant {x}"
        m, power = abs(x.numerator), POWERS // 2 + 1 - x.denominator.bit_length()
        while m:
            zeros = (m & -m).bit_length() - 1
            assert 0 <= power + zeros < POWERS, "a constant is too long"
            m, factor = divmod(m >> zeros, 2**LATE_BITS)
            row.append((factor, power + zeros + POWERS * (x.numerator < 0)))
            power += zeros + LATE_BITS
    count = max(map(len, rows))
    return count, *zip(*(piece for row in rows for piece in row + [(0, 0)] * (count - len(row))))
