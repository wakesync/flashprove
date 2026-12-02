#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Tests fold_constants() of weight_sums/weight_sums.py against main's literals and an independent computation.

fold_constants(width, head) returns the binary32 bit patterns of the two fold constants it defines using
c = sqrt(d) / 2^t. This c equals the sqrt(d) / 64 in docs/model.md section 11.3 only when t = 6;
for other widths, using c is a choice made in PR #234. This test checks:
1. at (5120, 128) the words 0x3F8F1BBD and 0x3DCA62C2, the literals that weight_sums.py and bin/weight_sums held
   before fold_constants() existed;
2. at (5120, 256) the words recorded in experiments/20261129-214-fold-constants/values.json;
3. at a fixed list of shapes, agreement with a second computation written here independently of
   weight_sums.py: the nearest binary32 number to the root, found with fractions.Fraction (exact) by
   bisection over the binary32 numbers, with the tie rule checked by exact squaring.
It needs numpy and gguf-py, because it imports weight_sums.py. Exit status 0 if every check passes, else 1.
usage: python3 weight_sums/tests/fold_constants_test.py
"""

import os
import struct
import sys
from fractions import Fraction

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), ".."))
import weight_sums  # noqa: E402  (the path is set first)

SHAPES = [
    (5120, 128), (5120, 256), (5120, 64), (2048, 64), (4096, 128), (4095, 128), (16383, 128), (16384, 128),
    (8192, 128), (7168, 128), (3072, 128), (1, 1), (2, 1), (3, 1), (4, 1), (2**32 - 1, 1), (1, 2**32 - 1),
    (2**32 - 1, 2**32 - 1), (5120, 3), (5120, 96), (5120, 192), (6144, 128), (12288, 128),
]


def value_of(word):
    """The exact value of a positive normal binary32 bit pattern, as a Fraction."""
    return Fraction(struct.unpack("<f", struct.pack("<I", word))[0])


def nearest_word(square):
    """The bit pattern of the binary32 number nearest to sqrt(square), ties to the even significand.

    Bisection over the positive binary32 bit patterns, which are ordered as their values: find the
    largest word w with value(w)^2 <= square, then choose between w and w + 1 by comparing
    square with the square of their midpoint.
    """
    low, high = 0x00800000, 0x7F7FFFFF  # the smallest and the largest normal binary32 number
    assert value_of(low) ** 2 <= square < value_of(high) ** 2
    while low < high:
        middle = (low + high + 1) // 2
        if value_of(middle) ** 2 <= square:
            low = middle
        else:
            high = middle - 1
    if value_of(low) ** 2 == square:
        return low
    midpoint = (value_of(low) + value_of(low + 1)) / 2
    if square > midpoint**2 or (square == midpoint**2 and low % 2 == 1):
        return low + 1
    return low


def independent(width, head):
    t = 0
    while 4 ** (t + 1) <= width:
        t += 1
    return nearest_word(Fraction(width, 4**t)), nearest_word(Fraction(width, 4**t * head))


def main():
    failures = []

    def check(passed, text):
        if not passed:
            failures.append(text)

    found = weight_sums.fold_constants(5120, 128)
    check(found == (0x3F8F1BBD, 0x3DCA62C2), f"(5120, 128) gives {found[0]:#010x}, {found[1]:#010x}")
    check(
        weight_sums.NORM_CONSTANT.view("<u4") == 0x3F8F1BBD and weight_sums.QUERY_CONSTANT.view("<u4") == 0x3DCA62C2,
        "NORM_CONSTANT or QUERY_CONSTANT differs from the literal",
    )
    found = weight_sums.fold_constants(5120, 256)
    check(found == (0x3F8F1BBD, 0x3D8F1BBD), f"(5120, 256) gives {found[0]:#010x}, {found[1]:#010x}")
    for width, head in SHAPES:
        mine, theirs = weight_sums.fold_constants(width, head), independent(width, head)
        check(mine == theirs, f"({width}, {head}): fold_constants {mine}, independent {theirs}")
    for bad in ((0, 128), (5120, 0), (2**32, 128), (5120, -1), (5120.0, 128), (True, 128)):
        try:
            weight_sums.fold_constants(*bad)
            check(False, f"{bad} is accepted")
        except ValueError:
            pass
    for text in failures:
        print("fold_constants_test: failed: " + text)
    print(f"fold_constants_test: {len(failures)} failed checks")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
