#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Independent computation of the two fold constants at the registered shapes (PREREG metric 2).

Does not import weight_sums. Two methods:
  mpmath  the root at 256 bits of precision; the nearest binary32 is found by stepping from a
          float64 guess over neighbouring binary32 numbers and comparing distances in mpmath; a
          distance tie (impossible for an irrational root) is reported, not resolved.
  exact   integer arithmetic: floor of the scaled root by math.isqrt, rounding by exact squaring.
Writes values.json next to this file (refuses to overwrite) and prints it.
usage: python3 independent_values.py [--check]   (--check: compare with the existing values.json, write nothing)
"""

import json
import math
import os
import struct
import sys

import mpmath

PRECISION_BITS = 256
SHAPES = [(5120, 128), (5120, 256)]


def t_of(width):
    t = 0
    while 4 ** (t + 1) <= width:
        t += 1
    return t


def f32_word(x):
    return struct.unpack("<I", struct.pack("<f", x))[0]


def f32_value(word):
    return struct.unpack("<f", struct.pack("<I", word))[0]


def by_mpmath(numerator, denominator):
    mpmath.mp.prec = PRECISION_BITS
    root = mpmath.sqrt(mpmath.mpf(numerator) / mpmath.mpf(denominator))
    guess = f32_word(float(root))  # float() rounds to binary64, then pack rounds to binary32 (double rounding)
    candidates = [guess - 1, guess, guess + 1]  # the nearest binary32 is within one step of the guess
    distances = [abs(mpmath.mpf(f32_value(w)) - root) for w in candidates]
    best = min(distances)
    winners = [w for w, dist in zip(candidates, distances) if dist == best]
    if len(winners) != 1:
        raise SystemExit(f"mpmath: a tie at {numerator}/{denominator}")
    return winners[0], mpmath.nstr(root, 40)


def by_exact(numerator, denominator):
    # sqrt(q) * 2^k in [2^23, 2^24), with q = numerator / denominator below 2^46 (true at every registered shape),
    # so k >= 0: the smallest k with numerator * 4^k >= denominator * 2^46.
    if numerator >= denominator * 2**46:
        raise SystemExit("this method assumes q < 2^46")
    k = 0
    while numerator * 4**k < denominator * 2**46:
        k += 1
    big_n, big_d = numerator * 4**k, denominator
    assert big_d * 2**46 <= big_n < big_d * 2**48
    m = math.isqrt(big_n // big_d)
    if 4 * big_n > (2 * m + 1) ** 2 * big_d or (4 * big_n == (2 * m + 1) ** 2 * big_d and m % 2):
        m += 1
    exponent = 23 - k
    if m == 2**24:
        m, exponent = m // 2, exponent + 1
    return ((exponent + 127) << 23) | (m - 2**23)


def compute():
    rows = []
    for width, head in SHAPES:
        t = t_of(width)
        row = {"width": width, "head": head, "t": t}
        for name, den in (("c_0", 4**t), ("c_q", 4**t * head)):
            word_m, decimal = by_mpmath(width, den)
            word_e = by_exact(width, den)
            if word_m != word_e:
                raise SystemExit(f"the two methods differ at {width}, {head}, {name}")
            row[name] = {
                "exact_real": f"sqrt({width} / {den})",
                "decimal_40_digits": decimal,
                "word": f"0x{word_m:08X}",
                "binary32_value": repr(f32_value(word_m)),
            }
        rows.append(row)
    return {
        "experiment": "20261129-214-fold-constants",
        "rule": "t = largest integer with 4^t <= width; c_0 = RN32(sqrt(width / 4^t)); "
        "c_q = RN32(sqrt(width / (4^t * head))); RN32 = nearest binary32, ties to even, one rounding",
        "methods": [f"mpmath {mpmath.__version__} at {PRECISION_BITS} bits", "exact integer square roots"],
        "values": rows,
    }


def main():
    result = json.dumps(compute(), indent=2) + "\n"
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "values.json")
    if sys.argv[1:] == ["--check"]:
        with open(path, encoding="ascii") as file:
            same = file.read() == result
        print("values.json matches" if same else "values.json DIFFERS")
        return 0 if same else 1
    if os.path.exists(path):
        raise SystemExit("values.json exists; this script does not overwrite it")
    with open(path, "x", encoding="ascii") as file:
        file.write(result)
    print(result, end="")
    return 0


if __name__ == "__main__":
    sys.exit(main())
