# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The codes of q and k: no entry rule is negative, the hashed bits fix the planes, and the tie to a store's cell leaves one value.

python3 tests/long/far_codes.py
"""

import sys
from itertools import product
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parents[2])
from functions.exact.gadgets import STORE
from functions.far.format import TOTAL_CODE, Codes, hashed_total, read_total
from plan.function import Function, axes
from plan.unique import check_tables

F = Function("codes", exact=True)
coding = Codes({})
for side in "qk":
    t = F.table(side, *axes(place=1, slot=1, lane=32), coding.fields, hashed=True)
    forms = coding.read(t, side)
    F.code_bits(t, coding.hashed(t))
whole = F.table("total", *axes(place=1, slot=1, lane=32), TOTAL_CODE, hashed=True)
total = read_total(whole)
F.code_bits(whole, hashed_total(whole))
print(check_tables(F))


def at(form, t=t, **states):
    return form.c0 + sum(form.coefs.get(t.fields[name][i - 1], 0) for name, i in states.items() if i)


ties = {}
for high, low, power in product(range(16), range(16), range(7)):
    if power > 1 or power == high // 8:
        mantissa = at(forms["mantissa"], high=high, low=low) - 2 * low * (high // 8)
        ties.setdefault(mantissa * at(forms["power"], power=power) - at(forms["lacking"], power=power), []).append(
            (mantissa, power)
        )
for key, n in product(range(64), range(-8192, 8192)):
    if max(n, ~n) >= 512 * (key > 0) and (key < 63 or max(n, ~n) <= 2 * STORE.largest):
        size = STORE.numbers(key, n)["size"]
        assert ties[size]
        for mantissa, power in ties[size]:
            X = 4 * key + at(forms["exponent"], power=power)
            assert mantissa * 2**X == size * 16**key if power > 1 else abs(size) < 256 and X == key == 0
print("Every cell has a code, which holds its value or says that it is subnormal.")

ties = {}
for high, low, power in product(range(17), range(16), range(13)):
    if (high > 0) == (power > 0) and (high or not low):
        mantissa = at(total["mantissa"], whole, high=high, low=low) - 2 * low * (high > 8)
        ties.setdefault(mantissa * at(total["power"], whole, power=power), []).append((mantissa, power))
for key, n in product(range(64), range(-8192, 8192)):
    if max(n, ~n) >= 512 * (key > 0) and (key < 63 or max(n, ~n) <= 2 * STORE.largest):
        [(mantissa, power)] = ties[64 * (size := STORE.numbers(key, n)["size"])]
        assert mantissa * 2 ** (rank := 4 * (key + power // 4) + power % 4) == size * 16**key * 2**7 and rank < 262
print("In the total program every cell has one code, which holds its value.")
