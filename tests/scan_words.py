# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The words of functions/hybrid/scan.py: cells tile, curves fit their fields and keep their bars, and rules leave one value (z3, OR-Tools)."""

import re

import numpy as np

from hybrid import SMALL, Hybrid
from functions.hybrid.scan_format import *
from functions.hybrid.scan_model import STARTS
from plan.forced import Forcing
from plan.unique import check_signs, key

# Exact rules fix these, and the walk goes by induction (spec/MIXED.md).
GIVEN = r"steps\.(piece|power|r)|curves\.(octave|below|above|piece|r)|state\.(low|depth.*|jump|age.)|(floors|counts|marks).*"


def values(c):
    def lay(i, a, cut):
        assert 0 <= a.min() and a.max() < 2 ** c.steps[i][3]
        return a >> cut

    r = np.linspace(0, 2**c.places - 1, 2**17, dtype=int)
    return r / 2**c.places, c.run(lambda column: np.c_[column,], lambda n: r >> c.places - n, lay)


assert (
    all(start + 2**e == after for (start, _, e), (after, *_) in zip(STARTS[1:], STARTS[2:]))
    and STARTS[0][0] == STARTS[1][0] == LEAST
)
r, logs = values(STEP)
worst = max(
    abs(logs[piece] / 2**LOG + e - np.log2(np.logaddexp(0, (start + r * 2**e) * np.log(2)))).max()
    for start, piece, e in STARTS[1:-1]
)
assert worst < 2**-16.5 and all(
    LEAST <= (x >> LOG) + e < LEAST + KEYS - BUCKET
    for _, piece, e in STARTS
    for x in (logs[piece].min(), logs[piece].max())
)
for c, sign, grid, bar in (
    (DECAY, 1, -DEPTH - FAINT, 16.8),
    (UP, 1, UP_GRID, 12.3),
    (DOWN, -1, DOWN_GRID, 12.3),
    (QUERY, -1, QUERY_GRID + BUCKET - 1, 11.3),
):
    r, y = values(c)
    assert abs(
        y * 2.0**grid / 2 ** (sign * (np.c_[: c.count] + r) / c.count) - 1
    ).max() < 2 ** -bar and y.max() * 2.0**grid <= 2 ** (sign > 0)

F = Hybrid(SMALL | {"kinds": ["M"]}, plan=False).run()
F.tables = [t for t in F.tables if hasattr(t, "of_scan")]
forcing = Forcing(F)
for t in F.tables:
    check_signs(tuple(tuple(map(key, rule)) for rule in t.entry_rules))
    forcing.planes[t] = {
        i for name, planes in t.fields.items() if re.fullmatch(GIVEN, f"{t.name.split('_')[1]}.{name}") for i in planes
    }
assert not (left := list(forcing.unforced("-"))), left
print("ok")
