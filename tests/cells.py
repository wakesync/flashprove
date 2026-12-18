# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A curve in cells lays each argument in one way, as all settings of a narrow table show.

python3 tests/cells.py [bent | wider]
"""

import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ints.cells import CODE, exp_cells, wider
from functions.ints.rules import cell_rules
from functions.ints.settings import curve_planes, curve_value, place_cells
from plan.function import Function, axes

curve = place_cells(exp_cells(7, "bent" in sys.argv, wider if "wider" in sys.argv else CODE), 2**12 - 1)
F = Function("cells", 1, True, {}, plan=False)
place, lane = axes(place=1, lane=32)
t = F.table("t", place, (), lane, curve["fields"])
argument, forms = cell_rules(t, curve)
kept = np.arange(1 << t.width, dtype=np.int64)


def value(form, x):
    return form.c0 + sum(c * (x >> i & 1) for i, c in form.coefs.items())


for rule in t.entry_rules:
    total = sum(value(f, kept) * value(g, kept) for f, g in zip(rule[::2], rule[1::2]))
    assert total.min() >= 0
    kept = kept[total == 0]
found = value(argument, kept)
order = found.argsort()
assert (found[order] == np.arange(len(kept))).all() and len(kept) == 1 + (len(curve["units"]) << 6) + 2**12
planes = curve_planes(curve, found)
assert (sum(p.astype(np.int64) << i for i, p in enumerate(planes)) == kept).all()
assert all((value(f, kept) == curve_value(g, planes)).all() for f, g in zip(forms, curve["forms"]))
print(f"of 2^{t.width} settings, {len(kept)} keep the rules: one for each argument from 0 on, as the model lays it")
