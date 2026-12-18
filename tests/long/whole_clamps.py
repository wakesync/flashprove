# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The table of k and v lies by heads. A clamp there counts on its token's row, and on no other.

    python3 tests/long/whole_clamps.py
"""

import numpy as np

import ints
from functions.ints.cells import lengthened, served
from functions.planes.small import SmallWhole
from plan.check import Trace
from plan.equation import SHORT
from plan.tensors import size

settings = lengthened(served(ints.made_up_settings(ints.SIZES["small"][0], 2), "unsigned"), 512, 8, keys=128, finer=7)
guard = {"question": 3, "clear": 9, "window": 2}
F = SmallWhole(settings, 2, 2, 512, plan=False, toy=True, safeguard=guard, **SHORT).named()
t = next(t for t in F.tables if t.name == "layer1/keys")
T, marks = F.limits.guard.T, F.limits.marks(t)
random = np.random.default_rng(1)
for _ in range(20):
    trace, at = Trace(F, {}), {a: int(random.integers(a.size)) for a in t.axes}
    trace.bits[t] = np.zeros([t.width, *(a.size for a in t.axes)], np.uint8)
    trace.bits[t][(t.fields["excess"][-2], *at.values())] = 1
    row = [at[t.home[0]], *(at[a] for a in T[1:])]
    assert np.argwhere(trace.evaluate(marks, T)).tolist() == [row], at
print("ok")
