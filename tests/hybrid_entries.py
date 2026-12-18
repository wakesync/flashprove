# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""exact_entries.py and exact_codes.py for the sites of functions/hybrid.

python3 tests/hybrid_entries.py [SITE ...]
"""

import sys
from pathlib import Path

import numpy as np

sys.path.append(str(Path(__file__).resolve().parent))
from exact_entries import ERRORS, ONE, check, entry_of, grid_of
from functions.exact import format as exact
from functions.hybrid.experts_format import SIGMOID, SQUARE
from functions.hybrid.format import SITES
from functions.hybrid.rules import WIDE, planner


def ends(halves):
    S = np.array([[h.start / ONE, h.end / ONE] for h in halves]).T
    return S, np.ldexp(1.0, np.clip(np.frexp(S.mean(0))[1] - 9, -134, 119))


def square(cell, halves):
    """Against rounding the sum and its square, or 2^-32."""
    (S, half), y = ends(halves := [h for h in halves if h.end <= ONE << 15]), np.array(
        [h.read[2] ** 2 * h.read[-2] * h.read[-1] / ONE for h in halves]
    )
    S = S.clip(0)
    return (abs(y - S**2) / ((S + half) ** 2 - S**2 + np.maximum(S**2 / 512, 2.0**-32))).max()


def sigmoid(cell, halves):
    """Against rounding the router's input, which moves a logit by 2^-8 of its size, and 2^-13 of the score. It never falls."""
    halves = sorted(halves)
    (S, _), y = ends(halves), np.array([h.read[0] * h.read[1] * h.read[2] * h.read[3] for h in halves], object)
    assert (np.diff(y) >= 0).all()
    low, true = (1 / (1 + np.exp(-t.clip(-700, 700))) for t in (S - abs(S) / 256, S))
    return (abs((y / ONE).astype(float) - true) / (true - low + true / 2**13 + 2.0**-126)).max()


if __name__ == "__main__":
    ERRORS |= {SQUARE: square, SIGMOID: sigmoid}
    for site in (
        ()
        if sys.argv[1:]
        else (
            site
            for t in planner(WIDE | dict(kinds=["ME", "*E"], slots=1)).run().tables
            for site in getattr(t, "sites", ())
        )
    ):
        assert grid_of(site.S) >= entry_of(site.kind).grid, site.name
    for name in sys.argv[1:] or SITES.keys() - exact.SITES:
        for own in (entry := entry_of(name)), entry.second:
            check(own, range(2 ** entry.second.fields["short"]))
        print(f"{name}: {entry.width} planes")
    print("ok")
