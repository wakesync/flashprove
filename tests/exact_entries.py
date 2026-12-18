# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lists every setting of an entry's planes that the exact function's entry rules allow, and shows for each site:
- Its sums lie on its grid, whatever bits the tables hold.
- No entry rule is negative where the earlier ones hold.
- Under a copy's rules each sum has just one setting of the table's planes, which is the honest prover's.
- Under the rule of a block, all settings of a sum agree on what other rules read.
- Its hashed bits fix its planes, and its form zero says whether the sum is on the boundary.

    python3 tests/exact_entries.py [SITE ...]
"""

import sys
from collections import defaultdict, namedtuple
from functools import cache
from itertools import pairwise
from pathlib import Path

import numpy as np

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from functions.exact.format import SITES, entry as entry_of
from functions.exact.gadgets import EXP, FRACTION, GATE, SIGN, SLACK, STORE, power
from functions.exact.rules import WIDE, planner
from functions.exact.sites import grid_of
from plan.function import Function, axes

ONE, FAR = power(0), power(1000)
DEFAULTS = dict(side=0, outer=0, level=0, edge=0, line=0, E1=0, E2=0, size=0, rate=1, highest=0, masked=0)
Half = namedtuple("Half", "start end side read")  # of a cell
ERRORS = {}  # in place of largest_error, for other functions' cells


def table(fields):
    return Function("entries", plan=False).table("t", *axes(place=1, slot=1, lane=32), fields)


def planes_of(forms):
    return {plane for f in forms for plane in getattr(f, "coefs", ())}


def at(f, X):
    """A form's values. X has a column for each setting."""
    coefs, c0 = ({}, f) if isinstance(f, int) else (f.coefs, f.c0)
    out = np.full(X.shape[1], c0, np.int64 if abs(c0) + sum(map(abs, coefs.values())) < 2**31 else object)
    for plane, c in coefs.items():
        out[X[plane]] += c
    return out


def both_ways(X, plane):
    X = np.repeat(X, 2, 1)
    X[plane, 1::2] = True
    return X


def extend(X, free, rules):
    """All ways to set the free planes, which are 0 so far. Where a rule says that f is a bit, hopeless ones are dropped early."""
    free = set(free)
    for f, g, *more in rules:
        for plane in sorted(free & planes_of([f, g, *more]), reverse=True):
            X, free = both_ways(X, plane), free - {plane}
            if not more and f.coefs == g.coefs and f.c0 == g.c0 + 1:
                value, left = at(f, X), [f.coefs.get(i, 0) for i in free]
                X = X[:, (value + sum(c for c in left if c < 0) <= 1) & (value + sum(c for c in left if c > 0) >= 0)]
        product = at(f, X) * at(g, X) + sum(at(a, X) * at(b, X) for a, b in zip(more[::2], more[1::2]))
        assert (product >= 0).all(), "an entry rule can be negative"
        X = X[:, product == 0]
    for plane in free:
        X = both_ways(X, plane)
    return np.ascontiguousarray(X)


def classes(X, rules, *forms):
    """The settings, grouped by all that these rules and forms see of them."""
    groups, live = defaultdict(list), {*np.flatnonzero(X.any(1))}
    for i, *seen in zip(range(X.shape[1]), *(at(f, X).tolist() for f in sum(rules, forms) if planes_of([f]) & live)):
        groups[*seen].append(i)
    return groups.values()


def numbers(X):
    return [int.from_bytes(column.tobytes(), "little") for column in np.packbits(X, 0, "little").T]


def laid(fields, values):
    number = 0
    for name, width in reversed(fields.items()):
        assert 0 <= values[name] < 2**width
        number = number << width | values[name]
    return number


def tell_apart(forms, X):
    bits = np.array([at(f, X) for f in forms])
    assert (
        np.isin(bits, (0, 1)).all() and len({*numbers(bits > 0)}) == X.shape[1]
    ), "the hashed bits don't fix the planes"


def span(intervals):
    intervals = sorted(x for x in intervals if x[0] < x[1])
    assert all(a[1] == b[0] for a, b in pairwise(intervals)), "a sum has no setting, or two"
    return intervals[0][0], intervals[-1][1]


def largest_error(cell, halves):
    """Against what rounding to bf16 may cost: once, or for a gate at its input, its output and the other factor."""
    S = np.array([[h.start / ONE, h.end / ONE] for h in halves]).T
    y, most = np.array([h.read[0] * h.read[1] * h.read[2] * h.read[3] / ONE for h in halves]), 255 * 2.0**120
    if cell is EXP:
        return (abs(y - 2**-S) / np.maximum(2**-S / 256, 2.0**-144)).max()
    half = np.ldexp(1.0, np.clip(np.frexp(S.mean(0))[1] - 9, 4 * getattr(cell, "least", 0) - 134, 119))
    if type(cell) is type(STORE):
        assert not (y % (2 * half)).any()
        return (abs(y - S.clip(-most, most)) / half).max()
    low, true, high = (g / (1 + np.exp(np.minimum(-g, 700))) for g in (S - half, S, S + half))
    allowed = np.maximum(abs(low - true), abs(high - true)) + np.maximum(abs(true) / 128, 2.0**-134)
    return (abs(y - true) / allowed)[abs(S) <= most].max()


@cache
def cells(cell):
    """A setting of the cell's planes stands for the half of a cell beside its boundary. Returns the settings and their codes."""
    forms = DEFAULTS | cell.read(t := table(cell.fields | {"spare": 1}))
    X, halves, codes = extend(np.zeros((t.width, 1), bool), range(t.width - 1), t.entry_rules), defaultdict(list), []
    for setting, *values in zip(numbers(X), *(at(f, X).tolist() for f in forms.values())):
        side, outer, level, edge, line, E1, E2, *_, masked = values[: len(DEFAULTS)]
        boundary = (edge * E1 * E2 << cell.edge_unit) + line * power(cell.line_unit)
        assert side in (0, 1) and outer in (0, 1) and not boundary & power(cell.unit) - 1
        start, end = sorted(
            [boundary, FAR * (1 - 2 * side) if outer else boundary + power(cell.unit + 4 * level - 1) * (1 - 2 * side)]
        )
        halves[masked].append(Half(start, end, side, values[5:]))
        [(key, n)] = {cell.code(S, *[True] * masked) for S in (start, end - 1)}
        assert laid(cell.fields, cell.planes(key, n)) == setting, (key, n)
        assert cell.numbers(key, n).items() | {("E1", cell.E1[key]), ("E2", cell.E2[key])} <= {*zip(forms, values)}, (
            key,
            n,
        )
        codes.append((key, n))
    assert len({(key % 256, n % 2**16) for key, n in codes}) == len(codes), "a code doesn't fit three bytes"
    for masked, own in halves.items():
        assert span(own) == {SIGN: (0, FAR), FRACTION: (0, ONE), EXP: (-FAR * masked, FAR)}.get(
            cell, getattr(cell, "reach", (-FAR, FAR))
        )
        inner = sorted(h for h in own if -FAR < h.start < h.end < FAR)
        assert all(
            b == (a.end, 2 * a.end - a.start, a.side + 1, a.read) for a, b in zip(inner[::2], inner[1::2], strict=True)
        )
    if type(cell) is type(STORE) or cell in (EXP, GATE, *ERRORS):
        tell_apart(cell.hashed(t), X)
        print(
            f"{type(cell).__name__}: {len(codes)} half cells, which err at most {(error := ERRORS.get(cell, largest_error)(cell, halves[0])):.3f} of bf16's bound"
        )
        assert error <= 1
    return X, codes


def check(entry, shorts):
    """With the slack of a block, a sum stays in its cell. In a copy, which allows these shorts, the distances tile the half cell."""
    t = table(fields := {name: n for name, n in entry.fields.items() if name != "short"})
    cell, grid, forms, (all_cells, codes) = entry.cell, power(entry.grid), DEFAULTS | entry.read(t), cells(entry.cell)
    free = {*range(len(all_cells) - 1, t.width)} - planes_of([t.d])
    on_d = [pair for pair in t.entry_rules if planes_of(pair) & planes_of([t.d])]
    on_k = [pair for pair in t.entry_rules if planes_of(pair) & free and pair not in on_d]
    all_cells = np.pad(all_cells, ((0, t.width - len(all_cells)), (0, 0)))
    hashed = entry.hashed(whole := table(fields | entry.fields))
    assert all(
        hashed.pop().coefs == {plane: 1} for plane in reversed(range(t.width, whole.width))
    ), "the planes short aren't hashed"
    assert planes_of([forms["B1"], forms["B2"]]) <= free
    for i, *_ in classes(all_cells, on_k + on_d, *map(forms.get, ("side", "outer", "level", "D", "short"))):
        X, tiles = extend(all_cells[:, [i]], free, on_k), []
        for settings in X, extend(X[:, :1], t.d.coefs, []):
            tell_apart(hashed, settings)
        side, outer, level = (int(at(forms[name], X)[0]) for name in ("side", "outer", "level"))
        width = power(10 - entry.first if outer else cell.unit + 4 * level) // grid
        for alike in (X[:, members] for members in classes(X, on_d, forms["D"], forms["short"])):
            loose = extend(alike[:, :1], t.d.coefs, on_d)
            tight = loose[:, np.isin(at(forms["short"], loose), shorts)]
            tight = tight[:, at(forms["D"], tight).argsort()]
            any_D, D = at(forms["D"], loose).tolist(), at(forms["D"], tight).tolist()
            for B, zero, x in (
                zip(at(forms["B1"], alike) * at(forms["B2"], alike), at(forms["zero"], alike), alike.T) if any_D else ()
            ):
                least = lambda halves: -(-halves * ONE**2 // (2 * B * grid))  # distance that B takes at least so far
                low, high = least(2 * (min(any_D) - SLACK) + 1), -least(-2 * (max(any_D) + SLACK) - 1)
                assert (high < 0 if side else low >= 0) and (
                    outer or -width <= low and high < width
                ), "a sum can leave its cell"
                assert low == high == 0 if zero else not low <= 0 <= high
                tiles.append(tile := (least(2 * D[0]), least(2 * D[-1] + 2)))
                for distance in (
                    (tile[0], sum(tile) // 2, tile[1] - 1) if cell is not FRACTION and tile[0] < tile[1] else ()
                ):
                    k, honest, _ = entry.measure(distance * grid)
                    setting = tight[:, [D.index(honest)]] ^ alike[:, :1] ^ x[:, None]
                    assert D == [*range(D[0], D[-1] + 1)] and numbers(setting) == [
                        laid(fields, entry.planes(*codes[i], k, honest))
                    ]
        assert cell is FRACTION or span(tiles) == ((-width // 2, 0) if side else (0, width // 2))


if __name__ == "__main__":
    for site in (site for t in planner(WIDE | dict(layers=2)).run().tables for site in getattr(t, "sites", ())):
        assert grid_of(site.S) == entry_of(site.kind).grid, site.name
    for name in sys.argv[1:] or SITES:
        for own in (entry := entry_of(name)), entry.second:
            check(own, range(2 ** entry.second.fields["short"]))
        print(
            f"{name}: {entry.width} planes, with one setting for each multiple of 2^{entry.grid} within 2^{9 - entry.first} of a boundary"
        )
    print("ok")
