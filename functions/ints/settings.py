# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What rules, model and converter share: the feature codes and the curves (FUNCTION.md).

A folder of weights has its public settings in settings.json:

    shape    width, queries (for each key head), key_heads, dense and neurons (of a dense layer; of a half), experts
    sum      the bound on a sum of features times weights
    logit    the same for the head
    code     if wanted, that of the norms between layers, in place of "TWO"
    bits     if wanted, those of the weights "o", "down" and "router"
    rotary   theta, amplitude
    start    the embedding's norm
    unit     a nat is 2^unit in the logits
    layers   for each:
        bits     if wanted, those of its own weights "o" and "down"
        rotary   whether it rotates
        q, k     scale (by head and pair), shift and, if wanted, reach (by head: a bound on the length of its scaled sums)
                 and q's boost (a factor on the scores)
        v        shift, bits, top (how many bits the clamp holds) and, if wanted, finer
        exp      a curve
        o        scale (by head), shift, weight
        inner    a norm and, if wanted, its code in place of "THREE"
        router   bits (of the share) and sigmoid (a curve), or null
        halves   the plain one, then any routed one: stages, shift, weight, loud, groups and, if wanted, its own sum,
                 gate_sum (if the gates' is less) column (the longest column of down; o may have one too); a group may have spread (Steps.together)
        keep
        outer    a norm

A norm has eps, target, shift, top and, between layers, gain. It may have extra (the code's bits under an input's, if not 3),
unsigned (the excess takes its sign from the code) and carry (its bits). A curve has low (its window's bits), offset (added to
the argument), gates and forms. Each of these is {plane: coefficient}, with names such as "one", "low17", "above0",
"over2" and "gates5". One in cells has cell, pins, cells (code, pinned planes, units), lengths, rule (a row of
coefficients on the code for each code plane and pin), gates and forms. A group has gate, cut, line, lag, slope and lift (Steps.forms).

Head number g x key_heads + k reads key head k. Coordinates i and i + 64 of a head are a rotary pair.
"""

from functools import cached_property
from math import isqrt

import numpy as np

import own

HEAD, GROUP = 128, 128
BY_STEP = "lag", "slope", "lift"  # A group has these for the sign and for each plane of the stages.
GATE_SCALES = 96  # Every group's gate scale divides this.
CARRY_BITS, CARRY_SHIFT = 24, 32
# Of the wide frame: the constant input; the planes of a further norm's root and factor; blocks on a shelf of the pool;
# a share's planes, its usual bits and those that its division cuts; and how near two logits must be to share their weight.
ONES, ROOT_BITS, FACTOR_BITS, SHELF, SHARE_BITS, SHARE_UNIT, SHARE_SHIFT, NEAR = 512, 51, 20, 8, 16, 11, 32, 50
WEIGHT_BITS = {
    "second_o": 10,
    "o": 9,
    "router": 15,
    "embedding": 15,
    "first_k": 23,
    "first_v": 23,
}  # All others have 8.


# The provider writes the settings, so the planner takes only these keys, and only integers within these limits.
LIMITS = {
    "width queries key_heads experts amplitude block shelves ranks": (1, 2**14),
    "dense neurons": (1, 2**15),
    "sum weight keep loud counts boost gate": (1, 2**24),
    "logit theta reach": (1, 2**46),
    "shift unit bits top": (1, 62),
    "low": (0, 48),
    "offset": (-(2**50), 2**50),
    "stages cut": (1, 24),
    "lift": (-(2**14), 2**14),
    "scale": (0, 2**24),
    "o.scale target": (1, 2**60),
    "gain": (0, 2**62),
    "eps floor": (0, 2**120),
    "gates forms lag slope line": (-(2**32), 2**32),
    "bits.o bits.down": (8, 10),
    "bits.router": (9, 16),
    "bits.head": (8, 15),
    "bits.embedding": (15, 23),
    "halves.sum": (1, 2**28),
    "v.finer": (8, 8),
    "extra": (1, 3),
    "unsigned": (0, 1),
    "carry": (8, 24),
    "o.bits": (10, 16),
    "o.down": (0, 1),
    "gate_sum": (1, 2**24),
    "column": (1, 2**20),
    "spread": (0, 2**11),
    "cell": (6, 26),
    "pins": (0, 5),
    "cells": (0, 2**12),
    "lengths rule": (-(2**16), 2**16),
    "words": (0, 2**18),
    "limits": (0, 2**62),
    "chunk": (1, 2**16),
    "warmth": (1, 2**14),
    "join.live join.finer": (0, 22),
    "join.keys": (128, 2**13),
    "join.weights": (1, 2**22),
}
LIMITS = {key: limits for keys, limits in LIMITS.items() for key in keys.split()}
NOT_NUMBERS = "layers.rotary", "words.framed", "code", "inner.code"


def check_settings(x, *path, limits=LIMITS):
    if not path and not x["layers"]:
        raise ValueError("a model needs layers")
    if isinstance(x, dict):
        for key, value in x.items():
            if value is None and key != "router" and path != ("words",):
                raise ValueError(f"the setting {key} has no value")
            check_settings(
                None if key == "more" else value, *path, key, limits=limits
            )  # All that is committed (wide.py).
    elif isinstance(x, list):
        for value in x:
            check_settings(value, *path, limits=limits)
    elif x is not None and ".".join(path[-2:]) not in NOT_NUMBERS:
        parent, key = ("", *path)[-2:]
        general = parent if parent in ("gates", "forms", "words", "limits") else parent != "bits" and key
        least, most = limits.get(f"{parent}.{key}") or limits.get(general, (0, -1))
        if type(x) is not int and path[-1] != "theta" or not least <= x <= most:
            raise ValueError(f"the setting {'.'.join(path)} can't be {x!r}")


def holds(digits):
    """The largest number that so many signed bytes hold."""
    return 127 * (256**digits - 1) // 255


def digits_for(bound):
    return next(d for d in range(1, 16) if bound <= holds(d))


def bits_for(bound):
    return int(bound).bit_length()


class Code:
    """Feature j is constant[j] + the sum of coefs[i][j][b] x (bit b of input i + half). The features are then
    the sum of along[i] x input i / half, plus small multiples of the vectors across."""

    STRETCH = 64

    def __init__(self, coefs, constant, across):
        self.coefs, self.constant, self.across = np.array(coefs), np.array(constant), np.array(across, ndmin=2)
        self.inputs, self.features, self.bits = self.coefs.shape
        self.half, self.along = 1 << self.bits - 1, self.coefs[:, :, -1]
        self.gauge = np.vstack([self.along, self.STRETCH * self.across])
        self.args = {"coefs": coefs, "constant": constant}

    def encode(self, n):
        """Rows of inputs to rows of features. The parts of either follow one another."""
        bits = np.arange(2 * self.half)[:, None] >> np.arange(self.bits) & 1
        f = sum((bits @ coefs.T)[part + self.half] for coefs, part in zip(self.coefs, np.split(n, self.inputs, -1)))
        return (f + self.constant).swapaxes(-1, -2).reshape(*n.shape[:-1], -1)

    def cap(self, norm, width, bound, ones=0):
        """If a line's blocks w have a total of |gauge w|^2 up to this, its sums on the norm's output keep the bound.
        32 channels may read as the constant 'ones'."""
        length = (norm["target"] >> norm["shift"] + norm.get("extra", 3)) + isqrt(width) // 2 + 2
        return (bound * self.half) ** 2 // (length**2 + 32 * ones**2 + width // self.inputs * self.strays)

    @cached_property
    def strays(self):
        """The most that the small multiples add to an input's square."""
        n = np.indices([2 * self.half] * self.inputs).reshape(self.inputs, -1).T - self.half
        stray = self.encode(n) * self.half - n @ self.along
        multiples = np.rint(stray @ np.linalg.pinv(self.across)).astype(int)
        assert (multiples @ self.across == stray).all()
        off = abs(multiples).max(0) // self.STRETCH + 1
        return int(off @ off)

    def shorten(self, lines, cap):
        """Halves a line, toward zero, until it is under the cap."""
        lines = lines.reshape(-1, self.features, lines.shape[-1] // self.features).copy()
        while (long := ((self.gauge @ lines) ** 2).sum((1, 2)) > cap).any():
            lines[long] = np.trunc(lines[long] / 2)
        return lines

    def shorten_heads(self, lines, first, numbers, cap, bound):
        """Halves a head of q or k, with its first sums (0 for q), until it keeps its reach."""
        heads, first = lines.reshape(len(numbers["reach"]), HEAD, -1).copy(), first + np.zeros(len(lines), int)
        while True:
            heads = self.shorten(heads, cap).reshape(heads.shape)
            y = (self.gauge.astype(float) @ heads.reshape(len(lines), self.features, -1)).reshape(heads.shape)
            squares = head_squares((y @ y.swapaxes(1, 2)).astype(int), -(-(bound**2) // cap), numbers["scale"], first)
            if not (long := ~keeps_reach(squares, numbers["reach"])).any():
                return heads.reshape(lines.shape), first
            for x in heads, first.reshape(-1, HEAD):
                x[long] = np.trunc(x[long] / 2)


TWO = Code([[[0, 0, 1, 2, 3, 6, 12, 24, 49, 97], [-1, -2, 0, 0, -4, -8, -16, -32, -60, -124]]], [-97, 124], [1, 4])
THREE = Code(
    [
        [[1, 0, 0, 0, 0, 2, 4, 8, 16], [1, -1, -2, -4, -8, -13, -26, -52, -104], [2, 0, 0, 0, 0, 4, 8, 16, 32]],
        [[1, 0, 2, 2, 6, 10, 20, 40, 80], [1, -1, 1, -1, 1, -1, -2, -4, -8], [1, -2, 0, -4, -4, -12, -24, -48, -96]],
    ],
    [-96, 112, 64],
    [2, 3, 4],
)
CODES = {
    "TWO": TWO,
    "THREE": THREE,
    "FINE": Code(
        [[[-1, -2, 1, 2, 4, 3, 6, 12, 24, 48, 96], [1, 2, 0, 0, 0, 4, 8, 16, 32, 64, 128]]], [-96, -128], [5, -4]
    ),
    "FINEST": Code(
        [
            [
                [1, -1, 1, 2, 1, 1, 6, 12, 24, 48, 96],
                [-2, 3, -1, -2, 3, 7, 6, 12, 24, 48, 96],
                [1, -1, 1, 2, 1, 2, 7, 14, 28, 56, 112],
            ]
        ],
        [-96, -96, -112],
        [[1, -1, 0], [2, 2, -3]],
    ),
}

# A narrow expert's input has 13 bits, but can lie just below their range. It is given as two digits of seven.
NARROW_INPUT, SPLIT = 13, Code(
    [[[1 << i for i in range(7)] + [0] * 7, [0] * 7 + [1 << i for i in range(7)]]], [0, -64], [128, -1]
)


def is_narrow(layer):
    """Routed experts whose sums have four digits are plain bytes, and read no features."""
    return bool(layer.get("router")) and layer["halves"][-1].get("sum", 0) > holds(3)


def finer_v(layer):
    """If v's sums have so many more low bits, its weights have two digits and read x itself."""
    return layer.get("v", {}).get("finer", 0)


def has_own_sums(settings):
    return any(
        "finer" in layer["v"] or "sum" in half or "gate_sum" in half
        for layer in settings["layers"]
        for half in layer["halves"]
    )


def plain_cap(norm, width, bound, cut=0):
    """The largest squared length of a line that reads a norm's x, or a share of it, less so many bits."""
    return (
        bound**2
        // (((2 * norm["target"] >> norm["shift"]) + 2 * (isqrt(width) + 1) >> cut) + isqrt(width) // 2 + 2) ** 2
    )


def shorten_columns(w, longest):
    """Halves a column of o or down until it is no longer than this."""
    columns = w.swapaxes(-1, -2).copy()
    while (long := (columns.astype(np.int64) ** 2).sum(-1) > longest**2).any():
        columns[long] = np.trunc(columns[long] / 2)
    return columns.swapaxes(-1, -2)


def narrow_cut(code):
    return code.bits + 4 - NARROW_INPUT


def stream_code(settings):
    return CODES[settings.get("code", "TWO")]


def inner_code(layer):
    return CODES[layer["inner"].get("code", "THREE")]


def plane_names(fields):
    return ["one"] + [f"{field}{i}" for field, n in fields.items() for i in range(n)]


def place_curve(curve, least, most):
    """The fields of a curve whose argument lies in least..most, and its gates and forms as lists: the constant, then
    a coefficient for each (earlier) plane. Planes that this range doesn't need count as 0."""
    low, offset = curve["low"], curve["offset"]
    fields = {
        "low": low,
        "above": 1,
        "below": 1,
        "over": bits_for(max((most + offset >> low) - 1, 0)),
        "under": bits_for(max(-(least + offset >> low) - 1, 0)),
        "gates": len(curve["gates"]),
    }
    names = plane_names(fields)
    gates = [[gate.get(name, 0) for name in names[: names.index(f"gates{i}")]] for i, gate in enumerate(curve["gates"])]
    forms = [[form.get(name, 0) for name in names] for form in curve["forms"]]
    return {"fields": fields, "offset": offset, "gates": gates, "forms": forms}


def place_cells(curve, most):
    """A curve in cells (FUNCTION.md), for arguments from 0 to its window + 1 + most. It has units: each one's code and pinned planes."""
    cell, pins, n = curve["cell"], curve["pins"], len(curve["lengths"])
    if n > 12 or [*map(np.shape, curve["rule"])] != [(n,)] * (n + pins) or np.ndim(curve["lengths"]) != 1:
        raise ValueError("a code has at most 12 planes, and its rule a row on them for each plane and pin")
    units = [[code, pinned + i] for code, pinned, width in curve["cells"] for i in range(width)]
    bits = lambda x, n: np.asarray(x)[..., None] >> np.arange(n) & 1
    code, pinned = bits(range(1 << n), n), bits(range(1 << pins), pins)
    rule = (
        np.einsum("ia,ab,ib->i", code, curve["rule"][:n], code)[:, None]
        + code @ np.transpose(curve["rule"][n:]) @ pinned.T
    )
    kept = sorted(map(list, np.argwhere(rule[1:] == 0) + [1, 0]))
    if (
        rule.min() < 0
        or kept != sorted(units)
        or any(len(units) - bits(y, n) @ curve["lengths"] + x != i for i, (y, x) in enumerate(units))
    ):
        raise ValueError("the cells don't lay each argument in one way")
    fields = {"gap": max(bits_for(most), cell + pins), "code": n, "top": 1, "gates": len(curve["gates"])}
    names = plane_names(fields)
    gates = [[gate.get(name, 0) for name in names[: names.index(f"gates{i}")]] for i, gate in enumerate(curve["gates"])]
    forms = [[form.get(name, 0) for name in names] for form in curve["forms"]]
    return {key: curve[key] for key in ("cell", "pins", "lengths", "rule")} | {
        "fields": fields,
        "units": units,
        "gates": gates,
        "forms": forms,
    }


def cell_numbers(curve, x):
    cell, units, x = curve["cell"], np.array(curve["units"] + [[0, 0]]), x - 1
    unit = np.clip(x >> cell, 0, len(units) - 1)
    near = unit < len(units) - 1
    gap = np.where(near, x % (1 << cell) + (units[unit, 1] << cell), x - (len(units) - 1 << cell))
    return gap, units[unit, 0], 1 * (x < 0)


def stretched(curve, low):
    """The same curve for a finer argument, whose window has so many bits."""

    def moved(form):
        return {f"low{int(name[3:]) + more}" if name.startswith("low") else name: c for name, c in form.items()}

    more = low - curve["low"]
    return {"low": low, "offset": max(curve["offset"] << max(more, 0), -1)} | {
        key: list(map(moved, curve[key])) for key in ("gates", "forms")
    }


def curve_planes(curve, x):
    """The planes of a placed curve at the arguments x."""
    fields = curve["fields"]
    if "units" in curve:
        values = cell_numbers(curve, x)
    else:
        window = (x := x + curve["offset"]) >> fields["low"]
        values = x, 1 * (window > 0), 1 * (window < 0), np.maximum(window - 1, 0), np.maximum(-window - 1, 0)
    planes = [(value >> i & 1).astype(np.uint8) for value, n in zip(values, fields.values()) for i in range(n)]
    for gate in curve["gates"]:
        plane = curve_value(gate, planes) >> 1
        assert not (plane >> 1).any(), "a gate's form leaves 0..3"
        planes.append(plane.astype(np.uint8))
    return planes


def curve_value(form, planes):
    total = np.zeros(planes[0].shape, np.int64) + form[0]
    for c, plane in zip(form[1:], planes):
        if np.any(c):
            total += np.int64(c) * plane
    return total


def curve_range(curve, ranges):
    """Bounds (least, most) on each form, over that form's range of arguments."""
    offset, (low, _, _, over, under, _) = curve["offset"], curve["fields"].values()
    read = lambda forms: {i for form in forms for i, c in enumerate(form[1:]) if c}
    free = min(read(curve["gates"]) | {low})  # No gate reads these planes.
    used = {i - low - 2 for i in read(curve["gates"] + curve["forms"])}
    far = max([0] + [i + 1 for i in range(over) if i in used] + [i + 1 for i in range(under) if over + i in used])
    limit = (1 << far) + 1 << low  # From here on the values repeat.
    if limit >= 2**61:
        raise ValueError("a curve reads too high a plane")

    def clipped(a, b):  # A range that passes a limit takes in the whole period before it.
        return max(min(a, 1 << low) if b > limit else a, -limit), min(max(b, -1) if a < -limit else b, limit)

    cells = [[x >> free for x in clipped(a + offset, b + offset)] for a, b in ranges]
    first = min(a for a, _ in cells)
    if max(b for _, b in cells) - first >> 18 or len(curve["gates"]) > 64:
        raise ValueError("a curve has too many cells or gates")
    planes = curve_planes(curve, (np.arange(first, max(b for _, b in cells) + 1) << free) - offset)
    bounds = []
    for form, (a, b) in zip(curve["forms"], cells):
        values = curve_value(form, [plane[a - first : b - first + 1] for plane in planes])
        bounds.append(
            (
                int(values.min()) + sum(min(c, 0) for c in form[1 : free + 1]),
                int(values.max()) + sum(max(c, 0) for c in form[1 : free + 1]),
            )
        )
    return bounds


def long_line(group):
    """half and base; then how much more negative gates' slopes are, and what the five planes under the cut add."""
    line = [*group["line"], *[0] * 6][:8]
    assert max(map(abs, [line[2], *line[4:]])) < 128 and (group["cut"] >= 5 or not any(line[2:]))
    return line


class Steps:
    """The size of an integer, as so many steps in each stage and what is left. A stage is (its bits, log2 of its step).
    Cell j begins at starts[j], and its row of planes is 1 and then the stages' bits."""

    def __init__(self, stages):
        self.weights, self.bits, starts, codes = [], [bits for bits, _ in stages], [0], [0]
        if max(self.bits) > 8 or sum(self.bits) > 32:
            raise ValueError("the stages have too many steps")
        for bits, step in stages:
            for _ in range(2**bits - 1):
                starts.append(starts[-1] + (1 << step))
                codes.append(codes[-1] + (1 << len(self.weights)))
            self.weights += [1 << step + i for i in range(bits)]
        self.starts, self.codes = np.array(starts), np.array(codes)
        self.planes = 2 * self.codes[:, None] + 1 >> np.arange(1 + len(self.weights)) & 1

    def cell(self, size):
        return np.searchsorted(self.starts, size, "right") - 1

    def fields(self, x):
        """A negative x has the bits of -1 - x, each turned over."""
        cell = self.cell(size := x ^ (negative := x >> 63))
        return {"left": size - self.starts[cell] ^ negative, "sign": negative, "steps": self.codes[cell] ^ negative}

    def forms(self, group, x):
        """a, b and v, where a b + v is the group's curve at x."""
        cell, sign = self.cell(size := x ^ x >> 63), 1 | x >> 63
        whole, (half, base, odd, *fine), (lag, slope, lift) = (
            size >> group["cut"],
            long_line(group),
            np.array([group[key] for key in BY_STEP]) @ self.planes.T,
        )
        under = sum(c * (x >> group["cut"] - 1 - i & 1) for i, c in enumerate(fine) if c)
        return (
            sign * (whole - lag[cell]),
            sign * slope[cell] - odd * (x < 0),
            sign * (half * whole + lift[cell]) + base + under,
        )

    def coefs(self, group, reach, left):
        """Those of a, b and v, for x up to this reach: the constant, then one for each plane of the three fields."""
        assert GATE_SCALES % group["gate"] == 0 and 1 << group["cut"] <= self.weights[0]
        whole = np.array([(1 << i) * (1 << i <= reach) for i in range(left)] + [0] + self.weights) >> group["cut"]
        (half, base, odd, *fine), (lag, slope, lift) = long_line(group), np.pad(
            [group[key] for key in BY_STEP], [(0, 0), (left, 0)]
        )
        rows = np.array([whole - lag, slope, half * whole + lift])
        constants = rows[:, left] + [0, 0, base]
        rows[:, left] = -rows[:, left] - rows.sum(1) - [0, odd, 0]
        if any(fine):
            rows[2, group["cut"] - 5 : group["cut"]] = fine[::-1]
        return np.column_stack([constants, rows])

    def peaks(self, group, reach):
        """The largest sizes of a, b and a b + v. Each is linear within a cell."""
        ends = np.concatenate([self.starts, self.starts[1:] - 1, [reach]]).clip(0, reach)
        a, b, v = self.forms(group, np.concatenate([ends, ~ends]))
        return [int(abs(y).max()) for y in (a, b, abs(a.astype(object) * b + v) + sum(map(abs, group["line"][3:])))]

    def together(self, group, gate, up):
        """A bound on the total of |s u| over a group. With a spread, the entries off the diagonal of the Gram matrix of its gate
        lines, and of its up lines, have squares that add up to at most (spread / 16 x cap)^2. So its largest eigenvalue is at most
        (1 + spread / 16) cap, the squares of the sums add up to at most so many times the bound's, and Cauchy-Schwarz applies.
        """
        reach = gate * group["gate"]
        if "spread" not in group:
            return GROUP * self.peaks(group, reach)[2] * up
        ends = np.concatenate([self.starts, self.starts[1:] - 1, [reach]]).clip(0, reach)
        a, b, v = self.forms(group, np.concatenate([ends, ~ends]))
        slope = int(abs(b).max()) + abs(group["line"][0]) + 1  # of |s| in |x| / 2^cut, within any cell
        steep = 2 * abs(group["line"][0]) + 1
        rest = (
            max(int((abs(a * b + v) - steep * (np.tile(ends, 2) >> group["cut"])).max()), 0)
            + slope
            + steep
            + 2 * sum(map(abs, group["line"][3:]))
        )
        joint = isqrt((16 + group["spread"][0]) * (16 + group["spread"][1])) + 1
        return (steep * joint * reach * up >> group["cut"] + 4) + 1 + GROUP * rest * up


def head_squares(gram, times, scale, first=None):
    """For each head a matrix whose largest eigenvalue bounds the square length of its scaled sums. gram is that of
    its lines under the code's gauge, and times is sum^2 / cap, rounded up."""

    def outer(x):
        x = np.asarray(x).astype(object).reshape(-1, HEAD)
        return x[:, None] * x[..., None]

    return outer(np.tile(np.reshape(scale, (-1, HEAD // 2)), 2)) * (
        times * gram.astype(object) + (0 if first is None else outer(first))
    )


def keeps_reach(squares, reach):
    """For each head, whether its eigenvalues are under reach^2, less the room that the one-time proof needs."""

    def positive(m):
        values = np.linalg.eigvalsh(m.astype(float))
        if abs(values[0]) > 1e-9 * abs(values).max():
            return values[0] > 0
        minor = 1  # Too close for doubles, so go through the leading minors in integers.
        while len(m) and m[0, 0] > 0:
            m, minor = (m[0, 0] * m[1:, 1:] - m[1:, :1] * m[:1, 1:]) // minor, m[0, 0]
        return not len(m)

    return np.array(
        [positive((x * x - reach_room(reach)) * np.eye(HEAD, dtype=object) - m) for x, m in zip(reach, squares)]
    )


def unmultiplied(side):
    """The scales and reach of q or k without the heads' factors "times"."""
    if "times" not in side:
        return side
    scale, left = np.divmod(side["scale"], np.repeat(side["times"], HEAD // 2))
    assert not left.any(), "a scale isn't a multiple of its head's factor"
    return {"scale": scale.tolist(), "reach": [x // n for x, n in zip(side["reach"], side["times"])]}


def reach_room(reach):
    room = HEAD << bits_for(max(reach)) + 4
    assert room < min(reach) ** 2 and max(reach) < 1 << 40, "a reach is out of range"
    return room


def least_reach(squares):
    """With room for the roundings in the one-time proof."""
    top = np.linalg.eigvalsh(squares.astype(float))[:, -1]
    return (np.sqrt(top + 2**13 * (top.max() ** 0.5 + 2**13)).astype(int) + 1).tolist()


def rotary_table(rotary, positions):
    """Cosines and sines, each on (position, pair)."""
    from statement.turns import whole_turns

    return [*whole_turns(rotary["theta"], rotary["amplitude"], positions).copy()]


def weight_shapes(shape, layer, code=TWO):
    """A layer's files, and the dimensions of each. Every matrix has its inputs last."""
    width, keys = shape["width"], shape["key_heads"] * HEAD
    queries, usual = shape["queries"] * keys, shape["neurons" if layer["router"] else "dense"]
    neurons, own = (GROUP * len(layer["halves"][k]["groups"]) if layer.get("halves") else usual for k in (0, -1))
    wide, features = (width * c.features // c.inputs for c in (code, inner_code(layer)))
    half = {"gate": (neurons, features), "up": (neurons, features), "down": (width, neurons)}
    shapes = {
        "q": (queries, wide),
        "k": (keys, wide),
        "v": (keys, width if finer_v(layer) else wide),
        "first_k": (keys,),
        "first_v": (keys,),
        "o": (width, queries),
    } | half
    features = width if is_narrow(layer) else features
    if layer["router"]:
        half = {"gate": (own, features), "up": (own, features), "down": (width, own)}
        shapes |= {"router": (shape["experts"], width)} | {
            f"routed_{key}": (shape["experts"], *x) for key, x in half.items()
        }
    return shapes


def weight_bits(key, settings, layer):
    if key == "routed_down" and is_narrow(layer):
        return 8
    if key == "v" and finer_v(layer):
        return 11
    return (WEIGHT_BITS | settings.get("bits", {}) | layer.get("bits", {})).get(key.removeprefix("routed_"), 8)


def weight_digits(key, settings={}, layer={}):
    return (weight_bits(key, settings, layer) + 7) // 8


def fine_head(settings):
    """A head with weights of two digits reads no features, but the last norm itself, with one bit more."""
    return weight_digits("head", settings) > 1


def head_cap(norm, width, bound, ones=0):
    """The largest squared length of a fine head's line."""
    return bound**2 // (((norm["target"] >> norm["shift"] + 2) + isqrt(width) + 2) ** 2 + 32 * (2 * ones) ** 2)


def logit_bits(settings):
    return bits_for(2 * settings["logit"] + (32 << settings["unit"]))


def framed_head_cap(settings, ones):
    """Under this cap no logit comes within the noise of an unused token's."""
    most = min(settings["logit"], 2 ** (logit_bits(settings) - 1) - (33 << settings["unit"]))
    return head_cap(settings["layers"][-1]["outer"], settings["shape"]["width"], most, ones)


def save(path, x, digits):
    path.parent.mkdir(parents=True, exist_ok=True)
    with open(path, "wb") as file:
        for d in range(digits):
            x = x + 128 >> 8 if d else x
            x.astype(np.int8).tofile(file)
