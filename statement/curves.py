# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether a converter's numbers follow SiLU, the sigmoid, exp and one epsilon (FIXES.md). No spec or key rests on it.

    python3 -m statement.curves SETTINGS [ROWS]

A nat is some whole number n of the argument's units, at least 64. All is computed in integers.
"""

import json
import sys
from decimal import Decimal
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path

import numpy as np

from functions.ints.settings import CARRY_BITS, CARRY_SHIFT, Steps, curve_planes, curve_value, inner_code, long_line, place_cells, place_curve, stream_code

ONE, FINE, LAST, LEAST = 1 << 20, 64, 24, 64  # the values' unit; points a nat; the nats that a table spans; the least n
WIDE, EVEN, ODD, SHAPE = 8, 40, 64, 36  # SiLU's bars are 1 over these.
NEAR = 1 << 14  # Its error is also within an eighth of the gate's sum plus this.
IN_STEP, IN_REACH = 4, 4096  # So many grains at least
POINTS = np.r_[17:48:2, 81:112:2]  # in 32nds of a nat


def falling():
    """e^(-k / FINE) in units of 2^-100."""
    step, term = 0, 1 << 100
    for k in range(1, 30):
        step, term = step + term, -term // (FINE * k)
    values = [1 << 100]
    for _ in range(FINE * LAST + 1):
        values.append(values[-1] * step >> 100)
    return values


EXP, FINER_EXP = (np.array([x >> shift for x in falling()]) for shift in (80, 70))
SIGMOID = np.array([(ONE << 100) // ((1 << 100) + x) for x in falling()])


def read(table, x, n):
    """The table at x / n, for x from 0 on."""
    i, rest = np.divmod(np.minimum(x, LAST * n) * FINE, n)
    return table[i] + (table[i + 1] - table[i]) * rest // n


def sigmoid(x, n):
    return np.where(x < 0, ONE - read(SIGMOID, abs(x), n), read(SIGMOID, abs(x), n))


def least(holds, low, high):
    """The least n up to high from which on it holds."""
    low, high = low + 0 * high, high + 0 * low
    while np.any(low < high):
        middle = (low + high) // 2
        yes = holds(middle)
        low, high = np.where(yes, low, np.minimum(middle + 1, high)), np.where(yes, middle, high)
    return high


def grain(curve, field):
    """The lowest plane that a curve reads, or None if it reads far ones."""
    names = {name for form in curve["gates"] + curve["forms"] for name, c in form.items() if c}
    if any(name.startswith(("over", "under")) for name in names):
        return None
    return min([int(name[len(field) :]) for name in names if name.startswith(field)], default=None)


def by_text(test):
    kept = cache(lambda text: bool(test(json.loads(text))))
    return lambda x: kept(json.dumps(x))


@by_text
def is_sigmoid(router):
    """The share over 2^bits is within 1/128 of the sigmoid, at every integer."""
    curve, bits = router["sigmoid"], router["bits"]
    low, skip = curve["low"], grain(curve, "low")
    if skip is None or not 0 < low - skip <= 16 or low > 36 or bits > 20 or abs(curve["offset"]) >> low:
        return False
    cell = np.arange(-1 << low - skip, 2 << low - skip)
    first, placed = (cell << skip) - curve["offset"], place_curve(curve, -3 << low, 3 << low)
    share, far, window = (
        curve_value(placed["forms"][0], curve_planes(placed, first)) << 20 - bits,
        1 << 50,
        cell >> low - skip,
    )
    first, last = np.where(window < 0, -far, first), np.where(
        window > 0, far, first + (1 << skip) - 1
    )  # Far windows repeat these.

    def misses(n):
        """Those that a larger n mends, and those that a smaller one does."""
        above, below = share - ONE // 128 > sigmoid(first, n), share + ONE // 128 < sigmoid(last, n)
        return (above & (first < 0) | below & (last > 0)).any(), (above | below).any()

    return not misses(least(lambda n: not misses(n)[0], LEAST, 1 << low))[1]


def exp_steps(curve, bits=16):
    """The first and last gap of each step and the product of its two forms, or None if the curve can't be read."""
    if cells := "cells" in curve:
        placed = place_cells(curve, 0)
        skip, window, past = grain(curve, "gap"), len(placed["units"]) << curve["cell"], 1 << placed["fields"]["gap"]
        if any(
            c and name[:3] == "gap" and past >> int(name[3:]) < 2
            for form in curve["gates"] + curve["forms"]
            for name, c in form.items()
        ):
            return None
    else:
        skip, window = grain(curve, "low"), (past := 1 << curve["low"])
        placed = place_curve(curve, 0, 2 * window)
    if (
        skip is None
        or window + past >> skip + 18
        or window >> 36
        or (skip > curve["cell"] if cells else curve["offset"] != -1 or window >> skip < 2)
    ):
        return None
    first = np.r_[0, 1 + (np.arange(window + past >> skip) << skip)]
    planes, last = curve_planes(placed, first), np.where(
        first > window, 1 << 50, first + ((first > 0) << skip) - (first > 0)
    )
    coarse, fine = (curve_value(form, planes) for form in placed["forms"])
    if abs(coarse).max() >> bits or abs(fine).max() >> 16 or coarse[0] * fine[0] <= 0:
        return None
    return first, last, coarse * fine, window


def under_exp(steps, n, bits=12, part=16):
    _, last, weight, _ = steps
    return (part * ONE * weight <= weight[0] * ((part + 1) * read(EXP, last, n) + (part * ONE >> bits))).all()


def near_exp(steps, n, bits=12, part=16):
    first, _, weight, _ = steps
    return (
        under_exp(steps, n, bits, part)
        and (part * ONE * weight >= weight[0] * ((part - 1) * read(EXP, first, n) - (part * ONE >> bits))).all()
    )


@by_text
def follows_exp(curve):
    return (steps := exp_steps(curve)) and near_exp(steps, least(lambda n: under_exp(steps, n), LEAST, steps[3]))


@by_text
def serves_long_rows(layer):
    """In the same unit it is also within e^-t / 3 + 2^-16, and o's multiplier stays large."""
    if not (steps := exp_steps(layer["exp"])):
        return False
    n = least(lambda n: under_exp(steps, n) and under_exp(steps, n, 16, 3), LEAST, steps[3])
    return near_exp(steps, n) and near_exp(steps, n, 16, 3) and layer["scale"] >= 18 * layer["keys"] * int(steps[2][0])


def faint_keys_count(steps, n):
    """The weight is at most twice exp, at least half of it down to 2^-15, and then at least 0 and exp - 65 / 2^22."""
    most, fewest = (read(FINER_EXP, x, n).astype(object) for x in steps[:2])
    top, weight = int(steps[2][0]), steps[2].astype(object)
    floor = np.where(most >= 1 << 15, most, 2 * np.maximum(most - (65 << 8), 0))
    return ((weight << 31 >= top * floor) & (weight << 29 <= top * fewest)).all()


@by_text
def joins_by_exp(layer):
    """Segments' weights fall by one ratio till they round to 0. It gives the nat, in which cells follow exp."""
    curve, join = layer["exp"], layer["join"]
    G = join.get("weights") or [1 << e for e in range(join["live"], -1, -1)]
    if "cells" not in curve or curve["cell"] < 6 or not follows_exp(curve) or G[0] < 2**22 or not 2 <= len(G) <= 64:
        return False
    q = Fraction(G[1], G[0])
    if not 1 <= 4 * q <= 3 or any(256 * abs(x - G[0] * q**e) > G[0] * q**e + 128 for e, x in enumerate([*G, 0])):
        return False
    first, last, *more = exp_steps(curve)
    steps, n = (first << 8, last << 8, *more), round(2 ** (curve["cell"] + 9) / (Decimal(G[0]) / G[1]).ln())
    return near_exp(steps, n, 11) and faint_keys_count(steps, n)


def is_exp(layer, keys=0):
    """A key's weight over the top's is within e^-t / 16 + 2^-12 of e^-t, at every gap t."""
    if "join" in layer and not joins_by_exp({key: layer[key] for key in ("exp", "join")}):
        return False
    if keys > 1024:
        return serves_long_rows({"exp": layer["exp"], "scale": min(layer["o"]["scale"]), "keys": keys})
    return follows_exp(layer["exp"])


def silu_errors(half, most):
    """For each group n, and its largest errors over their bars, in units of 1 / ONE. None if the numbers are too wide."""
    steps, groups = Steps(half["stages"]), half["groups"]
    column = lambda values: np.array(values)[:, None]
    cut, reach = column([g["cut"] for g in groups]), column(
        [g["gate"] * half.get("gate_sum", half.get("sum", most)) for g in groups]
    )
    line = np.array(list(map(long_line, groups)))
    (middle, base, odd), fine = (line[:, i : i + 1] for i in range(3)), line[:, 3:]
    lag, slope, lift = (np.array([g[key] for g in groups]) @ steps.planes.T for key in ("lag", "slope", "lift"))
    top, widest = 2 * middle - odd, 32 * reach // 112
    wide = [(reach, 30), (steps.starts, 30), (top, 10), (slope, 10), (lag, 20), (lift, 28), (base, 28), (1 << cut, 22)]
    if (
        top.min() <= 0
        or widest.min() < LEAST
        or 1 << cut.max() > steps.weights[0]
        or any(abs(x).max() >> bits for x, bits in wide)
    ):
        return None

    # On either side, s is rate x (size >> cut) + start + what the five planes under the cut add.
    rate, start = (
        np.array([middle + slope, slope + odd - middle]),
        np.array([lift - lag * slope, -lift - lag * (slope + odd)]) + base,
    )
    j = np.arange(32)
    under = fine @ (j >> np.c_[4:-1:-1] & 1)
    under = np.array([under, under[:, ::-1]])
    level = 2 * start + fine.sum(1, keepdims=True) - rate << cut - 1  # with the stairs evened out
    at = lambda table, index: np.take_along_axis(table, np.broadcast_to(index, (2, *index.shape)), -1)

    def misses(size, n, s):
        x = np.array([size, ~size])
        return (s - (top * x * sigmoid(x, n) >> 20) << 8) // top

    def means(n):
        size = POINTS * n // 32
        cell = steps.cell(size)
        up, down = misses(size, n, at(rate, cell) * size + at(level, cell))
        return [
            [(y.sum(-1, keepdims=True) // y.shape[-1] << 11) // n for y in np.split(x.clip(-n << 9, n << 9), 2, -1)]
            for x in (up + down, up - down)
        ]

    n = least(lambda n: sum(means(n)[0]) >= 0, LEAST, widest)
    even, odd = means(n)

    # Between these points s is a line but for its stairs, and SiLU is within 1/200 of one, and within 1/64 of the argument.
    size = np.minimum(
        np.hstack(
            [steps.starts + 0 * n, steps.starts[1:] - 1 + 0 * n, np.arange(65) * n // 4, n >> np.arange(3, 31), reach]
        ),
        reach,
    )
    cell, stairs = steps.cell(size), 32 * under[:, :, None] - rate[..., None] * j
    ends = [at(x, cell) << cut >> 5 for x in (stairs.min(-1) - rate.clip(0), stairs.max(-1) - rate.clip(None, 0))]
    off = np.max([abs(misses(size, n, at(rate, cell) * size + (at(start, cell) << cut) + x)) for x in ends], (0, 1))
    worst, near = off.max(1, keepdims=True), (np.minimum(off, n << 9) << 15) // (
        size * 7 // 8 + NEAR * column([g["gate"] for g in groups])
    )
    # Each cell's slope is near SiLU's at its start, and jumps between cells are small.
    step, grain, first, width = steps.weights[0], 1 << cut, steps.starts, np.diff(steps.starts, prepend=0)
    share = sigmoid(first, n)
    due = share + (share * (ONE - share) >> 20) * np.minimum(first, LAST * n) // n >> 8
    bent = abs((rate << 12) - top * np.array([due, due - (1 << 12)])).max(0)
    jump = abs(np.diff(rate, prepend=rate[..., :1]) * first + np.diff(level, prepend=level[::-1, :, :1])).max(0)
    smooth = (
        (off <= 12 * size + 8 * step + 256 * grain).all(1, keepdims=True)
        & (
            (16 * n * bent <= (n + 8 * step) * top << 12) & (8 * jump <= (4 * grain + width) * top) | (first > reach)
        ).all(1, keepdims=True)
        & (IN_STEP * grain <= step)
        & (step <= width[1:].min())
        & (IN_REACH * grain <= reach)
        & (2 * step <= n)
    )
    return np.hstack(
        [
            n,
            near.max(1, keepdims=True),
            2 * ONE * ~smooth,
            WIDE * ((np.minimum(worst, n << 9) << 12) // n + ONE // 200),
            *(bar * abs(x) for bar, own in ((EVEN, even), (ODD, odd)) for x in own),
            SHAPE * abs(2 * even[0] - even[1] + odd[1] // 2),
        ]
    )


def is_standard(settings):
    """All norms have one epsilon in the stream's unit, to a 64th, and the stream goes on at its own size (FIXES.md, section 1)."""

    def fine(norm, code):
        usual, end = (norm["target"] >> norm["shift"]) ** 2, settings["shape"]["width"] << 2 * code.bits + 4  # as squares of a row
        return "extra" not in norm and end <= 256 * usual <= 16 * end and 64**2 * norm["eps"] <= norm["target"] ** 2

    def carried(norm):
        gain = norm["gain"]
        at_cap = gain * norm["target"] >> CARRY_SHIFT + CARRY_BITS  # the multiplier there
        return "carry" not in norm and gain >= 512 and gain * isqrt(norm["eps"]) >> CARRY_SHIFT > 0 and at_cap >= 32

    norm, (due, over) = settings["start"], (settings["start"]["eps"], 1)
    near = lambda eps: 64 * abs(eps * over - due) <= due
    good = fine(norm, stream_code(settings)) and carried(norm)
    for layer in settings["layers"]:
        due, over = due * (norm["gain"] * norm["target"]) ** 2, over << 2 * (CARRY_SHIFT - 1 + norm["shift"])
        good &= near(layer["inner"]["eps"]) and fine(layer["inner"], inner_code(layer)) and layer["keep"] > 0
        norm, due = layer["outer"], due * layer["keep"] ** 2
        good &= near(norm["eps"]) and fine(norm, stream_code(settings)) and carried(norm)
    return good


def is_silu(half, most):
    """'most' is the setting "sum". In each group, s over n times its last slope is within 1/8 of SiLU over the whole reach, which is at
    least 3.5 nats, and closer near 0. The error's means near 1 and near 3 nats are smaller, and so is a sum of them that neither unit moves.
    """
    errors = silu_errors(half, most)
    return errors is not None and bool(errors[:, 1:].max() <= ONE)


def report(settings, rows=1024):
    """What they don't follow."""
    for i, x in enumerate(settings["layers"]):
        yield from [f"layer {i}: softmax isn't near exp"] * (not is_exp(x, settings.get("chunk", rows)))
        yield from [f"layer {i}: gate isn't near the sigmoid"] * (bool(x["router"]) and not is_sigmoid(x["router"]))
        yield from [f"layer {i}: act isn't near SiLU"] * (not all(is_silu(half, settings["sum"]) for half in x["halves"]))
    yield from ["the norms don't have one epsilon, or the stream doesn't go on at its size"] * (not is_standard(settings))


if __name__ == "__main__":
    print(*report(json.loads(Path(sys.argv[1]).read_text()), *map(int, sys.argv[2:])), "That is all.", sep="\n")
