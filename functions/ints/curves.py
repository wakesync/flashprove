# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Fits the forms of exp, SiLU and the sigmoid. The gates of exp and the sigmoid are in curves.json. See FUNCTION.md."""

import functools
import json
from pathlib import Path

import numpy as np

from functions.ints.settings import curve_planes, holds, place_curve, plane_names, stretched

FILE = Path(__file__).with_name("curves.json")
SIGMOIDS = json.loads(FILE.with_name("sigmoids.json").read_text())  # as sigmoid_curve fits them with 28 and 48 gates


def sigmoid(x):
    return (1 + np.tanh(x / 2)) / 2


def steps(low, bits):
    """Gates that compare the argument with each multiple j of 2^(low - bits): their names by j, and their forms."""
    marks, gates = {1 << bits: "above0"}, []
    for b in reversed(range(bits)):
        for j in range(1 << b, 1 << bits, 2 << b):
            start = {marks[j - (1 << b)]: 1} if j > 1 << b else {"one": 1, "below0": -1}
            marks[j] = f"gates{len(gates)}"
            gates.append(start | {marks[j + (1 << b)]: 1, f"low{low - bits + b}": 1})
    return marks, gates


# A problem is a function of x, in windows, and the density under which its square error counts. The argument 0 lies
# at x = zero. Forms read the top form_bits bits of a window.


class Exp:
    """Within one of its eight steps."""

    form_bits, zero = 8, 0

    def __init__(self, octaves=2.1):
        self.octaves = octaves

    def value(self, x):
        return 2 ** (-self.octaves * x)

    def density(self, x):
        return 1.6 * self.value(x) ** -1.3


class Sigmoid:
    form_bits, zero = 12, 0.5

    def __init__(self, width=16):
        self.width = width

    def value(self, x):
        return sigmoid(self.width * (x - self.zero))

    def density(self, x):
        return 6 / (1 + (self.width * (x - self.zero) / 2) ** 2) ** 2 + 0.1


def exp_curve(units, gates=10):
    """An octave is so many units. The window should come to 16 or 17 octaves."""
    low = round(np.log2(16.5 * units))
    problem = Exp(2 ** (low - 3) / units)
    coarse = [round(min(holds(2), problem.value(-7)) * problem.value(j)) for j in range(8)] + [0]
    top = holds(3) // coarse[0] - 4  # curve_range isn't quite tight.
    marks, by_step = steps(low, 3)
    curve = known("exp", gates, problem, low - 3)
    fine = fit(problem, curve, 1 / (top - 1), (0, (1 << low - 3) - 1), (1, top))
    # The top key has all low bits set, and the flag below.
    last = place_curve(curve | {"forms": [fine]}, 0, 0)
    fine["below0"] = top - 1 - int(np.dot(last["forms"][0], [1, *np.ravel(curve_planes(last, np.array([-1])))]))

    def later(form):
        return {
            f"gates{int(name[5:]) + len(by_step)}" if name.startswith("gates") else name: c for name, c in form.items()
        }

    return {
        "low": low,
        "offset": -1,
        "gates": by_step + [later(gate) for gate in curve["gates"]],
        "forms": [{"one": coarse[0]} | {name: coarse[j] - coarse[j - 1] for j, name in marks.items()}, later(fine)],
    }


def sigmoid_curve(units, bits, gates=28):
    """A nat is so many units."""
    low = round(np.log2(16 * units))
    problem = Sigmoid(2**low / units)
    curve = known("sigmoid", gates, problem, low)
    return curve | {"forms": [fit(problem, curve, 2**-bits, (-3 << low - 1, (3 << low - 1) - 1), (0, 1 << bits))]}


def listed_sigmoid(word, low):
    return stretched(SIGMOIDS[word], low) | {"offset": 1 << low - 1}


def silu_bend(x):
    return np.tanh(x / 2)


def silu_forms(steps, unit, cut, half, length, reach, bend=silu_bend):
    """A group's forms. SiLU is x / 2 plus an even function, which (x - lag) x slope follows. unit is the real value
    of one of the argument, half the integer for a slope of 1/2, and length that of a usual gate line."""
    edges = np.append(steps.starts, steps.starts[-1] * 1.5 ** np.arange(1, 9))
    x = (edges[:-1, None] + np.diff(edges)[:, None] * [0.146, 0.5, 0.854]).ravel()
    root = (
        np.diff(edges).repeat(3) * np.where(x < reach, 1, 1e-3) / (9 + (x * unit / length) ** 2)
    ) ** 0.5  # Gates have heavy tails.
    planes, whole = steps.planes[steps.cell(x)], x / 2**cut - 0.5
    before, wanted, after = (half * y / 2**cut * bend(y * unit) for y in (x - 0.5, x, x + 0.5))
    slope = (after - before) * 2**cut

    def solve(A, b):
        return np.linalg.lstsq(A * root[:, None], b * root)[0]

    n, c = planes.shape[1], np.concatenate(
        [solve(planes, slope), solve(planes * slope[:, None], whole * slope - wanted), [0]]
    )
    for fixed in [0, 0, *range(len(c) + 1)]:  # Round the coefficients in turn, and let the later ones make up for it.
        c[:fixed] = c[:fixed].round()
        b, a = planes @ c[:n], whole - planes @ c[n:-1]
        c[fixed:] += solve(
            np.column_stack([planes * a[:, None], -planes * b[:, None], planes[:, 0]])[:, fixed:],
            wanted - a * b - c[-1],
        )

    # What is left over goes to the positive side, since in late layers most gates are far below 0.
    lift = solve(planes, half / 2 - np.tanh(x * unit / 2) * (wanted - a * b - c[-1]))
    c, lift = (
        y.round().astype(int).tolist() for y in (c, np.diff(lift.cumsum().round(), prepend=0).clip(-(2**10), 2**10))
    )
    return {"cut": cut, "line": [half, c[-1]], "lag": c[n:-1], "slope": c[:n], "lift": lift}


@functools.cache
def nets():
    return json.loads(FILE.read_text())


def known(name, count, problem, low):
    """The file numbers a window's bits from the top, as key0, key1, ..."""
    gates = [
        {f"low{low - 1 - int(plane[3:])}" if plane.startswith("key") else plane: c for plane, c in gate.items()}
        for gate in nets()[f"{name}/{count}"]["gates"]
    ]
    return {"low": low, "offset": round(problem.zero * 2**low), "gates": gates, "forms": []}


def fit(problem, curve, unit, arguments, values=(-np.inf, np.inf)):
    """An integer form in this unit that stays within these values."""
    offset, skip = curve["offset"], max(curve["low"] - problem.form_bits, 0)
    cells, placed = np.arange(arguments[0] + offset >> skip, (arguments[1] + offset >> skip) + 1), place_curve(
        curve, *arguments
    )
    planes = dict(zip(plane_names(placed["fields"]), [1 + 0 * cells, *curve_planes(placed, (cells << skip) - offset)]))
    names, x = [name for name in planes if planes[name].any()], (cells + 0.5) / 2 ** (curve["low"] - skip)
    A, wanted, root = (
        np.array([planes[name] for name in names], float).T,
        (problem.value(x) / unit).clip(*values),
        problem.density(x) ** 0.5,
    )
    for _ in range(100):
        for form in nearest(A * root[:, None], wanted * root)[:10]:
            beyond = A @ form - (A @ form).clip(*values)
            if not beyond.any():
                return {name: int(c) for name, c in zip(names, form) if c}
        wanted, root = wanted - beyond / 2, root * (1 + (beyond != 0) / 2)
    raise ValueError("no form keeps within its values")


def nearest(A, b, beam=300):
    """Integer vectors c that make |A c - b| small, the best first."""
    n = A.shape[1]
    R = np.linalg.qr(np.column_stack([A, b]), "r")[:n]
    R, U, k = np.linalg.qr(np.vstack([R, 1e-10 * abs(R[0, 0]) * np.eye(n, n + 1)]), "r")[:n], np.eye(n), 1
    while k < n:  # Reduce the basis, after Lenstra, Lenstra and Lovasz.
        for j in reversed(range(k)):
            if c := round(R[j, k] / R[j, j]):
                R[:, k] -= c * R[:, j]
                U[:, k] -= c * U[:, j]
        x, y = R[k - 1 : k + 1, k]
        if x * x + y * y < 0.9 * R[k - 1, k - 1] ** 2:
            R[:, [k - 1, k]], U[:, [k - 1, k]] = R[:, [k, k - 1]], U[:, [k, k - 1]]
            R[k - 1 : k + 1] = np.array([[x, y], [-y, x]]) / np.hypot(x, y) @ R[k - 1 : k + 1]
            k = max(k - 2, 0)
        k += 1
    chosen, errors = np.zeros((1, n)), np.zeros(1)
    for j in reversed(range(n)):
        wanted = np.repeat((R[j, n] - chosen @ R[j, :n]) / R[j, j], 2)
        chosen = np.repeat(chosen, 2, 0)
        chosen[:, j] = np.floor(wanted) + np.arange(len(wanted)) % 2
        errors = np.repeat(errors, 2) + (R[j, j] * (chosen[:, j] - wanted)) ** 2
        best = errors.argsort()[:beam]
        chosen, errors = chosen[best], errors[best]
    return np.rint(chosen @ U.T)
