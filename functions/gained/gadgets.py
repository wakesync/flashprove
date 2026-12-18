# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Gadgets beside those of functions/super. See FUNCTION.md."""

import numpy as np

from functions.super import attention
from functions.super.format import FALL, FALL_READ
from functions.super.gadgets import Divide, Pieces, pick, silence
from functions.super.recipes import listed, piece_of


class Held:
    """min(a, 2^bits - 1), for a under 2^total."""

    def __init__(self, bits, total):
        self.most, self.fields = 2**bits - 1, {"value": bits, "excess": total}

    def apply(self, t, a):
        t.never(sum(t.planes("excess")), sum(1 - plane for plane in t.planes("value")))
        t.lay(lambda a: {"value": np.minimum(a, self.most), "excess": np.maximum(a - self.most, 0)}, a)
        t.rule(t.value + t.excess - a)
        return t.value


class Under:
    """1 if a < 2^bits, for a under 2^total."""

    def __init__(self, bits, total):
        self.fields = {"pieces": Pieces([0, 2**bits, 2**bits + 2**total])}

    def apply(self, t, a):
        return t.pieces(a)[1]([1, 0])


class Nearest(Divide):
    """The nearest integer to n / d."""

    def __init__(self, quotient, divisor):
        super().__init__(quotient, divisor + 1)

    def apply(self, t, n, d):
        return super().apply(t, 2 * n + d, 2 * d)


class Falling(attention.Falling):
    """With steps of 2^step, for gaps under 2^gap."""

    def __init__(self, gap, step):
        self.step, self.OUT = step, 1 + (len(FALL["coarse"]) << step)
        self.steps = Pieces([0, *range(1, self.OUT + 1, 2**step), self.OUT + 2**gap])
        self.fields = {"gap": self.steps, "gates": len(FALL["gates"]) - 1}  # The last gate is 0.
        self.gates, self.fine = FALL["gates"][:-1], FALL["fine"][:-1]

    def within(self, gap):
        gap = np.maximum(gap.astype(np.int64) - 1, 0)
        planes = [gap >> i & 1 for i in range(self.step - FALL_READ, self.step)]
        for gate in self.gates:
            planes.append(self.form(gate, planes) >> 1)
        return planes

    def apply(self, t):
        gap, pick = t.gap()
        planes = t.gap.planes("offset")[self.step - FALL_READ : self.step] + t.planes("gates")
        for coefs, gate in zip(self.gates, t.planes("gates")):
            t.bit(self.form(coefs, planes) - 2 * gate)
        at_top = pick([start == 0 for start in self.steps.starts])
        weight = t.store("coarse", pick(self.coarse), 15) * t.store(
            "fine", self.form(self.fine, planes) + pick(FALL["lifts"]), 7
        )
        return gap, at_top, t.store("weights", weight, 22)


class Lifted:
    """As Silu, but not rounded, and without the bits under u. A mark also adds a lift, which is odd in u."""

    def __init__(self, widths, runs):
        plain = widths.fitted(1, [(length, *(line[:2] for line in lines)) for length, *lines in runs])
        self.__dict__ |= plain.__dict__ | {
            "lifts": [line[2] for _, *lines in runs for line in lines] + [0],
            "fill": plain.fill,
        }
        codes = [
            2 * code | all(code >> first - 1 & 1 == 0 for first, _, _ in self.runs[1:]) for code in self.curve["codes"]
        ]
        self.curve = self.curve | {
            "lifts": [sum(x for i, x in enumerate(self.lifts) if code >> i & 1) for code in codes]
        }
        del self.fields["shift"]

    def apply(self, t, a):
        offset, marks = ([plane - t.sign for plane in t.planes(name)] for name in ("offset", "marks"))
        one, later = 1 - 2 * t.sign, sum(marks[first - 1] for first, _, _ in self.runs[1:])
        t.bit(t.sign + later)
        marks.insert(0, one - later)
        silence(t, [marks[first] for first, _, _ in self.runs], [width for _, _, width in self.runs], offset)
        for first, end, _ in self.runs:
            if end > first + 1:
                t.never(one - marks[first], sum(marks[first + 1 : end]))
        t.never(t.past, t.sign + 1 - t.planes("marks")[-1])
        t.never(1 - t.past - t.sign, sum(t.planes("offset")[self.cut + self.held :]))
        start, slope, zero = (pick(marks, self.by_mark[name]) for name in ("starts", "slopes", "zeros"))
        start, slope, zero = (
            start + 2**self.held * t.past,
            slope - 2**self.slope * t.past,
            zero + 2 * self.most * t.past,
        )
        t.lay(self.fill, a)
        t.rule(2**self.cut * start + sum(2**i * bit for i, bit in enumerate(offset)) - t.sign - a)
        u = start + sum(2**i * bit for i, bit in enumerate(offset[self.cut :][: self.held]))
        product = t.store("slope", slope, self.slope) * t.store("lever", u - zero, self.held + 1)
        out = t.store("silu", product + (2**self.slope // 2 * u + pick(marks, self.lifts)), self.largest.bit_length())
        t.F.known(out, self.largest)
        return out


class Bent:
    """A curve in straight pieces, slope (u - zero) + lift, where u is the argument less 'cut' bits. The pieces come in runs, as in
    Silu: a run is its pieces' length, then (slope, zero, lift) for its marker and for each bit that numbers them.
    The first begins at 'first'. Before it and after the last the curve is level. All is lowered by the value at 0."""

    def __init__(self, total, cut, first, runs, below, above):
        far, self.cut, start, marks, pieces, self.runs = 2 ** (total - cut), cut, first - 2 ** (total - cut), [], [], []
        self.read = max(run[0] for run in runs).bit_length() - 1
        for length, *lines in [(far, (0, 0, below)), *runs, (far, (0, 0, above))]:
            n = len(marks)
            marks += [(length << i >> 1 if i else start, 1 << n + i >> 1, *line) for i, line in enumerate(lines)]
            pieces += [
                [*map(sum, zip(*(mark for i, mark in enumerate(marks[n:]) if odd >> i & 1)))]
                for odd in range(1, 2 ** len(lines), 2)
            ]
            self.runs.append((n, len(marks), cut + length.bit_length() - 1))
            start = pieces[-1][0] + length
        *_, slope, zero, lift = max(piece for piece in pieces if piece[0] <= 0)
        for row in (marks := list(map(list, marks)), pieces)[1] + [marks[n] for n, _, _ in self.runs]:
            row[-1] -= lift - slope * zero
        keys = "starts", "codes", "slopes", "zeros", "lifts"
        self.by_mark, self.curve = (dict(zip(keys, map(list, zip(*rows)))) for rows in (marks, pieces))
        self.fields = {"offset": total, "marks": len(marks) - 1}

    def fill(self, a):
        starts = [start << self.cut for start in self.curve["starts"]]
        piece = piece_of(starts, a)
        return {"offset": a - listed(starts, piece), "marks": listed(self.curve["codes"], piece)}

    def apply(self, t, a):
        offset, marks = t.planes("offset"), t.planes("marks")
        t.bit(later := sum(marks[n - 1] for n, _, _ in self.runs[1:]))
        marks.insert(0, 1 - later)
        silence(t, [marks[n] for n, _, _ in self.runs], [width for _, _, width in self.runs], offset)
        for n, end, _ in self.runs:
            if end > n + 1:
                t.never(1 - marks[n], sum(marks[n + 1 : end]))
        start, slope, zero, lift = (pick(marks, self.by_mark[key]) for key in ("starts", "slopes", "zeros", "lifts"))
        t.lay(self.fill, a)
        t.rule(2**self.cut * start + t.offset - a)
        near = (
            pick(marks[1:-1], self.by_mark["starts"][1:-1]) + t.offset[self.cut : self.cut + self.read]
        )  # u, where the curve isn't level
        return t.store("slope", slope, 15) * t.store("lever", near - zero, 15) + lift
