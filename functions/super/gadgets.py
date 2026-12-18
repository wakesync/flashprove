# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Ways to lay an integer in planes so that a non-linear function of it becomes a form, or a product of a few.

A gadget has fields: numbers of planes, or other gadgets. apply(t, ...) gets a table's part with these fields
(recipes.py), states its rules, says how it is filled and returns the result. Arguments lie in [-2^total, 2^total),
and stand for multiples of 2^-point.
"""

from dataclasses import dataclass, replace
from types import SimpleNamespace

import numpy as np

from functions.super.recipes import isqrt, listed, piece_of


def pick(markers, values):
    return sum(v * m for v, m in zip(values, markers, strict=True) if v)


def silence(t, markers, widths, bits):
    """An offset has no bits past the width of its piece."""
    for width in sorted(set(widths) - {max(widths)}):
        t.never(pick(markers, [w == width for w in widths]), sum(bits[width:]))


def straight(f, a, b):
    """The slope and the mean of the best line on [a, b]."""
    left, right = (f((a + b) / 2 + side * (b - a) / 12**0.5) for side in (-1, 1))
    return (right - left) * 3**0.5 / (b - a), (left + right) / 2


@dataclass
class Round:
    """The nearest integer to a / 2^cut, with all bits laid."""

    total: int
    cut: int

    @property
    def fields(self):
        return {"value": self.total + 1}

    def apply(self, t, a):
        t.hold("value", a + 2**self.total + 2**self.cut // 2)
        return t.value[self.cut :] - 2 ** (self.total - self.cut)


class Shift:
    """The same, with only the remainder laid. The quotient is stored and shown to be whole."""

    def __init__(self, cut):
        self.cut, self.fields = cut, {"rest": cut}

    def apply(self, t, name, a, bits, plus=0):
        plus += 2**self.cut // 2
        t.lay(lambda a: {"rest": a % 2**self.cut}, a + plus)
        quotient = t.store(name, (a + (plus - t.rest)) / 2**self.cut, bits)
        quotient.reach = 126 - self.cut if self.cut > 37 else None
        t.whole(quotient, bits)
        return quotient


class Divide:
    """floor(n / d)."""

    def __init__(self, quotient, divisor):
        self.fields = {"quotient": quotient, "rest": divisor, "room": divisor}

    def apply(self, t, n, d):
        t.lay(lambda n, d: {"quotient": n // d, "rest": n % d, "room": d - 1 - n % d}, n, d)
        divisor = t.rest + t.room + 1
        t.rule(divisor - d)
        t.rule(t.quotient * (divisor if t.table.hashed else d) + t.rest - n)
        return t.quotient


class Pieces:
    """An integer as the start of a piece plus an offset. The pieces lie between the edges, and their lengths are
    powers of two. The first has no marker. Returns the number, and pick(values): the value listed for its piece."""

    def __init__(self, edges):
        edges = list(edges)
        self.starts, self.widths = edges[:-1], [(b - a).bit_length() - 1 for a, b in zip(edges, edges[1:])]
        assert [a + 2**w for a, w in zip(self.starts, self.widths)] == edges[1:]
        self.fields = {"offset": max(self.widths), "marker": len(self.starts) - 1}

    def fill(self, a):
        piece = piece_of(self.starts, a)
        return {"offset": a - listed(self.starts, piece), "marker": 1 << piece >> 1}

    def apply(self, t, a=None):
        markers = t.planes("marker")
        if markers:
            t.bit(sum(markers))
        markers.insert(0, 1 - sum(markers))
        silence(t, markers, self.widths, t.planes("offset"))
        value = pick(markers, self.starts) + t.offset
        if a is not None:
            t.lay(self.fill, a)
            t.rule(value - a)
        return value, lambda values: pick(markers, values)


@dataclass
class Curve:
    """A function in straight pieces, in units of 2^-unit. Under the grid it reads 'closer' more bits, with shorter slopes."""

    total: int
    point: int
    unit: int
    pieces: int
    closer: int

    def fit(self, f, knots, grid, below, above=None):
        """Arguments are cut to 2^-grid. Beyond the knots the curve goes on with the given slopes."""
        far = 2 ** (self.total - self.point)
        lines = [(a, *straight(f, a, b), (a + b) / 2) for a, b in zip(knots, knots[1:])]
        lines.insert(0, (knots[0] - far, below, f(knots[0]), knots[0]))
        if above is not None:
            lines.append((knots[-1], above, f(knots[-1]), knots[-1]))
        edges = [
            round(a * 2**self.point) for a in [line[0] for line in lines] + [knots[-1] + far * (above is not None)]
        ]
        slopes = [round(line[1] * 2 ** (self.unit - grid)) for line in lines]
        constants = [
            round(value * 2**self.unit - slope * ((at - a) * 2**grid - 0.5 ** (self.closer + 1)))
            for slope, (a, _, value, at) in zip(slopes, lines)
        ]
        assert len(lines) == self.pieces
        self.cut, self.fields = self.point - grid, {"argument": Pieces(edges)}
        self.curve = {"starts": edges[:-1], "slopes": slopes, "constants": constants}

    def apply(self, t, a):
        _, pick = t.argument(a)
        value = pick(self.curve["slopes"]) * t.argument.offset[self.cut :] + pick(self.curve["constants"])
        if self.closer:
            value += (
                pick([slope >> self.closer for slope in self.curve["slopes"]])
                * t.argument.offset[self.cut - self.closer : self.cut]
            )
        return value


@dataclass
class Silu:
    """silu(u) = u / 2 + slope (u - zero), where u is the argument less 'cut' bits and slopes count 2^-slope. The pieces come in
    runs. A run has a marker, and bits that number its pieces; each such mark adds to the start, the slope and the zero.
    All three are odd in u, so every plane is stored XOR the sign, and plane - sign is a signed bit."""

    total: int
    cut: int
    slope: int
    marks: int
    shift: int
    held: int

    def fitted(self, one, runs):
        """u counts 1 / one, and silu(u) 2^(shift - slope) of that. The bits under u join u / 2. A run is the length of its pieces, then
        (slope, zero) for its marker and for each bit.
        The last piece is max(u, 0), and is 2^held long. A plane says that u is past it, where the curve is level."""
        self, start, marks, pieces = replace(self), 0, [], []
        self.one, held, self.runs = one, self.held, []
        for length, *lines in [*runs, (2 ** (self.total - self.cut), (2**self.slope // 2, 0))]:
            first = len(marks)
            marks += [(length << i >> 1 if i else start, 1 << first + i >> 1, *line) for i, line in enumerate(lines)]
            for odd in range(1, 2 ** len(lines), 2):
                pieces.append([*map(sum, zip(*(mark for i, mark in enumerate(marks[first:]) if odd >> i & 1)))])
            self.runs.append((first, len(marks), self.cut + length.bit_length() - 1))
            self.most, start = start + 2**held, pieces[-1][0] + length
        assert len(marks) == self.marks + 1  # The first marker isn't laid.
        self.by_mark, self.curve = (
            dict(zip(("starts", "codes", "slopes", "zeros"), map(list, zip(*rows)))) for rows in (marks, pieces)
        )
        self.fields = {"offset": self.total, "marks": self.marks, "sign": 1, "past": 1, "shift": Shift(self.shift)}
        self.unit, self.largest = (
            one.bit_length() - 1 + self.slope - self.shift,
            self.most + 1 << self.slope - self.shift,
        )
        return self

    def fill(self, a):
        sign, starts = a >> self.total, [start << self.cut for start in self.curve["starts"]]
        piece, past = piece_of(starts, a ^ sign), 1 * (a >> self.cut >= self.most)
        fields = {
            "offset": (a ^ sign) - listed(starts, piece) - (past << self.held + self.cut),
            "marks": listed(self.curve["codes"], piece),
            "sign": 0,
        }
        return {name: (x ^ sign) % 2 ** self.fields[name] for name, x in fields.items()} | {"past": past}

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
        u, half = start + sum(2**i * bit for i, bit in enumerate(offset[self.cut :][: self.held])), 2**self.slope // 2
        product = t.store("slope", slope, self.slope) * t.store("lever", u - zero, self.held + 1)
        under = sum((2**i + 1) // 2 * bit for i, bit in enumerate(offset[self.cut - self.slope : self.cut]))
        t.F.known(out := t.shift("silu", product, self.largest.bit_length(), plus=half * u + under), self.largest)
        return out


@dataclass
class Doubling:
    """2^a in units of 2^-cut, as two factors: one for the octave, and one of so many bits. The second is listed for each of
    2^coarse steps, and rises with slope 1 within a step. It is 0 under 2^low."""

    point: int
    low: int
    high: int
    held: int
    coarse: int
    bits: int

    def __post_init__(self):
        self.cut, self.fine, self.read = self.bits - self.low, self.point - self.coarse, self.bits - self.coarse
        self.steps = [
            round(2 ** (self.bits + (j + 0.5) / 2**self.coarse) - (2**self.read - 1) / 2) for j in range(2**self.coarse)
        ]
        self.octaves = Pieces([self.low - 64, *range(self.low, self.high + 1)] + [self.high + 64] * self.held)
        self.fields = {"fine": self.fine, "step": Pieces(range(2**self.coarse + 1)), "octave": self.octaves}

    def fill(self, a):
        return {"fine": a % 2**self.fine, "step": (a >> self.fine) % 2**self.coarse, "octave": a >> self.point}

    def value(self, a):
        fine, step, octave = self.fill(a).values()
        return (1 << piece_of(self.octaves.starts, octave) >> 1) * (
            listed(self.steps, step) + (fine >> self.fine - self.read)
        )

    def apply(self, t, a):
        (step, by_step), (octave, by_octave), starts = t.step(), t.octave(), self.octaves.starts
        argument, within = (
            t.fine + 2**self.fine * step + 2**self.point * octave,
            by_step(self.steps) + t.fine[-self.read :],
        )
        t.lay(self.fill, a)
        t.rule(argument - a)
        return SimpleNamespace(
            value=by_octave([2**i // 2 for i in range(len(starts))]) * within,
            within=within,
            argument=argument,
            octave=octave,
            by_octave=by_octave,
            by_step=by_step,
            under=lambda n: by_octave([s < n for s in starts]),
        )


class Lower(Doubling):
    """The same, but it goes eight octaves further down: four with a shorter second factor, and four with their means."""

    def __init__(self, plain):
        vars(self).update(vars(plain), plain=plain)
        self.octaves = Pieces([self.low - 72, *range(self.low - 8, self.high + 1)] + [self.high + 64] * self.held)
        self.fields, rest = self.fields | {"octave": self.octaves}, [0] * (len(self.octaves.starts) - 9)
        self.short = [step + 2**self.read // 2 + 8 >> 4 for step in self.steps]
        self.factors = [0] * 5 + [1, 2, 4, 8] + rest
        self.means = [0, *(round(2 ** (self.bits - k) / np.log(2)) for k in (8, 7, 6, 5)), 0, 0, 0, 0] + rest

    def value(self, a):
        _, step, octave = self.fill(a).values()
        piece = piece_of(self.octaves.starts, octave)
        return self.plain.value(a) + listed(self.factors, piece) * listed(self.short, step) + listed(self.means, piece)

    def apply(self, t, a):
        out = super().apply(t, a)
        out.value = out.by_octave([2**i >> 9 for i in range(len(self.means))]) * out.within
        out.value += out.by_octave(self.factors) * out.by_step(self.short) + out.by_octave(self.means)
        return out


@dataclass
class Clamp:
    """The nearest integer to a / 2^cut if it lies in [-2^bits, 2^bits). Beyond, its two highest bits stay at their limit."""

    total: int
    cut: int
    bits: int

    def __post_init__(self):
        self.low = self.cut + self.bits - 1
        self.fields = {"low": self.low, "box": Box(2, 2, self.total - self.low, 2)}

    def apply(self, t, a):
        a += 2**self.cut // 2
        t.lay(lambda a: {"low": a % 2**self.low, "box": a >> self.low}, a)
        t.rule(t.low + 2**self.low * (t.box.top - 2 + t.box()) - a)
        return t.low[self.cut :] + 2 ** (self.bits - 1) * (t.box.top - 2)


@dataclass
class Rectifier:
    """max(a, 0)^2 / 2^shift, by the tangent at the nearest of 2^coarse points under 2^top, which is read at 2^fine points.
    Past 2^top the last tangent is read."""

    total: int
    top: int
    coarse: int
    fine: int

    def __post_init__(self):
        self.low = self.top - self.coarse
        self.shift, self.far = 2 * self.low - self.fine + 1, 2 ** (self.total - self.low)
        self.fields = {"low": self.low, "plus": self.coarse, "minus": self.total - self.low} | (
            {"held": 1} if self.top < self.total else {}
        )

    def fill(self, a):
        point = a >> self.low
        plus = np.minimum(np.maximum(point, 0), 2**self.coarse - 1)
        return dict(zip(self.fields, (a % 2**self.low, plus, (plus - point) % self.far, 1 * (point > plus))))

    def apply(self, t, a):
        a += 2 ** (self.low - 1) + 2 ** (self.low - self.fine - 1)
        point, ones = t.plus - t.minus, sum(t.planes("plus"))
        if self.top < self.total:
            t.never(t.held, self.coarse - ones)
            point, ones = point + self.far * t.held, ones - self.coarse * t.held
        t.never(ones, sum(t.planes("minus")))
        t.lay(self.fill, a)
        t.rule(t.low + 2**self.low * point - a)
        return t.table.product(t.plus, 2 ** (self.fine - 1) * (t.plus - 1) + t.low[-self.fine :])


class Mirror(Rectifier):
    """The same with top = total, but only the point's size is laid. The point is what the low bits leave of a. The rule
    (size + point) (size - point) = 0 makes it the size or its negative, so it needs no sign and no range."""

    def __post_init__(self):
        super().__post_init__()
        self.fields = {"low": self.low, "size": self.coarse}

    def apply(self, t, a):
        a += 2 ** (self.low - 1) + 2 ** (self.low - self.fine - 1)
        t.lay(lambda a: {"low": a % 2**self.low, "size": abs(a >> self.low)}, a)
        gated = t.F.gate(t.table, self.low, a)
        plus = gated("plus", (a + (2**self.low * t.size - t.low)) / 2 ** (self.low + 1), t.size)
        minus = gated("minus", t.size - plus, t.size, negative=True)
        lever = gated(
            "lever", *(2 ** (self.fine - 1) * x + (t.low[-self.fine :] - 2 ** (self.fine - 1)) for x in (plus, t.size))
        )
        minus.beside, plus.eager = lever, True
        t.rule(plus * minus)
        t.F.in_field.add(t.table.rules[-1])  # A field has no divisors of zero, so plus is 0 or the size,
        t.F.compared.append((plus, 2**self.coarse))  # and neither case wraps.
        t.F.known(plus, 2**self.coarse)
        return plus * lever


@dataclass
class Cut:
    """Brings a row to a fixed rms. Its sums have 'size' bits, and the words of its epsilon count 2^point. The step is the least d with grain d^2
    over their mean square plus epsilon; the result is the sums times floor(2^top / d), over 2^shift. Later blocks read
    the step clamped under 2^(cap + 1)."""

    point: int
    size: int
    grain: int
    top: int
    shift: int
    cap: int

    def __post_init__(self):
        self.rms = self.grain**0.5 * 2 ** (self.top - self.shift)


@dataclass
class End:
    """A group of a Mamba block gets the length 2^bits root / 256. A head's multiplier is raised by 'plus', and its products lose 'cut' bits."""

    length_cut: int
    root: int
    bits: int
    cut: int
    plus: int


class Braid:
    """Five lines z of bytes stand for four finer ones: 4 z[t] + z[t - 1] + spare[t] z[4], where z[-1] is 0. Mostly z[4] gives
    each of them two more bits. Where one is large, it gives range instead."""

    def __init__(self, *spare):
        self.spare, self.matrix = spare, np.c_[4 * np.eye(4, dtype=int) + np.eye(4, k=-1, dtype=int), spare]


@dataclass
class Box:
    """Fits a + middle into a code of so many bits, by holding the highest ones in range and keeping the others. The code
    lies in a hashed table. These planes repeat its held bits, and have the excess that holding them took off. Its sign is the top bit's.
    """

    bits: int
    held: int
    excess: int
    middle: int

    def __post_init__(self):
        self.low, self.full, self.fields = (
            self.bits - self.held,
            2**self.held - 1,
            {"top": self.held, "excess": self.excess},
        )

    def fill(self, a):
        top = np.minimum(np.maximum(a + self.middle >> self.low, 0), self.full)
        return {
            "top": top,
            "excess": (a + self.middle >> self.low) - top + (2**self.excess - 1) * (1 - (top >> self.held - 1)),
        }

    def code(self, a):
        return (self.fill(a)["top"] << self.low) + (a + self.middle) % 2**self.low

    def apply(self, t, code=None):
        """Returns what was taken off."""
        *top, up = t.planes("top")
        t.never(sum(bit + up - 1 for bit in t.planes("excess")), sum(up - bit for bit in top))
        if code is not None:
            t.rule(t.top - code[self.low :])
        return 2**self.low * (t.excess - (2**self.excess - 1) * (1 - up))


class Code:
    """Bytes that are forms of an input's bits. Weighed by 'slope' they add up to the input, and they are nearly its multiples.
    So small lines of bytes can stand for fractions."""

    def __init__(self, slope, coefs, constant, rms):
        self.slope, self.coefs, self.constant, self.rms, self.bits = (
            np.array(slope),
            coefs,
            constant,
            rms,
            len(coefs[0]),
        )
        self.book = (np.arange(2**self.bits)[:, None] >> np.arange(self.bits) & 1) @ np.transpose(coefs) + constant
        self.inputs, self.args = self.book @ slope, {"coefs": coefs, "constant": constant}
        assert (self.inputs == np.arange(2**self.bits) - 2**self.bits // 2).all() and (
            self.book == self.book.astype(np.int8)
        ).all()

    def length(self, n):
        """Of the features of a cut row, at most. Rounding adds less than 1 to its rms."""
        a = np.linspace(1, 1.5, 501) / (self.slope @ self.slope)
        squares = a * (self.rms + 1) ** 2 + ((self.book**2).sum(1) - a[:, None] * self.inputs**2).max(1)
        return int((n * squares.min()) ** 0.5) + 1


class Step:
    """The step of a cut of n entries, at most 2^13, and the same under the cap."""

    def __init__(self, cut, n):
        room = cut.top + 14 + (cut.grain - 1).bit_length()
        self.cut, self.grain = cut, cut.grain * n
        self.most, self.fields = 2 ** (cut.cap + 1) - 1, {
            "step": cut.cap + 1,
            "excess": cut.top,
            "under": room,
            "over": room,
        }

    def fill(self, squares):
        d = isqrt(squares // self.grain) + 1
        return {
            "step": np.minimum(d, self.most),
            "excess": np.maximum(d - self.most, 0),
            "under": self.grain * d * d - 1 - squares,
            "over": squares - self.grain * (d - 1) ** 2,
        }

    def apply(self, t, squares):
        d = t.step + t.excess
        t.never(sum(t.planes("excess")), sum(1 - plane for plane in t.planes("step")))
        t.lay(self.fill, squares)
        t.rule(self.grain * (d * d) - 1 - t.under - squares)
        t.rule(t.under + t.over + 1 - self.grain * (2 * d - 1))
        return d, t.step


@dataclass
class Root:
    """The least r with (2^cut r)^2 > a."""

    bits: int
    cut: int

    def __post_init__(self):
        self.fields = {"less": self.bits, "over": 2 * self.cut + self.bits + 1, "under": self.bits + 1}

    def fill(self, a):
        r = isqrt(a) >> self.cut
        return {"less": r, "over": a - (r << self.cut) ** 2, "under": r * (r + 2) - (a >> 2 * self.cut)}

    def apply(self, t, a):
        t.lay(self.fill, a)
        t.rule(4**self.cut * (t.less * t.less) + t.over - a)
        t.rule(t.over[2 * self.cut :] + t.under - 2 * t.less)
        return t.less + 1


class Shorter:
    """The largest factor / 2^shift, of four in each octave, that brings a row with these squares under a length. Returns the
    octaves that it takes off, in units of 2^-unit, and the factor. With odd ones, rounding the row has little bias."""

    def __init__(self, length, shift, unit):
        self.factors = [odd << k for k in reversed(range(shift - 3)) for odd in (15, 13, 11, 9)]
        self.limits = [(length << shift) ** 2 // f**2 for f in self.factors]
        self.exponents = [round((shift - np.log2(f)) * 2**unit) for f in self.factors]
        self.floors, room = [0] + self.limits[:-1], self.limits[-1].bit_length()
        self.fields = {"choice": Pieces(range(len(self.factors) + 1)), "under": room, "over": room}

    def fill(self, squares):
        i = piece_of(self.floors, squares)
        return {"choice": i, "under": listed(self.limits, i) - 1 - squares, "over": squares - listed(self.floors, i)}

    def apply(self, t, squares):
        _, pick = t.choice()
        t.lay(self.fill, squares)
        t.rule(pick(self.floors) + t.over - squares)
        t.rule(t.under + t.over + 1 + pick(self.floors) - pick(self.limits))
        return pick(self.exponents), pick(self.factors)
