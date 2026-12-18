# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The planes of one entry (FUNCTION.md, section 2).

A kind of entry cuts the line into cells. A sum's *code* is a key under 256, and a number n of half cells that fits 16 bits.
The last bit of n is the *side*: 1 if the nearest boundary lies above the sum. With E = E1 E2, which depend on the key alone,

    boundary = 2^edge_unit edge E + 2^line_unit line        value = size rate E

read() states the entry rules and returns these as forms. code(), numbers() and planes() are what an honest prover does.
Sums and E1 are integers here, in units of 2^-POINT. A one-hot has no plane for its first state.
"""

import json
import pathlib
from bisect import bisect
from itertools import count, zip_longest
from types import SimpleNamespace

CURVES = json.loads(pathlib.Path(__file__).with_name("curves.json").read_text())
POINT = 1280
SLACK = 32  # The rule of a block holds each phi to within this of a half.


def power(e):
    return 1 << POINT + e


def dot(forms, coefs):
    return sum(f * c for f, c in zip(forms, coefs))


def number(bits):
    return sum(bit * 2**i for i, bit in enumerate(bits))


def bits(field):
    return [field[i] for i in range(len(field.coefs))]


def states(t, field):
    t.bit(sum(bits(field)))
    return [1 - sum(bits(field)), *bits(field)]


def under(t, a, b, bound, flag=0):
    """The flag says whether the states of two one-hots add up to less than the bound."""
    rows = [(x, dot(b, range(2 * (bound - i) - 1, 0, -2))) for i, x in enumerate(a[:bound])]
    t.never(flag, 2 * (dot(a, count()) + dot(b, count()) - bound) + 1, *(f for row in rows if row[0] != 0 for f in row))


def spelled(field):
    """The bits of a one-hot's state."""
    return [
        sum(plane for state, plane in enumerate(bits(field), 1) if state >> i & 1)
        for i in range(len(field.coefs).bit_length())
    ]


def hot(state):
    return 1 << state >> 1


class Sign:
    """The sum isn't negative. This one cell is *outer*: it has no end. Other cells are 2^unit 16^level wide."""

    fields, unit, edge_unit, line_unit, levels, E1, E2 = {}, 0, 0, 0, None, [0], [0]

    def read(self, t):
        return dict(side=0, outer=1)

    def hashed(self, t):
        return [plane for name in self.fields for plane in bits(getattr(t, name))]

    def code(self, S):
        assert S >= 0
        return 0, 0

    def numbers(self, key, n):
        return dict(outer=1)

    def planes(self, key, n):
        return {}


class Fraction(Sign):
    """The sum lies in [0, 1)."""

    fields = {"side": 1}

    def read(self, t):
        return dict(side=t.side, outer=0, line=t.side)

    def code(self, S):
        return 0, S // power(-1)

    def numbers(self, key, n):
        return dict(outer=0, line=n)

    def planes(self, key, n):
        return {"side": n}


class Store(Sign):
    """The nearest bf16 number. A cell is an integer of 9 to 12 bits, times 16^key. Its bits are parted where they lie into
    the eight that are kept, the half below them and the rest. These planes are laid XOR the sign, so that each, less the
    sign, is plus or minus its bit."""

    fields = {"sign": 1, "side": 1, "kept": 11, "half": 4, "rest": 3, "over": 2, "zeros": 2, "end": 6, "e1": 7, "e2": 7}
    unit, largest, levels = -134, 1020, list(range(64))
    E1, E2 = [power(key // 8 * 32 - 134) for key in range(64)], [16 ** (key % 8) for key in range(64)]

    def __init__(self, least=0):
        self.least = least  # Lower keys are barred, so the numbers end at this one's unit.

    def read(self, t):
        def bit(f):
            t.never(f, f - one)

        one, end, e1, e2 = 1 - 2 * t.sign, states(t, t.end), states(t, t.e1), states(t, t.e2)
        level = 8 * dot(e1, count()) + dot(e2, count())
        t.never(sum(end[1::2]), t.sign)
        t.never(sum(end[2::2]), 1 - t.sign)
        if self.least:
            t.never(e1[self.least // 8], sum(e2[: self.least % 8]), *[sum(e1[: self.least // 8])] * 2)
        t.never(sum(end[1:3]), level - self.least)
        t.bit(e1[7] + e2[7] - 2 * sum(end[3:]))
        small, top, huge = (end[i] - end[i + 1] for i in (1, 3, 5))
        kept, half, rest, over, zeros = (
            [plane - t.sign for plane in bits(field)] for field in (t.kept, t.half, t.rest, t.over, t.zeros)
        )
        kept, over = [0, *kept], [one - huge, *over, kept[-1], 0]  # over[f]: the size has more than 8 + f bits
        for f in 2, 1:
            bit(2 * over[f] - over[f + 1] - kept[8 + f])
        bit(2 * (one - small - huge) - over[1] - kept[8])
        t.never(top, over[2])
        for f in range(4):
            t.never(half[f], one - over[f] + over[f + 1])
        for f in range(1, 4):
            t.never(rest[f - 1], one - over[f])
            t.never(kept[f], over[f])
        bit(
            8 * one - sum(kept[2:9]) - over[1] - small - top - huge - 2 * number(zeros)
        )  # The top level ends at the largest.
        t.never(huge, sum(kept) + t.side - t.sign)
        whole = number(kept) + self.largest * huge
        return dict(
            side=t.side,
            outer=sum(end[5:]),
            level=level,
            E1=dot(e1, self.E1[::8]),
            E2=dot(e2, self.E2),
            edge=whole + number(half) + number(rest) - t.sign + t.side,
            size=whole + 2 * number(half),
        )

    def hashed(self, t):
        """The bits that a binary root takes of it. They fix the other planes."""
        parts = zip_longest([t.sign, *bits(t.kept)], bits(t.half), bits(t.rest), fillvalue=t.sign)
        return [t.side, *(sum(planes) - 2 * t.sign for planes in parts), t.sign, *spelled(t.e2), *spelled(t.e1)]

    def code(self, S):
        n, most = S >> POINT + self.unit - 1, 2 * self.largest << 252
        n = max(~most, min(n, most))
        key = max(max(n, ~n).bit_length() - 10, 4 * self.least) // 4
        return key, n >> 4 * key

    def numbers(self, key, n):
        half = 1 << (max(n, ~n) >> 10).bit_length()
        return dict(
            outer=key == 63 and max(n, ~n) == 2 * self.largest, edge=n + 1 >> 1, size=(n >> 1) + half & -2 * half
        )

    def planes(self, key, n):
        sign, size = n < 0, max(n, ~n) >> 1
        end = 1 if size < 256 else 0 if key < 63 else 3 if size < self.largest else 5
        size *= end < 5
        half = 1 << (size >> 9).bit_length()
        kept = size & -2 * half
        signed = {
            "kept": kept >> 1,
            "half": size & half,
            "rest": size & half - 1,
            "over": half - 1,
            "zeros": 8 - (kept & 0x1FC).bit_count() - (half > 1) - (end > 0) >> 1,
        }
        return {name: (x ^ -sign) % 2 ** self.fields[name] for name, x in signed.items()} | {
            "sign": sign,
            "side": n & 1,
            "end": hot(end and end + sign),
            "e1": hot(key // 8),
            "e2": hot(key % 8),
        }


class Exp(Sign):
    """2^-S for 0 <= S < 144, and then 0. The key is the octave. A masked entry has the value 0 and the boundary 0, with a key for
    each side. The size is a weighted sum of the eight bits of the cell and of ten majorities of earlier bits."""

    fields = {"side": 1, "cell": 8, "gates": len(CURVES["gates"]), "e1": 20, "e2": 7}
    unit, line_unit, dead = -8, -8, 144
    E1, E2 = [power(-19 - key // 8 * 8) * (key < 144) for key in range(161)], [128 >> key % 8 for key in range(161)]

    def read(self, t):
        e1, e2, x = states(t, t.e1), states(t, t.e2), [1, *bits(t.cell), *bits(t.gates)]
        t.never(sum(e1[18:]), t.cell + t.e2)
        t.never(sum(e1[18:20]), t.side)
        t.never(e1[20], 1 - t.side)
        for inputs, gate in zip(CURVES["gates"], x[9:]):
            t.bit(self.total(x, inputs) - 2 * gate)
        return dict(
            side=t.side,
            outer=sum(e1[18:]),
            E1=dot(e1, self.E1[::8]),
            E2=dot(e2, self.E2),
            size=dot(x, CURVES["weights"]),
            line=2048 * dot(e1[:19], count()) + 256 * dot(e2, count()) + t.cell + t.side - e1[20],
            highest=e1[0],
            masked=sum(e1[19:]),
        )

    def total(self, x, inputs):
        return sum(x[i] if i >= 0 else 1 - x[~i] for i in inputs)

    def wires(self, n):
        x = [1] + [n >> i & 1 for i in range(1, 9)]
        for inputs in CURVES["gates"]:
            x.append(self.total(x, inputs) // 2)
        return x

    def code(self, S, masked=False):
        return (152 + 8 * (S < 0), int(S < 0)) if masked else divmod(min(S // power(-9), 512 * self.dead), 512)

    def numbers(self, key, n):
        return dict(
            outer=key >= self.dead,
            size=dot(self.wires(n), CURVES["weights"]),
            line=(256 * key + (n + 1 >> 1)) * (key <= self.dead),
            highest=int(key < 8),
            masked=int(key > self.dead),
        )

    def planes(self, key, n):
        return {
            "side": n & 1,
            "cell": n >> 1,
            "gates": number(self.wires(n)[9:]),
            "e1": hot(key // 8),
            "e2": hot(key % 8),
        }


class Gate(Sign):
    """S sigmoid(S). Keys 0 to 31 are floats under 2^-8 in size, and 32 to 63 floats from 16 on, moved up by 2^-8. Keys 64 and 65
    are the outer cells. The others, in order, are straight pieces of the sigmoid, with cells of 2^-8, or of 2^-16 beside 0.
    Several such keys share a state of e1, and their state of e2 says how far they lie from its first and how much higher.
    """

    steps, pieces = (
        CURVES["steps"],
        CURVES["pieces"],
    )  # (quarters, factor); (start, width in quarters, repeats, root, slope, its exponent)
    fields = {
        "fine": 1,
        "coarse": 1,
        "low": 12,
        "sign": 1,
        "small": 1,
        "ones": 1,
        "tops": 1,
        "offset": 10,
        "e1": 9 + len(pieces),
        "e2": 7 + len(steps),
    }
    unit, edge_unit, line_unit = -144, 11, -8

    def __init__(self):
        def key(e1, e2, level, start, root, E1):
            return SimpleNamespace(e1=e1, e2=e2, level=level, start=start, root=root, E1=E1)

        quarters, self.factors = [q for q, _ in self.steps], [16**j for j in range(8)] + [
            factor for _, factor in self.steps
        ]
        self.keys = [key(k // 8, k % 8, k, 0, 512, power(k // 8 * 32 - 155)) for k in range(32)]
        self.keys += [key(4 + k // 8, k % 8, 35 + k, 0, 1024, power(k // 8 * 32 - 15)) for k in range(32)]
        self.keys += [key(8, 0, 63, 0, 1024, power(109)), key(9, 0, 63, 64 * self.pieces[0][0] - 2, 0, 0)]
        self.keys += [
            key(
                10 + i,
                8 + quarters.index(q),
                34 - 2 * (at in (-2, 0)),
                64 * (at + q) + (1 if at >= 0 else -1),
                root,
                slope * power(e - 23),
            )
            for i, (at, width, repeats, root, slope, e) in enumerate(self.pieces)
            for q in range(0, width * repeats, width)
        ]
        self.levels, self.starts, self.E1 = ([getattr(k, name) for k in self.keys] for name in ("level", "start", "E1"))
        self.E2 = [self.factors[k.e2] for k in self.keys]

    def read(self, t):
        def some(test):
            return dot(e1[10:], [int(test(*piece[:3])) for piece in self.pieces])

        def first(name):
            return dot(e1, [next(getattr(k, name) for k in self.keys if k.e1 == state) for state in range(len(e1))])

        e1, e2 = states(t, t.e1), states(t, t.e2)
        floats, huge, dead, straight, centre = (
            sum(e1[:8]),
            e1[8],
            e1[9],
            sum(e1[10:]),
            some(lambda at, *_: at in (-2, 0)),
        )
        t.never(e2[0], straight)
        t.never(sum(e2[1:8]), 1 - floats)
        for plane, (q, _) in zip(e2[8:], self.steps):
            t.never(plane, 1 - some(lambda _, width, repeats: q in range(0, width * repeats, width)))
        level = first("level") + dot(e2[:8], count())
        t.never(t.sign, 1 - sum(e1[:4]))
        t.never(t.small, level)
        t.never(t.ones, 1 - t.small)
        t.never(t.low[8:], 1 - floats)
        unequal = (
            t.sign + sum(bits(t.low)[8:]) - floats + t.small - 5 * t.ones
        )  # A float's five top bits are equal only if it is small.
        t.bit(unequal - 2 * t.tops)
        t.never(t.small, unequal)
        t.never(t.coarse, floats + centre + huge)
        t.never(1 - t.coarse, dead)
        t.never(t.fine + t.low[:8], 1 - floats - centre)
        for j, plane in enumerate(bits(t.offset)):
            t.never(plane, 1 - some(lambda _, width, repeats: 64 * width > 2**j))
        low, high = (
            t.low + 4096 * (huge - t.sign),
            first("start") + dot(e2[8:], [64 * q for q, _ in self.steps]) + t.offset,
        )
        return dict(
            side=t.fine + t.coarse,
            outer=huge + dead,
            level=level,
            E1=first("E1"),
            E2=dot(e2, self.factors),
            edge=low + t.fine,
            line=high + t.coarse + sum(e1[4:9]),
            rate=first("root") + t.offset[:9],
            size=512 * high + 2 * low + 256 * (straight - centre) + floats + centre - t.small + 2 * t.ones,
        )  # Small cells round toward 0.

    def hashed(self, t):
        """Floats have no offset, and the cells beside 0 have eight low bits and seven of it."""
        low, offset = [*bits(t.low), t.sign, 0, 0], bits(t.offset)
        return [
            t.fine + t.coarse,
            *(a + b for a, b in zip(low, offset[7:] + [0] * 5 + offset[:7])),
            *spelled(t.e2),
            *spelled(t.e1),
        ]

    def code(self, S):
        cell = S >> POINT - 8
        if cell in (-1, 0) or cell > 4096:
            first, n = (32, S - power(-8) >> POINT - 5) if cell > 0 else (0, S >> POINT + self.unit - 1)
            k = max(max(n, ~n).bit_length() - 10, 0) // 4
            return (first + k, n >> 4 * k) if k < 32 else (64, 8192)
        key = bisect(self.starts, cell, 66) - 1
        return key, 1 if key == 65 else S - self.starts[key] * power(-8) >> POINT + self.unit + 4 * self.levels[key] - 1

    def split(self, key, n):
        """Half cells of the fine and of the coarse kind."""
        return (n, 0) if key < 65 else (n & 511, n >> 9 << 1) if self.levels[key] == 32 else (0, n)

    def numbers(self, key, n):
        k, (fine, coarse) = self.keys[key], self.split(key, n)
        middle = 2 * (n < 0) if key in (64, 65) or key == 0 and -512 <= n < 512 else 256 if k.level == 34 else 1
        return dict(
            outer=key in (64, 65),
            edge=fine + 1 >> 1,
            line=k.start + (coarse + 1 >> 1) + (32 <= key < 65),
            size=512 * (k.start + (coarse >> 1)) + (fine & -2) + middle,
            rate=k.root + (coarse >> 1) % 512,
        )

    def planes(self, key, n):
        k, (fine, coarse), small = self.keys[key], self.split(key, n), key == 0 and -512 <= n < 512
        return {
            "fine": fine & 1,
            "coarse": coarse & 1,
            "low": fine >> 1 & 4095,
            "sign": n < 0,
            "small": small,
            "ones": small and n < 0,
            "tops": key < 64 and not small and (fine >> 9 & 31).bit_count() > 2,
            "offset": coarse >> 1,
            "e1": hot(k.e1),
            "e2": hot(k.e2),
        }


SIGN, FRACTION, STORE, EXP, GATE = Sign(), Fraction(), Store(), Exp(), Gate()


class Entry:
    """A cell, and the distance of the sum from its boundary. Sums are multiples of 2^grid, and under 2^top in size.

    With B = B1 B2 = 2^(first + 4 k), the distance times B is D + phi. The *level* k is the least at which D isn't in [-32, 32), or
    'last' for the distance 0. A cell that isn't outer needs k + its own level >= high, so that 512 / B is at most half its width.
    In a copy, a second entry holds phi to [0, 1). Its two planes 'short' equal the form of that name, which holds D to [-512, 512).
    Then each sum has just one setting.
    The GPU prover keeps D + phi in so many words.
    """

    def __init__(self, cell, grid, top, words):
        self.cell, self.grid, self.words, step = (
            cell,
            grid,
            words,
            1 if cell.levels or type(cell).numbers is Sign.numbers else 8,
        )
        self.high = -step * ((cell.unit - 1 - top) // (4 * step)) | 7 * (type(cell) is Store)
        self.first = 10 - cell.unit - 4 * self.high
        self.last = next(k for k in count(0, 8) if self.first + 4 * k + grid >= 10)
        self.rooms = [max(-87, min(k - self.high, 0)) for k in range(0, self.last + 1, 8)]
        self.fields = (
            cell.fields
            | {"d": 9, "k2": 7}
            | ({"room": 6 if isinstance(cell, Gate) else 2} if cell.levels else {})
            | {"k1": self.last // 8}
        )
        if cell is FRACTION:
            self.fields = {"short": 2} | self.fields
        else:
            self.second = Entry(FRACTION, grid + self.first, -1, words)
        self.width = sum(self.fields.values())
        assert -POINT - self.first <= grid <= cell.unit

    def read(self, t):
        cell, k1, k2 = self.cell.read(t), states(t, t.k1), states(t, t.k2)
        cell["side"] = self.negative(t, cell, k1[-1])
        t.never(k1[-1], cell["side"] + t.k2 + t.d)
        if type(self.cell) is Store:  # digit by digit, with a state far up for an outer cell
            upper, (e1, e2) = self.high // 8, ([1 - sum(bits(e)), *bits(e)] for e in (t.e1, t.e2))
            e1 = [*e1[:7], e1[7] - cell["outer"], *[0] * upper, cell["outer"]]
            under(t, e1, k1, upper)
            under(t, e1, k1, upper + 1, t.room[0])
            under(t, e2, k2, 7, t.room[1])
            t.never(t.room[0], t.room[1])
        elif isinstance(self.cell, Gate):
            t.bit(cell["level"] + 40 * cell["outer"] + dot(k1, self.rooms) + dot(k2, count()) - 2 * t.room)
        elif isinstance(self.cell, Exp):
            t.never(1 - cell["outer"], sum(k1[: self.high // 8]))
        return cell | dict(
            B1=dot(k1, map(power, count(self.first, 32))),
            B2=dot(k2, STORE.E2),
            short=sum(bits(t.d)[5:]) - cell["side"],
            D=t.d + SLACK * (1 - k1[-1]) - (512 + 2 * SLACK) * cell["side"],
            zero=k1[-1],
        )

    def negative(self, t, cell, zero):
        """Whether the distance is."""
        return cell["side"]

    def code(self, *given):
        return self.cell.code(*given)

    def hashed(self, t):
        return (
            self.cell.hashed(t)
            + [*bits(t.d), *spelled(t.k2), *spelled(t.k1)]
            + (bits(t.short) if self.cell is FRACTION else [])
        )

    def boundary(self, key, n):
        c, numbers = self.cell, self.cell.numbers(key, n)
        return (numbers.get("edge", 0) * c.E1[key] * c.E2[key] << c.edge_unit) + numbers.get("line", 0) * power(
            c.line_unit
        )

    def measure(self, distance):
        """k, D and phi."""
        k = (POINT + 9 - self.first - max(distance, ~distance).bit_length()) // 4 if distance else self.last
        scaled = distance << 4 * k + POINT + self.first >> POINT
        return k, scaled >> POINT, scaled & power(0) - 1

    def planes(self, key, n, k, D):
        """With 'short', which goes to the second entry."""
        c, d = self.cell, D and D - SLACK + (512 + 2 * SLACK) * (D < 0)
        room = (
            {"room": c.levels[key] + 40 * c.numbers(key, n)["outer"] + self.rooms[k // 8] + k % 8 >> 1}
            if isinstance(c, Gate)
            else {}
        )
        if type(c) is Store:
            room["room"] = (key // 8 + k // 8 <= self.high // 8 and not c.numbers(key, n)["outer"]) + 2 * (
                key % 8 + k % 8 < 7
            )
        return (
            c.planes(key, n)
            | room
            | {"d": d, "k2": hot(k % 8), "k1": hot(k // 8), "short": (d >> 5).bit_count() - (D < 0)}
        )
