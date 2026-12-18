# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A one-time proof that committed tables of angles equal a row of a public menu (FIXES.md)."""

from decimal import Decimal, localcontext
from functools import cache

import numpy as np

from plan.tensors import Axis, size
from statement.choices import bits, positive, signs

FINE, UNIT = 160, 52  # bits under the point while numbers are computed, and of a float's number
TAU = Decimal("6.28318530717958647692528676655900576839433879875021164194988918")
HEAD = 128
KEYS = {"none": "", "llama3": "factor low_frequency high_frequency original_context"}


def read(entry):
    """The base, and the scaling's kind and numbers."""
    scaling = {"kind": "none"} | entry.get("scaling", {})
    kind = scaling.pop("kind")
    assert entry.keys() <= {"base", "scaling"} and scaling.keys() == set(KEYS[kind].split())
    numbers = {key: positive(x) for key, x in (scaling | {"base": entry["base"]}).items()}
    assert numbers["base"] > 1 <= numbers.get("factor", 1) and numbers.get("high_frequency", 1) > numbers.get("low_frequency", 0)
    return numbers.pop("base"), kind, numbers


def frequencies(entry):
    base, kind, s = read(entry)
    with localcontext(prec=60):
        plain = [base ** (Decimal(-2 * i) / HEAD) for i in range(HEAD // 2)]
        slowed = [0] * len(plain)
        if kind == "llama3":
            slowed = [
                (s["high_frequency"] - f * s["original_context"] / TAU) / (s["high_frequency"] - s["low_frequency"])
                for f in plain
            ]
        return [
            int(f * (1 + min(max(x, 0), 1) * (1 / s.get("factor", Decimal(1)) - 1)) * 2**FINE)
            for f, x in zip(plain, slowed)
        ]


def plain(base):
    """Those of a head of 128 without scaling. A blank has the base 1."""
    return tuple(frequencies({"base": base})) if base > 1 else (1 << FINE,) * 64


def powers(z, n):
    """The first n powers of complex numbers, and the next."""
    (a, b), found = z, [(0 * z[0] + (1 << FINE), 0 * z[0])]
    for c, d in (found[-1] for _ in range(n)):
        found.append((a * c - b * d >> FINE, a * d + b * c >> FINE))
    return np.array(found[:-1]), found[-1]


@cache
def turned_by(angles, positions):
    """The cosines and sines of all positions, on (position, pair, cosine or sine)."""
    angles = np.array(angles, object)
    term, z = 0 * angles + (1 << FINE), [0, 0]
    for k in range(60):
        z[k % 2], term = z[k % 2] + (1 - (k & 2)) * term, (term * angles >> FINE) // (k + 1)
    within, step = powers(z, 32)
    (a, b), (c, d) = powers(step, positions // 32)[0].swapaxes(0, 1)[:, :, None], within.swapaxes(0, 1)
    return np.stack([a * c - b * d >> FINE, a * d + b * c >> FINE], -1).reshape(positions, len(angles), 2)


def angles_of(entry, pairs):
    own = frequencies(entry)
    assert len(own) <= pairs, "the frame's heads are too small for the menu"
    return (*own, *[0] * (pairs - len(own)))


def nearest(x, unit=UNIT, digits=16):
    """From units of 2^-FINE to the nearest multiple of 2^-unit with so many bits, in that unit."""
    shift = max(abs(x).bit_length() - digits, FINE - unit)
    whole, rest = divmod(abs(x) + (1 << shift - 1), 1 << shift)
    assert 1 << FINE - 100 < rest < (1 << shift) - (1 << FINE - 100), "a number lies at a tie"
    return (whole if x > 0 else -whole) << shift - FINE + unit


def rounded(x, *how):
    return np.array([nearest(v, *how) for v in np.ravel(x)], np.int64).reshape(np.shape(x))


def fine(x):
    return int(x * 2**FINE)


def whole(x):
    """The nearest integers."""
    x = np.asarray(x, object) + (1 << FINE - 1)
    rest = x % (1 << FINE) >> FINE - 100
    assert rest.min() > 0 and rest.max() < 2**100 - 1, "a number lies at a tie"
    return (x >> FINE).astype(np.int64)


@cache
def whole_turns(base, amplitude, positions):
    """RoPE in integers: cosines and sines, each on (position, pair)."""
    return np.moveaxis(whole(turned_by(plain(base), positions + -positions % 32)[:positions] * amplitude), -1, 0)


def whole_factors(slope, count, bits):
    """log_position in integers, by the step."""
    with localcontext(prec=60):
        return whole([fine((1 + positive(slope) * Decimal(1 + k).ln()) * 2**bits) for k in range(count)]).tolist()


class Menu:
    """A row has numbers for each side: a table on the word's axes, or if it is still a number for each position, which counts where 'even' is 1."""

    def __init__(self, F, on, rows, even):
        self.F, self.on, (span, pos, *others) = F, on, on
        self.row = Axis(f"menu{len(rows)}", -(-len(rows) // 8) * 8)  # So the cards share a choice. No rule reads the spare rows.
        self.live = F.public(self.row, np.arange(int(self.row.size)) < len(rows))
        self.sides, self.ends, ends, self.alone = [], [], [], len(rows) == 1 < rows[0][0].ndim
        pattern = np.broadcast_to(even, [int(a.size) for a in others]).ravel()
        for side in zip(*rows):
            tables, still = {}, np.zeros((int(self.row.size), int(size((span, pos)))), np.int64)
            for j, x in enumerate(side):
                if x.ndim > 1:
                    tables.setdefault(x.tobytes(), (x, np.zeros(len(still), int)))[1][j] = 1
                else:
                    still[j] = x
            pairs = [(F.public(self.row, uses), F.public(on, x.ravel().tolist())) for x, uses in tables.values()]
            if still.any():
                moves = (span, pos) if (still != still[:, :1]).any() else ()
                pairs.append(
                    (
                        F.public((self.row, moves), (still if moves else still[:, 0]).ravel().tolist()),
                        F.public(others[-1], even),
                    )
                )
            ends.append([x[-1].ravel() if x.ndim > 1 else x[-1] * pattern for x in side])
            last = np.pad(ends[-1], ((0, len(still) - len(side)), (0, 0)))
            self.sides.append(pairs)
            self.ends.append(F.public((self.row, others), last.ravel().tolist()))
        assert len(np.unique(np.hstack(ends), axis=0)) == len(rows), "two rows of the menu agree at the last position"

    def state(self, once, words, width):
        """The words are those of one row, and have at most 'width' bits. Returns the row's one-hot."""
        (span, pos, *others), apart = self.on, 0
        if self.alone:
            return [self.F.rule(w - x) for w, [(_, x)] in zip(words, self.sides, strict=True)]
        for w, end in zip(words, self.ends, strict=True):
            d = w.at({span: int(span.size) - 1, pos: 31}) - end
            apart -= (d * d).sum(others)
        hot = bits(once, self.live * signs(once, apart, 2 * width + 2 + int(size(others)).bit_length()))
        self.F.rule((self.live * hot).sum(self.row) - 1)
        for w, pairs in zip(words, self.sides):
            self.F.rule(w - sum((a * hot).sum(self.row) * x for a, x in pairs))
        return hot


def kinds(fixes, still=True):
    """Each row's entry of rotary and factor on late queries."""
    turning = [(x, None) for x in fixes["rotary"]]
    plain = [None] * fixes.get("plain", True) + fixes.get("query_factor", [])
    return [*turning[:1], *((None, x) for x in plain * still), *turning[1:]]


def floats(fixes, positions, pairs, octave, still=True):
    """The rows, as k's and q's numbers in units of 2^-UNIT, each under the numbers that name it. q's hold the scale: a score is q.k / octave octaves."""
    rows, one, places = {}, np.full(positions, 1 << UNIT), np.arange(positions)
    with localcontext(prec=60):
        scale = octave / Decimal(2).ln() / Decimal(HEAD).sqrt()
        for entry, x in kinds(fixes, still):
            if entry:
                base, kind, s = read(entry)
                table, numbers = turned_by(angles_of(entry, pairs), positions), [s.get(key, 0) for key in KEYS["llama3"].split()]
                name = 1 + 2 * bool(s), *decimals(base), HEAD, HEAD, *decimals(*numbers[:3], 0), int(numbers[3]), 0, HEAD, 1, 0, *[0] * 5
                rows[name] = rounded(table), rounded(table * fine(scale) >> FINE)
            elif x:
                slope, steps = positive(x["slope"]), (places + x["offset"]) // x["step"]
                own = rounded([fine(scale * (1 + slope * Decimal(1 + k).ln())) for k in range(steps[-1] + 1)])
                assert own[steps[0]] < own[-1] or not steps[-1], "a factor on late queries doesn't change"
                rows[*[0] * 15, HEAD, 1, 0, 1, *decimals(slope), x["step"], x["offset"]] = one, own[steps]
            else:
                rows[*[0] * 15, HEAD, 1, 0, *[0] * 5] = one, np.full(positions, nearest(fine(scale)))
    first = {}
    for name, row in rows.items():
        first.setdefault(tuple(x.tobytes() for x in row), name)
    assert "pins" not in fixes or len(first) == len(kinds(fixes, still)), "two rows of the menu are equal"
    assert sum(bool(name[0]) for name in first.values()) == len(fixes["rotary"]), "two entries turn alike"
    return {name: rows[name] for name in first.values()}


def decimals(*numbers):
    """Each as its digits and the places behind the point."""
    places = [max(-Decimal(x).normalize().as_tuple().exponent, 0) for x in numbers]
    return [y for x, n in zip(numbers, places) for y in (int(Decimal(x).scaleb(n)), n)]


def named(fixes, positions, pairs, octave, still=True):
    """The menu's words in a line-up."""
    numbers = sum(floats(fixes, positions, pairs, octave, still), ())
    return ["turns", len(numbers), *numbers]


def of_floats(F, fixes, on, octave, most=4, still=True):
    """For totals of pieces on (span, place, pairs, cosine or sine). q's numbers stay under 'most'."""
    rows = [*floats(fixes, int(size(on[:2])), int(size(on[2:-1])), octave, still).values()]
    assert all(abs(q).max() < most << UNIT for _, q in rows), "q's table is too large"
    menu = Menu(F, on, rows, (1, 0))
    return lambda once, k, q: menu.state(once, [k, q], UNIT + 2)


def on_menu(fixes, k, q, octave):
    """For a converter: the rows on (position, pair, cosine or sine), and the number of the one at these numbers, or None."""
    rows = [[(x if x.ndim > 1 else x[:, None, None] * np.eye(2)[0] + 0 * k) / 2**UNIT for x in row] for row in floats(fixes, *k.shape[:2], octave).values()]
    return rows, next((j for j, row in enumerate(rows) if all(abs(a - b).max() < 2**-14 for a, b in zip(row, (k, q)))), None)
