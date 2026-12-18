# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The state-space mixer's cells and numbers (FUNCTION.md). Logarithms count octaves in units of 2^-LOG."""

from decimal import Context, Decimal, localcontext

from functions.exact.format import *
from functions.exact.gadgets import FRACTION, Sign, Store, dot, hot, states

CHANNELS, STATES, TAPS = 64, 128, 4
BUCKET, WINDOWS = 8, 3  # octaves
WHOLE = 14  # A row of B or C counts the least unit, from 2^GRID on, that leaves it under this power of two.
FLOORS = SILU_TOP - GRID - WHOLE + 2
LOG, OCTAVES = 20, 12102203  # the second is 2^23 / ln 2
LEAST, LOGS, POWERS = -40, 16, 13  # Pieces of t begin here, repeat by octaves from here, and are 1 to 2^12 wide.
RATE = 128  # A rate's logarithm is smaller in size.
FAINT, FULL = -30, 5  # the octaves of a decay
KEYS = 63  # the octaves of a key's weight, from LEAST
FAR = NORMED_TOP + 3  # No t reaches this power of two.
TWO = Decimal(2)


def fitted(f, start, width, degree):
    """The polynomial in [0, 1] through f at the Chebyshev points, in sixteenths of sixteenths. The lowest coefficient is first."""
    nodes = {1: [37, 219], 2: [17, 128, 239], 3: [10, 79, 177, 246]}[degree]
    xs, out = [Decimal(n) / 256 for n in nodes], [Decimal(0)] * (degree + 1)
    for x in xs:
        basis = [f(start + width * x)]
        for y in (y for y in xs if y != x):
            basis = [(a - y * b) / (x - y) for a, b in zip([0, *basis], [*basis, 0])]
        out = [a + b for a, b in zip(out, basis)]
    return out


class Curve:
    """Horner's rule on a piece's coefficients, in units of 2^-unit, at r / 2^places. Each step is rounded, reads as many of
    r's top bits as it needs, and lies in a field, raised so that it isn't negative. The last drops so many more bits.
    """

    def __init__(self, pieces, places, unit, drop=0):
        self.coefs = [*zip(*([int((c * 2**unit).to_integral_value()) for c in piece] for piece in pieces))][::-1]
        self.count, self.places, self.steps = len(pieces), places, []
        low = high = self.coefs[0]
        for c in self.coefs[1:]:
            read = min(places, max(map(abs, low + high)).bit_length() + 1)
            low, high = (tuple(a + pick(b, 0) for a, b in zip(c, x)) for pick, x in ((min, low), (max, high)))
            cut = drop * (c is self.coefs[-1])
            raised = max(-(min(low) >> cut), 0)
            self.steps.append((read, read + cut, raised, read + (max(high) + (raised + 1 << cut)).bit_length()))

    def fields(self, name):
        return {f"{name}{i}": step[3] for i, step in enumerate(self.steps)}

    def run(self, pick, top, lay):
        """pick gives the piece's entry of a list, top so many top bits of r, and lay(i, a, cut) field i's number a without its low bits."""
        q = pick(self.coefs[0])
        for i, (c, (read, cut, raised, _)) in enumerate(zip(self.coefs[1:], self.steps)):
            q = lay(i, q * top(read) + pick([(x << read) + (2 * raised + 1 << cut - 1) for x in c]), cut) - raised
        return q

    def about(self):
        return {"coefs": self.coefs, "places": self.places, "steps": self.steps}


def softly(t):
    return (1 + TWO**t).ln().ln() / TWO.ln()


def pieces_of_t():
    """(start / width, the power e of the width 2^e or None, coefficients). The first and last are the outer ones."""
    out, start = [(LEAST // 8, 3, [LEAST - 3, 0, 0, 0])], LEAST
    for end, e in (-16, 3), (-12, 2), (-6, 1), (8, 0), (LOGS, 1):
        out += [(at >> e, e, fitted(lambda t: softly(t) - e, at, 2**e, 3)) for at in range(start, end, 2**e)]
        start = end
    log = lambda t: (t * TWO.ln()).ln() / TWO.ln()
    return out + [(k, None, fitted(log, k, 1, 3)) for k in range(4, 8)] + [(8, POWERS - 1, [log(8), 0, 0, 0])]


def power_curve(sign, count, degree, *more):
    return Curve(
        [fitted(lambda x: TWO ** (sign * x), Decimal(i) / count, Decimal(1) / count, degree) for i in range(count)],
        LOG + 1 - count.bit_length(),
        *more,
    )


with localcontext(Context(prec=50)):
    BASES, WIDTHS, coefs = zip(*pieces_of_t())
    STEP = Curve([list(map(Decimal, c)) for c in coefs], 22, LOG)  # the step's logarithm, less e
    DECAY, UP, DOWN, QUERY = (
        power_curve(1, 8, 2, 18),
        power_curve(1, 16, 1, 17, 4),
        power_curve(-1, 16, 1, 18, 4),
        power_curve(-1, 16, 1, 16, 4),
    )
UP_GRID, DOWN_GRID, QUERY_GRID, DEPTH = -13, -14, -11 - BUCKET, 18 - FAINT  # A depth counts 2^-DEPTH.
JUMPS = (BUCKET + 2**FULL) // BUCKET


def fields(positions):
    """Of the tables with an entry for each token and head. A one-hot has no plane for its first state."""
    n = positions.bit_length()
    step = {"piece": STEP.count - 1, "power": POWERS - 1, "r": STEP.places} | STEP.fields("log") | {"key": KEYS - 1}
    key = {"key_piece": UP.count - 1, "key_r": UP.places} | UP.fields("up") | DOWN.fields("down")
    decay = {
        "octave": FULL - FAINT + 1,
        "below": 8,
        "above": 8,
        "piece": DECAY.count - 1,
        "r": DECAY.places,
    } | DECAY.fields("decay")
    depth = {
        "low": DEPTH - LOG,
        "depth_r": QUERY.places,
        "depth_piece": QUERY.count - 1,
        "depth": BUCKET - 1,
    } | QUERY.fields("query")
    return {
        "steps": step,
        "curves": key | decay,
        "state": depth | {"u": 1 - QUERY_GRID, "jump": JUMPS - 1} | {f"age{k}": n for k in range(WINDOWS)},
        "marks": {"high": 1, "low": 1},
        "floors": {"floor": FLOORS - 1},
        "counts": {"others": STATES.bit_length()},
    }


class Whole(Sign):
    """The nearest integer, for sums under 2^WHOLE in size. Cells are halves, and their number's two top bits are a one-hot."""

    fields, unit, line_unit, E1, E2 = {"side": 1, "half": 1, "low": WHOLE - 1, "top": 3}, -1, -1, [0] * 256, [0] * 256
    reach = -power(WHOLE), power(WHOLE)

    def read(self, t):
        top = states(t, t.top)
        floor = t.low + dot(top, [0, 1, -2, -1]) * 2 ** (WHOLE - 1)
        return dict(
            side=t.side, outer=0, line=2 * floor + t.half + t.side, size=floor + t.half, highest=top[1] + top[2]
        )

    def code(self, S):
        return divmod((S - self.reach[0]) // power(-2), 2**15)

    def numbers(self, key, n):
        n += (key << 15) - (4 << WHOLE)
        return dict(outer=0, line=n + 1 >> 1, size=n + 2 >> 2, highest=max(n, ~n) >> WHOLE + 1)

    def planes(self, key, n):
        n += (key << 15) - (4 << WHOLE)
        return {"side": n & 1, "half": n >> 1 & 1, "low": (n >> 2) % 2 ** (WHOLE - 1), "top": hot((n >> WHOLE + 1) % 4)}


CONV_GRID = NORMED_GRID + GRID
GATED_KEY = 26  # g is a multiple of 2^-29
PAIR_GRID = LEAST - BUCKET * (WINDOWS - 1)
SCAN_GRID = QUERY_GRID + PAIR_GRID + 3 * GRID
SCAN_TOP = 2 * (SILU_TOP + 1) + TOP + 7 + 13 + 16
SITES = {
    "gate": SITES["gate"],
    "scan_gate": Entry(GATE, CONV_GRID, NORMED_TOP + TOP + 3, 3),
    "scan_x": Entry(STORE, SILU_GRID + UP_GRID, SILU_TOP + 2, 2),
    "scan_whole": Entry(Whole(), SILU_GRID - GRID - FLOORS + 1, -2, 2),
    "scan_margin": Entry(SIGN, NORMED_GRID - 23, FAR + 1, 3),
    "scan_sums": Entry(SIGN, SCAN_GRID, SCAN_TOP, 3),
    "scan_gated": Entry(Store(GATED_KEY), SCAN_GRID + SILU_GRID, SCAN_TOP + SILU_TOP, 4),
}
SITES["scan_whole"].second = Entry(FRACTION, SITES["scan_whole"].grid, -1, 2)  # Schedules count phi in the sum's units.
assert SITES["scan_whole"].high == 0, "no rule keeps its B large"
WORDS = {}
CONFIG = {
    "scan": {
        "bucket": BUCKET,
        "windows": WINDOWS,
        "whole": WHOLE,
        "gated_key": GATED_KEY,
        "log": LOG,
        "octaves": OCTAVES,
        "least": LEAST,
        "faint": FAINT,
        "full": FULL,
        "far": FAR,
        "bases": BASES,
        "widths": [-1 if e is None else e for e in WIDTHS],
        "step": STEP.about(),
        "decay": DECAY.about(),
        "up": UP.about(),
        "down": DOWN.about(),
        "query": QUERY.about(),
    }
}
