# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""In a class with the setting fixed, each pair turns by one angle a position, and each layer of wide sees all, or a window of at least so many keys (FUNCTION.md)."""

from fractions import Fraction
from functools import cache

import numpy as np

from plan.tensors import Axis
from statement.turns import FINE, plain, turned_by

TURN, SPAN, LEAST = 46, 31, 9  # bits under the point of a turn and of a span's number; the least amplitude has so many
BITS = {"within": TURN + 2, "step": TURN + 2, "span": SPAN + 16}


def times(a, b):
    return a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0]


def cut(a, bits):
    return tuple(x + (1 << bits - 1) >> bits for x in a)


@cache
def stepped(amplitude, rates, positions):
    """By name, the words of a table as cosines and sines, each on (place, pair). Rates count 2^-FINE. The amplitude 0 gives zeros."""
    z = cut(turned_by(rates, 32)[1].T * bool(amplitude), FINE - TURN)
    return followed(z, 0 * z[0] + (bool(amplitude) << TURN), 0 * z[0] + (amplitude << SPAN), positions)


def followed(z, one, first, positions):
    """The same from the turns and the first entries."""
    within, spans = [(one, 0 * one)], [(first, 0 * first)]
    for _ in range(32):
        within.append(cut(times(within[-1], z), TURN))
    step = within.pop()
    for _ in range(positions // 32 - 1):
        spans.append(cut(times(spans[-1], step), TURN))
    within, spans = (np.array(x).swapaxes(0, 1) for x in (within, spans))
    table = np.array(cut(times(spans[:, :, None], within), TURN + SPAN)).reshape(2, positions, -1)
    return {
        name: np.array(x, np.int64) for name, x in dict(within=within, step=step, span=spans, table=table).items()
    }


def of_base(rotary, positions):
    if "turn" in rotary:
        z = np.array(rotary["turn"], object).reshape(-1, 2).T
        return followed(z, ((z * z).sum(0) > 0).astype(object) << TURN, np.array(rotary["first"], object), positions)
    return stepped(rotary["amplitude"], plain(rotary["theta"]), positions)


def of_rates(amplitude, rates, positions):
    return stepped(amplitude, tuple(int(Fraction(x) * 2**FINE) for x in rates), positions)


def words(m, tables, before, after):
    """Those that only the one-time proof reads. 'tables' is a list on the axes 'before', and pairs lie on 'after'."""
    places = {"within": (m.pos,), "step": (), "span": (m.menu.all_spans,)}
    return {
        name: [
            m.fitted(f"{name}_{part}", np.array([x[name][i] for x in tables]), (before, on, after))
            for i, part in enumerate(("cos", "sin"))
        ]
        for name, on in places.items()
    }


def shifted(F, a, axis, by):
    """On an axis that is one shorter."""
    fewer = Axis(f"{axis}_but_one", int(axis.size) - 1)
    return (F.map(fewer, axis, np.arange(int(fewer.size)) + by) * a).sum(axis)


def state(m):
    """Each table follows from its turn z and its amplitudes, since every room is a floor. A pair turns, or is 0."""
    F, once, (B, step, A), pos, span = m.F, m.once, m.steps.values(), m.pos, m.menu.all_spans
    b, z = B[0].at({pos: 0}), [x.at({pos: 1}) for x in B]

    def floor(a, c, to, bits):
        for x, y in zip(times(a, c), to):
            once.room((x + 2 ** (bits - 1) - 2**bits * y) * 2 ** (-bits % 7), 2 ** (bits + -bits % 7) - 1)

    for zero in b * (b - 2**TURN), B[1].at({pos: 0}), A[1].at({span: 0}):
        once.holds(zero)
    once.room(2 ** (TURN - SPAN - LEAST) * A[0].at({span: 0}) - b, 2**56 - 1)
    once.room(z[0] * z[0] + z[1] * z[1] - b * b + 2**48, 2**49 - 1)
    floor([shifted(F, x, pos, 0) for x in B], z, [shifted(F, x, pos, 1) for x in B], TURN)
    floor([x.at({pos: 31}) for x in B], z, step, TURN)
    floor([shifted(F, x, span, 0) for x in A], step, [shifted(F, x, span, 1) for x in A], TURN)
    floor(A, B, m.tables_of_angles, TURN + SPAN)


def loss(most, low):
    """What a key outside the window loses. No score passes 'most' with it, so it lies 2^(low + 1) under the top."""
    return (2 * most + (2 << low) + 2) // 3


def state_window(m, far, lost, least):
    """By distance the loss is 0 and then 'lost', and 0 for the nearest keys."""
    F, (d, e), u = m.F, far.axes, m.pos
    half = lambda first: (F.map(u, e, np.arange(32) + first) * far).sum(e)
    m.once.holds(far * (lost - far))
    m.once.holds(shifted(F, far, e, 0) * (lost - shifted(F, far, e, 1)))
    m.once.holds(shifted(F, half(0), d, 1) - shifted(F, half(32), d, 0))
    m.once.holds(far.at({d: (least - 1) // 32, e: 32 + (least - 1) % 32}))
