# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The family wide in requests of several chunks (far.py). Every layer sees all earlier chunks, as far as its window allows.

q and k are turned once more, by their chunk's first position. A step is an eighth of the curve, and weighs a quarter.
Keys that lie a chunk's spans back or further count as the farthest distance within a chunk.
"""

import numpy as np

from functions.ints.joined import CHUNKS, WARMTH_BITS
from functions.ints.rules import curve_rules
from functions.ints.settings import HEAD, bits_for, curve_planes, curve_value
from functions.menu import angles
from functions.menu.angles import TURN, cut, shifted, times
from functions.menu.broad import ANGLES, Broad
from functions.menu.deal import chunks_of, piece_of
from functions.menu.far import Joining
from plan.function import axes
from plan.tensors import size


def chunk_turns(c, settings):
    """By name, cosines and sines on (table, place, parity and pair). 'ladder' has a span's turn squared again and again, up to a chunk's.
    'ahead' has that one's powers, and 'chunk' the same in 11 bits. Past the first chunk these count 1 less, so that none is too long."""
    spans = c["positions"] // 32
    assert spans & spans - 1 == 0
    tables = [*settings["angles"], *[[not c.get("fixed"), [0] * HEAD]] * ANGLES][:ANGLES]
    ladder = [np.array([angles.of_rates(n, rates, 32)["step"] for n, rates in tables], object).swapaxes(0, 1)]
    for _ in range(spans.bit_length() - 1):
        ladder.append(cut(times(ladder[-1], ladder[-1]), TURN))
    ahead = [(0 * ladder[0][0] + [[bool(n) << TURN] for n, _ in tables], 0 * ladder[0][0])]
    for _ in range(CHUNKS - 1):
        ahead.append(cut(times(ahead[-1], ladder[-1]), TURN))
    ladder, ahead = (np.array(x, object).transpose(1, 2, 0, 3) for x in (ladder[1:], ahead))
    chunk = cut(ahead * amplitudes()[:, None], TURN)
    return {name: np.array(x, np.int64) for name, x in dict(ladder=ladder, ahead=ahead, chunk=chunk).items()}


def amplitudes():
    return (1 << WARMTH_BITS) - (np.arange(CHUNKS) > 0)


def turn_words(m, name):
    """The model's words of this name."""
    c = m.menu.settings | {"positions": m.menu.longest}
    place = axes(rung=(c["positions"] // 32).bit_length() - 1) if name == "ladder" else axes(heat=CHUNKS)
    on = m.angles, place, m.H[-1], m.C
    limits = ((1 << WARMTH_BITS) - 1, WARMTH_BITS + 1) if name == "chunk" else (2 << TURN, TURN + 2)
    own = chunk_turns(c, (m.measured or m).settings)[name] if m.lives else (None, None)
    names = f"model/wide/{name}_cos", f"model/wide/{name}_sin"
    if m.is_open:
        return [m.menu.shown(name, m.F.public(on, x), on, limits) for name, x in zip(names, own)]
    return [m.menu.told(name, on, x, limits) for name, x in zip(names, own)]


def state(m):
    """For the one-time proof: the turns do not lengthen q and k, and leave the first chunk as it is. With fixed angles they follow from these."""
    F, once, (cos, sin) = m.F, m.once, turn_words(m, "chunk")
    heat = cos.axes[1]
    m.at_most(cos * cos + sin * sin, 4**WARMTH_BITS, 2 * WARMTH_BITS + 1)
    if not hasattr(m, "steps"):
        m.holds(cos.at({heat: 0}) - (1 << WARMTH_BITS))
        return m.holds(sin.at({heat: 0}))

    def floor(products, to):
        for x, y in zip(products, to):
            once.room((x + 2 ** (TURN - 1) - 2**TURN * y) * 2 ** (-TURN % 7), 2 ** (TURN + -TURN % 7) - 1)

    step, ladder, ahead = m.steps["step"], turn_words(m, "ladder"), turn_words(m, "ahead")
    rung = ladder[0].axes[1]
    floor(times(step, step), [x.at({rung: 0}) for x in ladder])
    if rung.size > 1:
        lower = [shifted(F, x, rung, 0) for x in ladder]
        floor(times(lower, lower), [shifted(F, x, rung, 1) for x in ladder])
    once.holds(ahead[0].at({heat: 0}) - m.steps["within"][0].at({m.pos: 0}))
    once.holds(ahead[1].at({heat: 0}))
    leap = [x.at({rung: rung.size - 1}) for x in ladder]
    floor(times([shifted(F, x, heat, 0) for x in ahead], leap), [shifted(F, x, heat, 1) for x in ahead])
    floor([F.public(heat, amplitudes()) * x for x in ahead], (cos, sin))


class ReachingBroad(Joining, Broad):
    def own_axes(self):
        super().own_axes()
        assert self.menu.settings["group"] == 1 and self.spans_apart.size == self.span.size, "all layers are far"
        (cos, sin), deal = map(self.menu.in_slot, self.tables_of_angles), self.deal
        ahead, aside = ((deal.number * x).sum(deal.heat) for x in turn_words(self, "chunk"))
        self.turned = cos * ahead - sin * aside, sin * ahead + cos * aside
        self.distances = [self.distance_in(piece) for piece in range(deal.pieces)]

    def distance_in(self, piece):
        """As Broad's, for the tiles of this piece."""
        F, deal, spans, cards = self.F, self.deal, self.span.size, self.F.card.size
        (row, fold), on = deal.tile, (self.spans_apart, self.keys_apart)
        asks, card, slot = piece_of(cards, deal.n, deal.parts, piece)
        chunk = chunks_of(cards, deal.n)
        keys = 2 * fold.size * (piece % deal.parts) + np.arange(2 * fold.size).reshape(2, 1, -1)
        apart = spans + np.arange(spans)[:, None] - keys
        close = F.public(F.card, 1 * (chunk[range(cards), asks] - chunk[card, slot] == 1))
        close *= F.public(tile := (deal.slot, row, fold), 1 * (apart < spans))
        listed = F.map(tile, on[0], apart.clip(max=spans - 1)) * F.map(
            (self.pos, self.key), on[1], 32 + np.subtract.outer(range(32), range(32))
        )
        return close * listed + (1 - close) * F.map((), on, size(on) - 1)

    def project(self, stream, w, layer):
        n, window, self.far = size(self.position), self.more["window"], self
        assert not n - 32 < window < self.deal.n * n, f"{self.name}: a window ends near a chunk's length or between chunks"
        self.numbers = {x: layer[x] | {"shift": layer[x]["shift"] + WARMTH_BITS} for x in "qk"}
        bounds = {
            x: own | {key: [y << WARMTH_BITS for y in own[key]] for key in own.keys() & {"scale", "reach"}}
            for x, own in self.numbers.items()
        }
        assert layer["rotary"]
        return super().project(stream, w, layer | bounds)

    def rotate(self, y):
        pick, still = self.picked
        cos, sin = ((pick * x).sum(self.angles) for x in self.turned)
        self.turn = cos + (1 << WARMTH_BITS) * still, sin
        return super().rotate(y)

    def scaled(self, name, turned, sums, scale, on):
        return super().scaled(name, turned, sums, self.numbers[name]["scale"], on)

    def curve(self, t, exp, bound, near):
        gap, (coarse, fine) = curve_rules(t, exp)
        window = 1 << exp["fields"]["low"]
        t.never(t.below, window - 1 - t.low)
        planes = curve_planes(exp, np.r_[0, 1 + window // 8 * np.arange(9)])
        levels = curve_value(exp["forms"][0], planes)[1:-1].tolist()
        assert levels == [levels[0] >> 2 * i for i in range(8)], "a step doesn't weigh a quarter"
        first = t.width - len(exp["gates"])
        past = next(i for i, x in enumerate(planes[first:]) if x.tolist() == [0, 0] + [1] * 8 and self.by_steps(exp, i))
        later = near and t.over[bits_for(2 * bound // window | 1)]
        return gap, coarse, fine, t.below, 1 - t.gates[past], later, levels

    @staticmethod
    def by_steps(exp, gate):
        """Whether it reads nothing within a step."""
        low, first = exp["fields"]["low"], sum(exp["fields"].values()) - len(exp["gates"])
        read = [i for i, c in enumerate(exp["gates"][gate][1:]) if c]
        return all(low - 3 <= i < low + 2 or i >= first and ReachingBroad.by_steps(exp, i - first) for i in read)

    def far_scores(self, piece, products, layer):
        near, self.distance = self.distance, self.distances[piece]
        scores, self.distance = self.scores(products, layer), near
        return scores

    def piece_args(self):
        return {key: self.more[key] for key in ("joined", "far", "key_heads")}
