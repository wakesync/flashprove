# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Super's Mamba block for requests of several slots. It goes by groups: a card has one group's heads at all tokens of the batch.

The axis "upper" takes the place of the groups, and names the card from which a slot's tokens come. So all tables keep their shapes.
The slots of all cards are numbered along the requests, and count as one text, in which the walk starts afresh with each request.
The sums of x, B and C, z and the step cross as stored copies, and so does o on its way back.
"""

from functools import partial

import numpy as np

from functions.menu.deal import chunks_of
from functions.super.format import DECAY, VERY_LONGEST, WEIGHT
from functions.super.gadgets import Lower
from functions.super.rules import Super
from functions.super.steps import walk
from plan.folds import substitute
from plan.function import axes
from plan.tensors import Axis, Virtual, size

OWN = "x_taps x_bias bc_taps bc_bias z_scale step_scale step_bias rate skip floor".split()


def counted(cards, chunks):
    """On (card, slot): the number of its chunk, counted through all requests."""
    return (np.arange(cards) // (chunks // 2) * chunks)[:, None] + chunks_of(cards, chunks)


def closer_by(settings):
    return {key: settings[key] for key in ("lower", "scan") if settings.get(key)}


def curves_of(closer):
    return {"decay": Lower(DECAY), "weight": Lower(WEIGHT)} if "lower" in closer else {}


class Own(Virtual):
    """The card's part of a list of weights. Calls get the whole list."""

    def load(self, program):
        return self.whole.load(program)


class Far:
    chunks, crossed, closer = 1, None, {}  # the last: the class's settings "lower" and "scan"

    def scan_axes(self):
        shapes = super().scan_axes()
        self.turned = self.chunks > 1 and self.by_groups()
        return shapes

    def by_groups(self):
        """What differs while the block runs."""
        F, n, span, pos, keyspan, key = self.F, self.chunks, self.span, self.pos, self.keyspan, self.key
        cards, slot, rows = F.card.size, Axis("slot", 2), 32 * span.size
        assert self.slot.size == 2 and self.group.size == cards <= 16 and span.size % self.span_digits[1].size == 0
        upper, keyupper, keyslot, chunk, self.other = axes(
            upper=cards, keyupper=cards, keyslot=2, chunk=2 * cards, other_card=cards
        )
        own, keys, K = (upper, slot), (keyupper, keyslot), counted(cards, n)
        group = Axis(str(self.group), cards)
        self.own_group, self.its_card, self.their_card = (
            F.map(a, b, range(cards)) for a, b in ((F.card, group), (group, self.other), (upper, self.other))
        )
        self.own_tokens = F.public((F.card, upper), np.eye(cards, dtype=int))  # A map can't lead to an axis with a mask.
        getattr(getattr(self, "menu", None), "roomy", {})[upper] = cards

        where, spans = np.argsort(K.ravel()), np.arange(span.size)
        here = F.public((upper, keyupper), np.eye(cards, dtype=int)) * F.public((slot, keyslot), np.eye(2, dtype=int))
        same = here * F.map(span, keyspan, spans)
        before = here * F.map(span, keyspan, (spans - 1).clip(0)) * F.public(span, 1 * (spans > 0))
        follows = F.public((own, keys), np.equal.outer(K - 1, K) * (K % n > 0)[..., None, None] * 1)
        before += follows * F.public(span, 1 * (spans == 0)) * F.public(keyspan, 1 * (spans == spans[-1]))

        def looking_back(back, *more):
            distance = np.arange(32)[:, None] - np.arange(32) - np.reshape(back, (-1, 1, 1))
            within, across = (F.public((more, pos, key), 1 * (distance == x)) for x in (0, -32))
            return same * within + before * across

        def orders(on, number):
            return [F.public((keys, on), 1 * how.outer(K, number)) for how in (np.less, np.equal)] + [(on, span, pos)]

        high, low = (a.size for a in self.span_digits)
        curves = curves_of(self.closer)
        return dict(
            far={"far": {"chunks": n} | self.closer},
            finer=self.closer.get("scan", 0),
            **curves,
            config=self.config | {"positions": max(n * rows, 2 * VERY_LONGEST), "long": True},
            group=(masked := upper.sized(self.group.size)),  # The one-time proof shows that all groups are live.
            heads=(masked, *self.heads[1:]),
            position=(*own, span, pos),  # names alone: this slot has no switch
            keys=(*keys, keyspan, key),
            home=self.heads,
            recent=looking_back(np.arange(self.tap.size)[::-1], self.tap),
            last=looking_back(1),
            opening=F.public(own, 1 * (K % n == 0)) * F.public((span, pos), 1 * (np.arange(rows) == 0)),
            number=F.public(own, K * rows) + F.public((span, pos), range(rows)),
            orders={"laid": orders(own, K), "counted": orders(chunk, np.arange(K.size))},
            digits_of_edges={
                "top": (rows, 32, keys, K),
                "upper": (32 * low, high, self.span_digits[:1], np.arange(high)),
                "high": (32, low, self.span_digits[1:], np.arange(low)),
                "low": (1, 32, (key,), np.arange(32)),
            },
            walk=lambda *given: in_order(partial(walk, **curves), where, *given),
        )

    def mamba(self, stream, w):
        if not self.turned:
            return super().mamba(stream, w)
        views = [self, *filter(None, map(getattr(self, "views", {}).get, ("narrow", "wide")))]
        kept, crossed = [dict(vars(m)) for m in views], {}
        for m in views:
            vars(m).update(self.turned, crossed=crossed)
        out = super().mamba(stream, w | {key: self.own(w[key]) for key in OWN})
        for m, old in zip(views, kept):
            for key in (*self.turned, "crossed"):
                setattr(m, key, old[key]) if key in old else delattr(m, key)
        return out

    def own(self, w):
        a = (self.own_group * w).sum(self.home[0])
        a = Own(w.name + "/own", a, (self.F.card, *w.axes[1:]))
        a.whole = w
        return a

    def turn(self, name, given, out):
        with self.F.tag(name):
            self.F.call("menu_turn", {"slots": self.slot.size}, {"given": given}, {"out": out})
        return out

    def across(self, stream, w, key):
        """The sums, on the card of their group."""
        sums = (stream.features * w[key]).sum(self.W).at({self.F.card: self.other})
        return (self.own_group * self.their_card * sums).sum(self.home[0], self.other)

    def merged(self, a):
        """Drawn places can't steer what lies on other cards, so claims are merged before they cross."""
        a.onward = lambda claim: substitute(claim, 0)
        return a

    def noted_sums(self, stream, w, key, lines):
        if self.crossed is None:
            return super().noted_sums(stream, w, key, lines)
        given = super().noted_sums(stream, w, key, w[key].axes[: -len(self.W)])
        sums = self.F.stored(f"{self.name}/{key}_across", self.across(stream, w, key), (self.T, lines), 3)
        self.crossed[key] = self.merged(sums)
        return self.turn(key + "_across", given, sums)

    def step_sums(self, stream, w, heads):
        if self.crossed is None:
            return super().step_sums(stream, w, heads)
        given = super().step_sums(stream, w, self.home)
        out = self.F.buffer(f"{self.name}/step_across", "list", (self.T, heads))
        self.crossed["step"] = self.across(stream, w, "step")
        return self.turn("step_across", given, out)

    def times(self, x, w, key):
        if key not in (self.crossed or ()):
            return super().times(x, w, key)
        if key == "step":  # The call "steps" stores them.
            return w["step_scale"] * self.merged(self.F.store("summed", self.crossed[key], (self.T, self.heads), 23))
        return w[key + "_scale"] * self.local(self.crossed[key])

    def conv(self, stream, w, key):
        if self.crossed is None:
            return super().conv(stream, w, key)
        sums = self.earlier(self.local(self.crossed[key]))
        return (w[key + "_taps"] * (self.recent * sums).sum(self.keys)).sum(self.tap) + self.conv_bias(w, key)

    def add(self, w, notes=None, **inputs):
        if self.crossed is None:
            return super().add(w, notes, **inputs)
        [(key, o)], F = inputs.items(), self.F
        back = (self.its_card * self.own_tokens * o.at({F.card: self.other})).sum(self.other, self.group)
        back = F.stored(f"{self.name}/back", back, (self.T, self.home, self.channels), o.array.buffer.digits)
        return super().add(w, **{key: self.turn("back", notes[key], self.merged(back))})

    def numbered(self):
        return super().numbered() if self.crossed is None else self.number

    def edge_digits(self):
        return super().edge_digits() if self.crossed is None else self.digits_of_edges

    def in_order(self, a, rows):
        if self.crossed is None:
            return super().in_order(a, rows)
        less, equal, on = self.orders[rows]
        return less + equal * a, on


def in_order(walk, where, *given):
    """The arrays are on (card, slot, span, upper, heads, position)."""

    def forth(a):
        a = np.moveaxis(a + 0 * given[0], 3, 1)
        return a.reshape(len(a), -1, *a.shape[3:])[:, where].reshape(len(a), 1, -1, *a.shape[4:])

    def back(a):
        (cards, slots, spans, uppers, *rest), where_from = given[0].shape, np.argsort(where)
        return np.moveaxis(a.reshape(cards, -1, spans, *rest)[:, where_from].reshape(cards, uppers, slots, spans, *rest), 1, 3)

    state, bits = {name: back(a) for name, a in walk(*map(forth, given)).items()}, DECAY.cut + 6
    return state | {"depth": state["depth"] % 2**bits, "deeper": state["depth"] >> bits}


class FarSuper(Far, Super):
    """For tests: outside a class, and with attention within each slot."""

    def make_axes(self):
        self.chunks, self.closer = self.config["linked"], closer_by(self.config)
        super().make_axes()

    def local(self, a):
        return a
