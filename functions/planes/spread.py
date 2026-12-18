# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Requests that are spread over all cards (WHOLE.md). Spread is a mixin for Long."""

from contextlib import contextmanager

import numpy as np

from functions.planes.ends import SpreadEnds
from functions.ints.rules import Llama, split
from plan.folds import substitute
from plan.function import axes
from plan.tensors import flat, size

PLANE_BYTES = 0.15  # with their scratch
PLAIN = dict(chunks_apart=True)
TURNING = "span keyspan own_span token T H K Q first not_first warmth".split()


class Joint(tuple):
    """Axes that serve as one."""

    size = property(size)


class Spread:
    """'positions' counts a card's part of a request. Attention goes by heads.
    'rooms' has the bytes for scores in a layer's ticks: beside its neurons, in the first
    after its attention, in those that hold nothing else, and after its neurons' pass. With 'apart' the tops have their own root.
    The experts' first two matrices arrive during the last tick ahead of the pass, which leaves them so many bytes."""

    ENDS = SpreadEnds
    LEAN = 3.5  # the price of a byte

    def __init__(
        self,
        *args,
        rooms=(33e9, 56e9, 68e9, 58e9),
        apart=True,
        long_read=2**31,
        arriving=2.7e9,
        **options,
    ):
        self.turned, self.rooms, self.apart, self.arriving = False, rooms, apart, arriving
        self.earlier, self.held = None, []
        super().__init__(*args, **PLAIN | options)
        self.F.program.long_read, self.F.program.lean = long_read, [self.LEAN]

    def make_axes(self, slots, positions):
        super().make_axes(slots, positions)
        F, cards, chunk = self.F, self.F.card.size, self.settings["chunk"]
        if self.shape["key_heads"] % cards or cards * positions // chunk >= len(self.settings["warmth"]):
            raise ValueError("a card needs whole heads, and every chunk its warmth")
        F.program.header["config"]["spread"] = True
        assert cards * positions <= 2**18, "a request has at most 2^18 tokens"
        self.home, self.piece, keypiece = axes(home=cards, piece=cards, keypiece=cards)
        own = split("own", self.shape["key_heads"] // cards, 2, 2)

        def heads(H, rows):
            self.H, self.K, starts = H, (*H, self.pair, *self.C), 1 * (np.arange(cards * positions) == 0)
            self.Q, self.first, self.not_first = (
                (self.query, *self.K),
                F.public(rows, starts),
                F.public(rows, 1 - starts),
            )
            return {name: getattr(self, name) for name in TURNING}

        by_tokens, at_home = (heads(H, (F.card, self.span, self.pos)) for H in (self.H, (self.home, *own)))
        self.span = self.own_span = Joint((self.piece, self.span))
        self.keyspan = Joint((keypiece, self.keyspan))
        self.token = self.slot, self.span, self.pos
        self.T = flat((F.card, self.token))
        self.warm(cards * positions)
        self.sides = by_tokens, at_home, heads(own, (self.span, self.pos))
        vars(self).update(by_tokens)

    def parts(self):
        return self.F.card.size

    @contextmanager
    def side(self, attending=True):
        """The axes for a layer's attention, or for its matrices, where the heads' first axis names their card."""
        self.turned = attending
        vars(self).update(self.sides[1 + attending])
        yield
        self.turned = False
        vars(self).update(self.sides[0])

    def shapes(self, i):
        with self.side(False):
            return super().shapes(i)

    def output(self, stream, o, w, layer):
        with self.side(False):
            return super().output(stream, o, w, layer)

    def key_heads(self):
        return self.shape["key_heads"]

    def fitted(self, name, data, on=()):
        if self.turned and self.H[0] in (on := flat(on)):
            on = *on[: on.index(self.H[0])], self.F.card, *on[on.index(self.H[0]) :]
        return super().fitted(name, data, on)

    def by_heads(self, fields):
        return not self.turned and super().by_heads(fields)

    def may_be_slots(self, on, words):
        return words or not self.turned or self.query not in on

    def head_sums(self, *args):
        sums, firsts = super().head_sums(*args)
        if not self.turned:
            return sums, firsts
        card = self.F.card
        self.far["spread"] = True
        return {x: a.at({(card, self.home): (self.piece, card)}) for x, a in sums.items()}, {
            x: a.at({self.home: card}) for x, a in firsts.items()
        }

    def store_sums(self, sums):
        """Drawn places can't steer what lies on other cards, so claims on the sums are merged before they cross."""
        for x, a in sums.items() if self.turned else ():
            sums[x] = self.stored(f"{x}/sum", a, self.Q if x == "q" else self.K, 3)
            sums[x].onward = lambda claim: substitute(claim, 0)
        return {f"{x}_sum": a for x, a in sums.items() if self.turned}

    def score_chunk(self, rest, n):
        return (self.slot, self.pos, rest) if self.turned else super().score_chunk(rest, n)

    def average(self, *args):
        o = super().average(*args)
        o.layout = self.last_tables["code"]
        return o

    def attend(self, heads, layer):
        with self.side():
            o = super().attend(heads, layer)
        F, code = self.F, o.hashed[1]
        back = o.lowered = self.stored(
            "o/back", o.lowered.definition.at({(F.card, self.piece): (self.home, F.card)}), self.sides[1]["Q"], 2
        )
        o.value, args = self.raised(back + 128, back), {"tables": {"code": o.layout}}
        back.unpack = lambda: F.program.call("ints_back", args, {"code": code.planes}, {"o": back.array})
        Llama.run(self, "back", args, {"code": code}, {"o": back})
        return o
