# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The ends of requests that take several slots. They are spread over all cards (spec/LONG.md section 11), and one public map of spans
moves the embedding, the probes' shares, the caps and the head's input between them and the slots of the layers."""

import numpy as np

from functions.menu.deal import chunks_of
from functions.menu.ends import Shared, Wide
from functions.planes.ends import SpreadEnds, SpreadSafeguard
from plan.folds import substitute
from plan.function import axes
from plan.tensors import Tensor, flat


def seats(cards, chunks, spans):
    """For each span of the ends, by card, request and span: its number among the layers' spans, by card, slot and span."""
    card, request, span = np.indices((cards, 2 * cards // chunks, own := chunks * spans // cards))
    chunk, span = divmod(card * own + span, spans)
    numbers = np.c_[np.arange(cards) // (chunks // 2) * chunks] + chunks_of(cards, chunks)
    return np.argsort(numbers.ravel())[request * chunks + chunk] * spans + span


class MovedWide(Wide, SpreadSafeguard):
    def add(self, share, bits, capped=0):
        return super().add(self.ends.spread_out(share), bits, self.ends.spread_out(capped))


class Moved(Shared, SpreadEnds):
    """T has the layers' axes (card, slot, span, pos). 'at_once' counts their slots."""

    safeguard_kind = MovedWide

    def __init__(self, F, T, *args, chunks, at_once, **more):
        card, slot, span, pos = self.dealt = T
        assert slot.size == 2 and 2 * card.size % chunks == 0 == chunks % 2 == chunks * span.size % card.size
        own = axes(request=2 * card.size // chunks, request_span=chunks * span.size // card.size)
        super().__init__(F, (card, *own, pos), *args, at_once=max(at_once * card.size // chunks, 1), **more)
        self.chunks, self.other = chunks, F.another_card("seat_card")
        self.seat = F.map((card, own), (self.other, slot, span), seats(card.size, chunks, span.size))

    def spread_out(self, a):
        """From the layers' slots to the ends'."""
        if not isinstance(a, Tensor):
            return a
        return (self.seat * a.at({self.F.card: self.other})).sum(self.other, self.dealt[1:3])

    def deal_out(self, a):
        """The reverse."""
        card, other = self.F.card, self.other
        return (self.seat.at({card: other, other: card}) * a.at({card: other})).sum(other, self.T[1:3])

    def moved(self, name, a, back):
        """A stored copy. As in functions/planes/spread.py, claims on it are merged before they cross."""
        on = self.dealt if back else self.T
        out = self.F.stored(
            name, (self.deal_out if back else self.spread_out)(a), flat((on, a.axes[4:])), a.array.buffer.digits
        )
        out.onward = lambda claim: substitute(claim, 0)
        self.F.call("menu_move", {"back": back, "chunks": self.chunks, "spans": self.dealt[2].size}, {"given": a}, {"out": out})
        return out

    def embed(self):
        with self.F.tag("embedding"):
            return self.moved("dealt/embedded", super().embed(), True)

    def judge(self, X, tick=None):
        with self.F.tag("head"):
            X = self.moved("head/spread", X, False)
        return super().judge(X, tick)


def move(args, given, out):
    """The call menu_move in Python."""
    order = seats(len(given), args["chunks"], args["spans"]).ravel()
    given, whole = (x.reshape(order.size, -1) for x in (given, out))
    whole[:] = given[np.argsort(order) if args["back"] else order]
