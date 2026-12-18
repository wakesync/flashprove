# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Which chunk of which request a card's slot holds, and what a far piece joins. All of it is public."""

import numpy as np

from functions.ints.joined import CHUNKS
from functions.ints.settings import bits_for
from plan.function import axes


def chunks_of(cards, n):
    """On (card, slot). A request lies on n / 2 cards, each with an early chunk and a late one."""
    early = np.arange(cards) % (n // 2)
    return np.stack([early, n - 1 - early], 1)


def piece_of(cards, n, parts, piece):
    """For each card: the slot of the piece's queries, and the card and slot of its keys."""
    pair, card = piece // parts, np.arange(cards)
    early = card % (n // 2)
    asks = 1 * (pair >= early)
    chunk = pair - asks * early
    slot = 1 * (chunk >= n // 2)
    return asks, card - early + np.where(slot, n - 1 - chunk, chunk), slot


class Deal:
    seg = ()

    def __init__(self, F, settings, slot, span, pos, row, keyspan):
        n, cards, self.parts = settings["chunks"], F.card.size, settings["join"].get("parts", 1)
        assert slot.size == 2 and n < CHUNKS and cards % (n // 2) == 0 and span.size % (2 * self.parts) == 0 and not settings.get("packed")
        self.F, self.n, self.pieces, self.span, self.slot = F, n, (n - 1) * self.parts, span, slot
        self.bits = bits_for(32 * span.size)
        self.owner, self.held, self.heat, fold = axes(
            holder=cards, held=2, heat=CHUNKS, far_fold=span.size // (2 * self.parts)
        )
        self.tile, chunk, seat = (row, fold), chunks_of(cards, n), (F.card, slot)
        starts = (chunk == 0)[..., None] * (np.arange(32 * span.size) == 0)
        self.first, self.not_first = (F.public((seat, span, pos), x) for x in (starts, 1 - starts))
        self.late, self.number = F.public(seat, 1 * (chunk > 0)), F.map(seat, self.heat, chunk)
        last = 1 * (np.arange(32 * span.size) == 32 * span.size - 1)
        self.last, self.not_last = (F.public((span, pos), x) for x in (last, 1 - last))
        self.next = F.map(seat, self.heat, chunk + 1)
        if own := settings["join"].get("own"):
            self.cut_own(own, keyspan)
        made = [piece_of(cards, n, self.parts, piece) for piece in range(self.pieces)]
        # A slot has its kind's mask, which a list would pass over. So slots are picked by a one among zeros.
        self.asks = [F.public(seat, np.eye(2, dtype=int)[asks]) for asks, _, _ in made]
        self.holds = [
            F.map(F.card, self.owner, card) * F.public((F.card, self.held), np.eye(2, dtype=int)[held])
            for _, card, held in made
        ]
        self.halves = [
            F.map((slot, fold), span, 2 * fold.size * part + np.arange(2 * fold.size)) for part in range(self.parts)
        ]

    def cut_own(self, n, keyspan):
        """Rows past the first chunk see their own chunk in n segments. 'part' has a key's segment, 'seen' those that a row sees,
        and 'beyond' the rows that see several."""
        F, spans, seat = self.F, self.span.size, (self.F.card, self.slot)
        assert spans % n == 0
        own = (chunks_of(F.card.size, self.n) > 0)[..., None, None] * (np.arange(spans)[:, None] // (spans // n))
        self.seg = axes(seg=n)
        self.part = F.public((seat, keyspan, self.seg), 1 * (own == np.arange(n)))
        self.seen = F.public((seat, self.span, self.seg), 1 * (own >= np.arange(n)))
        self.beyond = F.public((seat, self.span), 1 * (own > 0))

    def several(self, far):
        """1 on the rows that see several segments. 'far' is 1 if the layer sees earlier chunks."""
        return far * self.late + (1 - far) * self.beyond if self.seg else far * self.late

    def asked(self, piece, a):
        """The rows of the slot whose queries the piece has."""
        return (self.asks[piece] * a).sum(self.slot)

    def to_rows(self, piece, a):
        """From the piece's two segments to that slot."""
        return self.asks[piece] * a.sum(self.slot)

    def keys(self, piece, a):
        """The rows of its two segments, on (card, slot, fold) and a's further axes."""
        a = a.at({self.F.card: self.owner, self.slot: self.held})
        return (self.holds[piece] * self.halves[piece % self.parts] * a).sum(self.owner, self.held, self.span)
