# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The two ends for requests that are spread over all cards (spec/LONG.md section 11). Slot i holds request i, and
each card an equal run of its positions. The reach across cards follows the ends of long bf16 requests."""

from math import prod

import numpy as np

from functions.ends.rules import CLASSES, Ends
from functions.ends.safeguard import Safeguard, only
from plan.function import axes
from plan.program import PRIME, ceil_div
from plan.tensors import flat, size


def by_spans(F, a, lags, span, pos, parts, earlier_part):
    """back() by whole spans, so that no list has an entry for each row and lag. earlier_part(a, k) is a in the k-th part before."""
    earlier, spans, steps, total = (
        flat(axes(**{f"earlier_{x}": x.size for x in span})),
        size(span),
        np.unique(np.r_[lags // 32, (lags + 31) // 32]),
        0,
    )
    step, place = axes(**{f"steps{len(steps)}": len(steps)}, earlier_pos=32)
    a = a.at({(span, pos): (earlier, place)})
    weights = F.public(
        (step, pos, place), 1 * np.isin(32 * steps[:, None, None] + np.arange(32)[:, None] - np.arange(32), lags)
    )
    for k in range(parts):
        source = k * spans + np.arange(spans)[:, None] - steps
        if (there := (0 <= source) & (source < spans)).any():
            total += (
                F.map((span, step), earlier, source.clip(0, spans - 1))
                * F.public((span, step), 1 * there)
                * weights
                * (earlier_part(a, k) if k else a)
            ).sum(step, earlier, place)
    return total


class SpreadSafeguard(Safeguard):
    long = True

    def by_position(self, more, data):
        """Only the first card may have other numbers than 0."""
        return self.ends.first_card * super().by_position(more, data)

    def past_start(self):
        return 1 - self.by_position((), only(0, self.ends.rows) * bool(self.ends.start))

    def back(self, a, lags, own=False):
        F, lags, (card, _, *span, pos) = self.F, np.array(lags), self.T
        if lags.max() > 32:
            before = F.another_card("card_before")
            return by_spans(
                F,
                a,
                lags,
                tuple(span),
                pos,
                card.size,
                lambda a, k: (F.public((card, before), np.eye(card.size, k=-k, dtype=int)) * a.at({card: before})).sum(
                    before
                ),
            )
        lag, pos_before = axes(**{f"lag{len(lags)}": len(lags)}, earlier_pos=32)
        earlier, spans = (flat(axes(**{f"earlier_{a}": a.size for a in span})), pos_before), size(span := tuple(span))
        rows = np.arange(self.ends.rows)[:, None] - lags
        pick = F.map((span, pos, lag), earlier, rows.clip(0)) * F.public((span, pos, lag), 1 * (rows >= 0))
        total = (pick * a.at({(span, pos): earlier})).sum(lag, earlier)
        if n := ceil_div(int(lags.max()), 32):  # A card's first spans read the last ones of the card before.
            (first, last), before = axes(**{f"first{n}": n, f"last{n}": n}), F.another_card("card_before")
            distance = 32 * n + np.arange(32 * n)[:, None] - np.arange(32 * n)
            ending = (F.map(last, span, range(spans - n, spans)) * a).sum(span).at({card: before, pos: earlier[1]})
            ending = (F.public((card, before), np.eye(card.size, k=-1, dtype=int)) * ending).sum(before)
            across = (F.public((first, pos, last, earlier[1]), 1 * np.isin(distance, lags)) * ending).sum(
                last, earlier[1]
            )
            total += (F.map(first, span, range(n)) * across).sum(first)
        return total

    def own_total(self, a):
        return a.sum(self.T[0], self.ends.position)

    def reveal(self, verdict, told, bits):
        F, p, ends = self.F, self.F.program, self.ends
        masks = F.masks(told, ends.seal("verdicts").by_card("client"))
        F.engine.work_for_clients(ends.claims(), 1)
        k = F.engine.coins()
        F.engine.risk("clients", 2**bits * ends.slot.size / PRIME)
        sent = p.note(
            "reveal", F.tell(F.given((), k) * ends.first_card * verdict, masks), ends=ends, verdict=verdict, ks=[k]
        )
        values = p.sum(tuple(sent.axes), sent, each=False)
        p.emit("reveal", {"values": values.spot(), "k": k.spot(), "bits": bits}, [values, k], can="v", must="v")


class SpreadEnds(Ends):
    """Each card tells its share of a request's value under a mask of its own. The request has the totals of both."""

    safeguard_kind, spread = SpreadSafeguard, True

    def __init__(self, F, *args, **more):
        super().__init__(F, *args, **more)
        assert not self.layout, "spread requests don't share slots"
        self.first_card = F.public(F.card, only(0, F.card.size))
        F.program.note("unit", self.first_card, left=(F.card,), right=(), plus=0)
        F.program.header["config"]["spread"] = True

    def rows_from(self, token, first):
        rows = (self.F.card, self.position)
        return self.F.map(token, rows, range(first, first + token.size)), rows

    def claims(self):
        return super().claims() // self.F.card.size

    def logit_rows(self):
        """The longest requests leave the head little room."""
        return super().logit_rows() >> 2 * (self.rows >= 2**15)

    def seal(self, role):
        p = self.F.program
        if role not in p.sealed:
            with p.beside(p.beginning):
                p.sealed[role] = p.random(slot=self.slot.size, client=p.cards)
                totals = p.sum(("slot",), p.sealed[role])
            p.beginning.fields |= {"count": self.slot.size, role: totals.spot()}
            p.beginning.reads["p"].append(totals.buffer)
        return p.sealed[role]

    def tell_clients(self, first, totals, by_row, D, score, table):
        F, p, few, degree = self.F, self.F.program, self.few, 2 + len(self.position) + len(self.V)
        D = self.safeguard.untied(self.pick(first), D) if self.safeguard else D
        if self.behind and first >= self.behind.first:
            return self.behind.quiet(self.pick(first), D)
        masks = F.masks((F.card, few), self.seal("masks").slice("slot", first, few.size).by_card("client"))
        scores = p.sum(("slot", "word"), score.at(number=0), each=False)
        p.receipts(first, scores)
        F.engine.work_for_clients(self.claims(), degree)
        F.engine.risk("clients", CLASSES * few.size * (degree / PRIME))
        value, coins = self.combination(first, totals, by_row, D)
        sent = p.note(
            "clients",
            F.tell(value, masks),
            ends=self,
            first=first,
            few=few,
            tensors=[*totals, *by_row[:4], D, *by_row[4:]],
            coins=[coins],
        )
        with p.tag("telling"):
            self.client({"first": first, "count": few.size}, first, sent, table, *coins)

    def combination(self, first, totals, by_row, D):
        F, rows, V = self.F, (self.F.card, *self.position), self.V
        k = F.engine.coins(word=3 + len(by_row))
        coins = {axis: F.engine.coins(**{axis: axis.size}) for axis in (*rows, *V)}
        on_rows = prod(F.given(axis, coins[axis]) for axis in rows)
        parts = totals + [on_rows * a for a in (*by_row[:4], self.weighed(D, coins), *by_row[4:])]
        return sum(F.given((), k.at(word=i)) * a for i, a in enumerate(parts)).sum(self.position), (k, coins)

    def client(self, requests, first, sent, table, k, coins):
        p = self.F.program
        on_rows, on_words = p.sum(
            rows := flat((self.F.card, self.position)), *(coins[axis] for axis in rows)
        ), self.on_words(coins)
        self.compare(requests, p.sum(tuple(sent.axes), sent, each=False), table, k, on_rows, on_words)
