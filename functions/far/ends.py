# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The two ends for requests that take several slots (spec/LONG.md section 10)."""

from math import prod

import numpy as np

from functions.ends.gumbel import NOISE_BITS, UNIT, table as noise_table
from functions.ends.rules import CLASSES
from functions.planes.ends import by_spans
from functions.exact.ends import CEILING_LIMBS, FINER, ExactEnds, ExactSafeguard, Long
from functions.exact.sites import two
from functions.versions import VERSIONS
from plan.function import axes
from plan.program import PRIME, ceil_div
from plan.tensors import Axis, size


class FarSafeguard(ExactSafeguard):
    long = True

    def by_position(self, more, data):
        """Only a request's first part may have other numbers than 0."""
        return super().by_position(more, data) * self.ends.starts

    def past_start(self):
        return 1 - self.by_position((), [bool(self.ends.start), *[0] * (self.ends.rows - 1)])

    def back(self, a, lags, own=False):
        F, ends, lags, (span, pos) = self.F, self.ends, np.array(lags), self.T[2:]
        if lags.max() > 32 * span.size:
            raise ValueError("a window is longer than a chunk")
        if lags.max() > 32:
            return by_spans(F, a, lags, (span,), pos, 2, lambda a, _: ends.through(ends.follows, a))
        lag, earlier = Axis(f"lag{len(lags)}", len(lags)), (Axis("earlier_span", span.size), Axis("earlier_pos", 32))
        rows = np.arange(size(earlier))[:, None] - lags
        within = (
            F.map((span, pos, lag), earlier, rows.clip(0))
            * F.public((span, pos, lag), 1 * (rows >= 0))
            * a.at({(span, pos): earlier})
        )
        if not (n := ceil_div(int(lags.max()), 32)):
            return within.sum(lag, earlier)
        first, last = axes(**{f"first{n}": n, f"last{n}": n})
        distance = 32 * n + np.arange(32 * n)[:, None] - np.arange(32 * n)
        ending = (F.map(last, span, range(span.size - n, span.size)) * a).sum(span).at({pos: earlier[1]})
        across = (
            F.public((first, pos, last, earlier[1]), 1 * np.isin(distance, lags)) * ends.through(ends.follows, ending)
        ).sum(last, earlier[1])
        return within.sum(lag, earlier) + (F.map(first, span, range(n)) * across).sum(first)

    def own_total(self, a):
        return self.ends.through(self.ends.same, a.sum(self.T[2:]))

    def report(self, *args):
        rows, self.ends.rows = self.ends.rows, self.ends.length
        super().report(*args)
        self.ends.rows = rows

    def reveal(self, verdict, told, bits):
        F, p, ends = self.F, self.F.program, self.ends
        masks = F.masks(told, ends.seal("verdicts").by_card("client"))
        F.engine.work_for_clients(ends.claims(), 1)
        k = F.engine.coins()
        F.engine.risk("clients", 2**bits * ends.requests / PRIME)
        values = ends.by_request(
            p.note(
                "far_reveal",
                F.tell(F.given((), k) * ends.starts * verdict, masks),
                ends=ends,
                verdict=ends.starts * verdict,
                k=k,
                masks=masks[0],
            )
        )
        p.emit("reveal", {"values": values.spot(), "k": k.spot(), "bits": bits}, [values, k], can="v", must="v")


class FarEnds(ExactEnds):
    """Each turn of the head takes a *piece* of so many rows from every card. G and K are told after the last."""

    safeguard_kind = FarSafeguard

    def __init__(self, planner, piece=None, **more):
        super().__init__(planner, **more)
        F, (card, slot, span, pos), chunks = self.F, self.T, planner.chunks
        self.length, self.piece, self.slot_rows = planner.parts * self.rows, piece or self.rows, self.rows
        self.owners, self.part = divmod(chunks, planner.parts)
        self.requests, self.other = chunks.size // planner.parts, (
            F.another_card("other_card"),
            Axis("other_slot", slot.size),
        )
        self.starts = F.public((card, slot), 1 * (self.part == 0))
        self.follows = F.public(
            (card, slot, self.other), 1 * (chunks.reshape(-1, 1) - 1 == chunks.ravel()) * (self.part.reshape(-1, 1) > 0)
        )
        self.same = F.public((card, slot, self.other), 1 * (self.owners.reshape(-1, 1) == self.owners.ravel()))
        if F.plan:
            with F.program.beside(F.program.beginning):  # The seals read this list, and equal ones share a buffer.
                F.program.const(self.owners.ravel(), "list")
        self.chunks, self.slot_parts = chunks, planner.parts
        self.early, self.taken = {}, self.T[1:3]
        self.pieces, self.told = size(self.T[1:]) // self.piece, []
        assert self.rows % self.piece == 0 == self.piece % 32 and not self.layout

    def through(self, relation, a):
        return (relation * a.at({self.T[:2]: self.other})).sum(self.other)

    def claims(self):
        return self.requests * (CLASSES + (self.safeguard.verdicts if self.safeguard else 0))

    def seal(self, role, **more):
        """A mask for each slot of each card, or more. A request has the total of its slots'."""
        p = self.F.program
        if role not in p.sealed:
            later, p.consts = p.consts, self.early  # Other constants are written after these lines.
            with p.beside(p.beginning):
                p.sealed[role] = p.random(**more, slot=self.slot.size, client=p.cards)
                totals = self.by_request(p.sealed[role].by_card("client"))
            p.consts = later | self.early
            p.beginning.fields |= {"count": self.requests, role: totals.spot()}
            p.beginning.reads["p"].append(totals.buffer)
        return p.sealed[role]

    def by_request(self, array, totals=None, slot=None):
        """Adds up an array of the cards, on slots or of one slot."""
        p = self.F.program
        owners = p.const(self.owners.ravel(), "list", client=p.cards, slot=self.slot.size).by_card("client")
        totals = totals or p.zero(p.field("totals", request=self.requests))
        p.sum(totals.take("request", owners if slot is None else owners.at(slot=slot)), array, add=True)
        return totals

    def turns(self, fewer=0):
        F, (slot, span, pos) = self.F, self.T[1:]
        self.few, self.position, self.rows = (
            Axis("head_slot", 1),
            (Axis("piece_span", self.piece // 32), pos),
            self.piece,
        )
        self.scores, self.counts = [], F.program.field("counts", True, piece=self.pieces, word=3)
        return range(self.pieces)

    def pick(self, first):
        n = self.position[0].size
        return self.F.map((self.few, self.position[0]), self.T[1:3], range(first * n, (first + 1) * n))

    def score_words(self, **_):
        s = self.F.table(
            "score",
            (self.few, self.position[:-1]),
            (),
            self.position[-1],
            hashed=True,
            fields={"near": UNIT + 2, "room": UNIT + 2, "close": 1, "far": 1, "end": 1, "noise": NOISE_BITS},
        )
        clip, edge = 11 << UNIT - 2, 1 << UNIT - 1
        s.never(*[s.near + s.room + (clip + 1 - edge) * s.end - clip] * 2)
        s.never(s.far, s.room + s.end)
        return s

    def judge_slots(self, first, X, chosen):
        def picked(a):
            return (pick * a).sum(self.T[1:3])

        F, rows, pick, (lines, unused), guard = (
            self.F,
            (self.few, *self.position),
            self.pick(first),
            self.head.values(),
            self.safeguard,
        )
        s, (noise, values), ceiling = (
            self.score_words(),
            self.hashed_noise(),
            Long(self.sites, "ceiling", CEILING_LIMBS, -UNIT, rows),
        )
        tight = s.close + (picked(guard.all_clear) if guard else 0)
        F.exact(tight * (ceiling.value() - picked(chosen.value(FINER)) - (s.noise + s.near) * two(-UNIT)))
        margins, roles = self.margins(
            rows,
            lambda: (1 - unused) * ceiling.value() - (1 - unused) * values * two(-UNIT),
            picked((X.tensor * lines).sum(self.D)),
        )
        args, table, gaps = (
            self.head_args(first, 1),
            F.program.const(noise_table()),
            F.buffer("rows", "raw", 24 * size(rows)),
        )
        F.call("ends_plain_noise", args, {"next": self.next_list, "table": table}, {"values": values, "noise": noise})
        reads = X.reads | {"weights": lines, "values": values, "next": self.next_list, "chosen": chosen.table}
        F.call("ends_exact_margins", args, reads, roles | {"ceiling": ceiling.table, "rows": gaps})
        return margins, *self.close(first, s, s.near, gaps, values - s.noise, table, noise, ceiling.table)

    def close(self, first, s, gap, gaps, D, table, *tables):
        """Scores a turn's rows. Returns the hashed tables that may tick next."""

        def picked(a):
            return (pick * a).sum(self.taken)

        F, pick, guard = self.F, self.pick(first), self.safeguard
        by_row = [picked(self.token), picked(self.next), s.close + s.far, s.end]
        if guard:
            F.rule(picked(guard.all_clear) * gap)
            F.rule(picked(guard.judged) - (s.close + s.far))
            by_row.append(picked(guard.closing_told))
            D = guard.untied(pick, D, self.taken)
        F.call(
            "far_score",
            self.head_args(first, 1),
            {"rows": gaps} | ({"counts": self.counts} if first else {}),
            {"words": s, "counts": self.counts},
        )
        self.scores.append(s)

        left, pads = self.pieces - 1 - first, []
        if left > 1:  # It must outlast its turn's root.
            F.hash(s)
        if not left:
            pads = [F.table("pads", self.T[1:-1], (), self.T[-1], {"pad": UNIT + 2, "spare": 1}, hashed=True)]
            self.score = F.program.field("score", request=self.requests, word=3)
            totals = F.program.zero(F.program.field("totals", **self.score.axes))
            for i in range(self.slot.size):
                self.by_request(
                    self.counts.split("piece", slot=self.slot.size, piece=self.pieces // self.slot.size).at(slot=i),
                    totals,
                    i,
                )
            F.call("far_pads", {}, {"totals": totals}, {"table": pads[0], "score": self.score})
        F.hash_soon(
            *tables[:-1],
            *[s] * (left < 2),
            tables[-1],
            *pads,
            then=lambda: F.plan and self.tell_clients(first, by_row, D, table, *pads),
        )
        return *tables, *([s] if left == 1 else self.scores[:-2] + [s, *pads] if not left else [])

    def tell_clients(self, first, by_row, D, table, pads=None):
        F, p, position, V = self.F, self.F.program, self.position, self.V
        slot = first // (steps := self.pieces // self.slot.size)
        if not first:  # All masks are committed ahead of the first coins, and stay open until the last is used.
            sealed, self.masks = self.seal("masks", step=steps + 1).by_card("client"), []
            for on, x in [
                ((F.card, self.few), sealed.slice("slot", i // steps, 1).at(step=i % steps)) for i in range(self.pieces)
            ] + [(self.T[:2], sealed.at(step=steps))]:
                self.masks.append(F.masks(on, x))
                F.engine.lasting.add(F.engine.taken.sheet)
        own, last = self.masks[first], self.masks[-1]
        F.engine.work_for_clients(self.claims(), degree := 2 + len(position) + len(V))
        F.engine.risk("clients", CLASSES * self.requests * degree / PRIME)

        k, on_card = F.engine.coins(word=1 + len(by_row)), F.engine.coins(card=p.cards)
        coins = {axis: F.engine.coins(**{axis: axis.size}) for axis in (*position, *V)}
        on_rows, parts = prod(F.given(axis, coins[axis]) for axis in position), [
            *by_row[:4],
            self.weighed(D, coins),
            *by_row[4:],
        ]
        value = (
            F.given(F.card, on_card.by_card("card"))
            * on_rows
            * sum(F.given((), k.at(word=i)) * a for i, a in enumerate(parts))
        )
        totals = pads and F.engine.coins(word=2)
        sent = p.note(
            "piece",
            F.tell(value.sum(position), own),
            ends=self,
            turn=first,
            tensors=[*by_row[:4], D, *by_row[4:]],
            k=k,
            on_card=on_card,
            coins=coins,
            masks=[x for x, _ in self.masks],
        )
        self.values = self.by_request(sent, first and self.values, slot)
        self.told.append(
            (k, on_card, p.sum(tuple(position), *(coins[axis] for axis in position)), self.on_words(coins))
        )
        if pads:
            near, far = (
                sum((self.pick(i) * getattr(s, name)).sum(self.few, position[0]) for i, s in enumerate(self.scores))
                for name in ("near", "far")
            )
            both = [near + pads.pad, far + pads.spare]
            value = sum(F.given((), totals.at(word=i)) * a for i, a in enumerate(both))
            self.by_request(
                p.note("totals", F.tell(value.sum(self.T[2:]), last), ends=self, tensors=both, k=totals), self.values
            )
            F.engine.lasting.clear()
            p.receipts(0, self.score)
            self.clients_check(table, totals)

    def clients_check(self, table, totals):
        """A request's piece has the coins of its turn, and one for its card."""
        p, steps, words = self.F.program, self.pieces // self.slot.size, self.told[0][0].size
        on_rows = p.field("weights", turn=self.pieces, row=self.piece)
        for turn, (_, _, on_row, _) in enumerate(self.told):
            p.copy(on_rows.at(turn=turn), on_row.reshape(row=self.piece))
        for i in range(self.requests):
            numbers = range(i * self.slot_parts, (i + 1) * self.slot_parts)
            places, length = [
                divmod(at, self.slot.size) for at in np.argsort(self.chunks.ravel())[numbers].tolist()
            ], len(numbers) * steps * self.piece
            turns = [(int(card), int(slot) * steps + step) for card, slot in places for step in range(steps)]
            k, weights = p.field("weights", piece=len(turns), word=words), on_rows.take(
                "turn", p.const([turn for _, turn in turns], "list", piece=len(turns))
            )
            for piece, (card, turn) in enumerate(turns):
                p.sum(k.at(piece=piece), self.told[turn][0], self.told[turn][1].at(card=card))
            w = [self.told[turn][3] for _, turn in turns]
            closing = self.safeguard and p.sum("piece row", k.at(word=5), weights).reshape(row=length)
            p.header |= {"score": VERSIONS["score"], "listed": self.listed()}
            with p.client():
                marked = {"marked": True} if self.safeguard else {}
                own = p.field("own", word=5 + 5 * length + len(marked))
                p.emit(
                    "input",
                    {
                        "first": i,
                        "count": 1,
                        "rows": length,
                        "vocabulary": self.vocabulary,
                        "values": self.values.at(request=i).spot(),
                        "table": table.spot(),
                        "w": [x.spot() for x in w],
                        "out": own.buffer.name,
                        **self.start,
                        **marked,
                    },
                    [self.values, table, *w],
                    [own],
                    can="v",
                )
                rest = p.sum((), own.at(word=0), scale=-1)
                p.sum(rest, own.at(word=1), add=True)
                p.sum(rest, own.slice("word", 2, 2), totals, add=True)
                by_row = own.slice("word", 5, 5 * length).reshape(piece=len(turns), row=self.piece, word=5)
                if closing:
                    rows, self.rows = self.rows, length
                    p.sum(
                        rest,
                        closing := self.closing_row(by_row.reshape(row=length, word=5).at(word=2), closing),
                        add=True,
                    )
                    if marked:
                        p.sum(rest, closing, own.at(word=5 + 5 * length), scale=2, add=True)
                    self.rows = rows
                p.check(p.sum(rest, by_row, k.slice("word", 0, 5), weights, add=True))
