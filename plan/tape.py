# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hand-over and the proof of the tape (spec/PROTOCOL.md, section 12)."""

from plan.commitments import Sheet
from plan.equation import Summand
from plan.program import log2

FANS, DIGITS = (16, 2, 1), 8


class Tape:
    """The setting tape is "unit n16 n2 n1 nx". A room's number names the prover's folder."""

    def __init__(self, engine, *sizes, room=None):
        e, p = self.e, self.p = engine, engine.p
        self.room, self.folder = room, "tape" if room is None else f"tape{room}"
        self.unit, *self.blocks = sizes or map(int, e.settings.tape.split())
        self.held = {}
        self.U, self.units = 2**self.unit, sum(self.blocks)
        self.cells, self.gates = self.U * self.units, self.U * sum(f * n for f, n in zip(FANS, self.blocks))
        bits = log2(self.cells) + log2(p.cards)
        self.widths = [bits // DIGITS + (d < bits % DIGITS) for d in range(DIGITS)]

    def fetching(self, p):
        out = p.new("list", "addresses", card=p.cards, side=2, i=self.gates)
        for step in "fetch", "await":
            p.call(step, {"file": f"{self.folder}/addresses"}, writes={"out": out})
            yield out

    def addresses(self, p):
        return self.held.get(p) or [*self.fetching(p)][0]

    def share(self, p):
        """A card's own addresses."""
        if self.room is None or p in self.held:
            return self.addresses(p).by_card("card")
        out = p.new("list", "addresses", True, side=2, i=self.gates)
        for step in "fetch", "await":
            p.call(step, {"file": f"{self.folder}/addresses"}, writes={"out": out})
        return out

    def digits(self, n=1):
        """The shift and the bits of each n digits."""
        return [(sum(self.widths[:d]), sum(self.widths[d : d + n])) for d in range(0, DIGITS, n)]

    def tensors(self, p):
        return [p.ints("digits", 1, row=sum(2**w for w in self.widths), col=2 * self.gates)]

    def by_digit(self, array):
        return [array.slice("row", sum(2**w for w in self.widths[:d]), 2**w) for d, w in enumerate(self.widths)]

    def lay(self, p, tensors, addresses=None):
        own = addresses.by_card("card") if addresses else self.share(p)
        for out, digit in zip(self.by_digit(tensors[0]), self.digits()):
            p.hot(own, *digit, out)

    def prove(self):
        e, p = self.e, self.p
        with p.tag("hand-over"):
            addresses = self.held[p] = next(upload := self.fetching(p))
            outs, shares = self.gather()
            next(upload)
        with p.tag("tape"):
            words = [e.model_words.every()] if e.model_words else []
            x = p.field(
                "inputs", True, unit=self.blocks[-1] - sum(x.size // p.cards // self.U for x in words), low=self.U
            )
            cells = p.field("cells", card=p.cards, j=2 ** log2(self.cells))
            weights, phi, O = (
                [e.linear_weights(sheet).reshape(i=sheet.size) for sheet in outs],
                e.phi,
                sum(sheet.size for sheet in outs) + 1,
            )
            assert O <= self.U * self.blocks[0]
            p.header["tape"] = {"unit": self.unit, "blocks": self.blocks, "outputs": O, "picks": 2}
            p.header["tape"] |= {"words": x.size // p.cards // self.U for x in words} | (
                {} if self.room is None else {"room": self.room}
            )
            p.emit(
                "handover",
                {
                    "outs": [{"spot": w.spot(), "n": w.size} for w in weights],
                    "phi": phi.spot(),
                    "x": x.buffer.name,
                    "cells": cells.buffer.name,
                    "addresses": addresses.buffer.name,
                }
                | {"words": x.buffer.name for x in words}
                | ({"folder": self.folder} if self.folder != "tape" else {}),
                (),
                [x, cells],
                must="pv",
                p_reads=[addresses, *words],
                v_reads=[*weights, phi],
            )
            p.note("handover", self, outs=outs)
            for sheet in outs:
                e.dense[sheet.buffer], sheet.dealt, sheet.handed = (True, {}), [], sheet.dealt
            e.total, e.handed = p.zero(p.field("phi")), True
            index, sheet = self.give(), Sheet(p, "cells")
            W = p.copy(sheet.add(j=self.cells), cells.by_card("card").slice("j", 0, self.cells))
            e.add_folds(sheet)
            e.add_pool(sheet, 1024)
            e.commit_sheet(sheet)
            p.note("cells", self, cells=W, index=index)
            e.open_folded()
            for fold, share in shares.items():
                fold.on_fold = e.coins(**share.axes)
                e.term(share, fold.on_fold, scale=-1)
            p.note("tape", self, shares={fold: fold.on_fold for fold in shares})
            on_gate = self.gate_sums(W, x, outs, O, p.pick(cells, addresses.by_card("card")))
            self.end(index, addresses, *self.part_digits(addresses, on_gate, *self.cell_sums(W, addresses, *on_gate)))

    def give(self):
        return self.e.index.give("index/tape", self.tensors, self.lay)

    def gather(self):
        """Leaves terms only on two small sheets, which have the same form in all branches."""
        e, p = self.e, self.p
        e.largest(0)  # All branches have come this far.
        with e.aligned():
            if first := not e.pool:  # The first masks serve to open all that is committed so far.
                e.add_pool(pool := Sheet(p, "masks"), e.settings.closing_masks)
                e.commit_sheet(pool, 2)
            e.last_rules()
            e.flush(16, then=e.close_waiting, masks=0 if first else 1024)
            pool = e.pool.sheet
            while (
                e.largest(len(e.packed) - bool(e.tie) + sum(map(bool, map(e.awaits_terms, e.sheets)))) > 1
                or len(  # A tie ends with its fold.
                    e.united({tuple((s.commitment.rows, s.commitment.length) for s in e.sheets)})
                )
                > 1
            ):
                e.flush()
            e.reduce(values := Sheet(p, "values"))
            assert e.sheets == [pool] == [e.pool.sheet], "the masks ahead of the hand-over ran out"
        shares = {
            fold: p.sum(values.add(fold=2), fold.own_places, fold.by_place()) for fold in e.all_folds if fold.folded
        }
        e.commit_sheet(values, 2)
        for c in e.valued:
            for term in c.terms:
                e.term(*term)
            c.terms = []
        for fold, share in p.note("shares", shares).items():
            e.term(share, fold.on_fold)
        return [values, pool], shares

    def gate_sums(self, W, x, outs, O, read):
        """Step 2, and the sum-check over the gates. Returns the weights of their two sides, and the point."""
        e, p, U = self.e, self.p, self.U
        tau, first = p.note("singles", e.coins(round=log2(self.cells) + log2(p.cards))), 0
        low, on_card = p.eq(tau, low=U), p.eq(
            tau.slice("round", log2(self.cells), log2(p.cards)), card=p.cards
        ).by_card("card")
        on_unit = p.sum(
            "unit", gamma := e.coins(), p.eq(tau.slice("round", self.unit, log2(self.units)), unit=self.units)
        )
        e.term(W.split("j", unit=self.units, low=U), on_card, on_unit, low, scale=-1)
        e.constant(on_card, on_unit.slice("unit", self.units - self.blocks[-1], x.axes["unit"]), p.sum("unit", low, x))
        if n := p.header["tape"].get("words"):
            e.claim_rows(
                c := e.model_words.fetch(),
                0,
                p.sum("unit", on_card, on_unit.slice("unit", self.units - n, n)).rename(unit="row"),
                low.rename(low="col"),
            )
            e.closing.append(c)
        on_gate = p.field("weights", i=self.gates)
        for k, (f, n) in enumerate(zip(FANS, self.blocks)):
            p.sum(
                on_gate.slice("i", first, f * n * U).split("i", unit=n, low=U, gate=f),
                on_unit.slice("unit", sum(self.blocks[:k]), n),
                low,
            )
            first += f * n * U
        e.term(W.at(j=O - 1), p.const([-1] + [0] * (p.cards - 1), card=p.cards).by_card("card"))
        old = [
            Summand([], [W.slice("j", sum(x.size for x in outs[:k]), sheet.size).rename(j="i"), sheet.all])
            for k, sheet in enumerate(outs)
        ]
        p.note(
            "gates",
            self,
            tau=tau,
            gamma=gamma,
            s=(s := Summand([on_card, on_gate], [read.at(side=0), read.at(side=1)])),
            old=old,
        )
        e.sumcheck([s, *old])
        for pair in old:
            for array, coef in zip(pair.secret, pair.coefs):
                e.term(array, coef, pair.eq_card, pair.eq("i"))
        return s.coefs[0].but(axes={"side": 2}, strides={"side": 1}), s.point

    def on_gates(self, point):
        return point.eq(self.unit, high=self.gates // self.U), point.eq(0, low=self.U)

    def cell_sums(self, W, addresses, on_side, point):
        e, p, (high, low) = self.e, self.p, self.on_gates(point)
        high = p.sum("card side high", point.eq(point.r.size - log2(p.cards), card=p.cards), on_side, high)
        pushed = p.scatter(p.field("pushed", True, j=W.size), addresses, high, low, busy=self.U * sum(self.blocks[:-1]))
        p.note("cell_sums", self, s=(s := Summand([], [pushed, W])))
        e.sumcheck([s])
        e.term(W, s.coefs[1], s.eq_card, s.eq("j"))
        return s.coefs[0], s.r

    def part_digits(self, addresses, on_gate, coef, sigma):
        e, p, (on_side, point) = self.e, self.p, on_gate
        own, coefs = addresses.by_card("card").split("i", high=self.gates // self.U, low=self.U), [
            p.sum("side", coef, on_side)
        ]
        while n := DIGITS // len(coefs) // 2:
            tables = [p.eq(sigma.slice("round", shift, bits), row=2**bits) for shift, bits in self.digits(n)]
            nodes = [p.pick(table, own, shift) for table, (shift, _) in zip(tables, self.digits(n))]
            p.note(
                "halving",
                self,
                pairs=(
                    pairs := [
                        Summand([c, point.eq_card, *self.on_gates(point)], nodes[2 * k : 2 * k + 2])
                        for k, c in enumerate(coefs)
                    ]
                ),
            )
            e.sumcheck(pairs, bare=True)
            point, coefs = pairs[0].point, [p.sum("side", c, s.eq("side")) for s in pairs for c in s.coefs]
        p.note("halving", self)
        return pairs, coefs, tables

    def end(self, index, addresses, pairs, coefs, tables):
        e, p, point = self.e, self.p, pairs[0].point
        (high, low), rows = self.on_gates(point), p.field("weights", row=sum(t.size for t in tables), side=2)
        for out, c, t in zip(self.by_digit(rows), coefs, tables):
            p.sum(out, c, t)
        rows = p.sum("row side high", point.eq_card, p.sum("row side high", rows, high))
        e.claim_rows(index, 0, rows.reshape(row=rows.size), low.rename(low="col"))
        self.lay(p, index.long_rows.tensors, addresses)
        e.closing.append(index)


class OwnTape(Tape):
    """A one-time program's lies among the tapes."""

    def prove(self):
        name = min(self.p.stacks.keys() - {"index"}).removeprefix("master/") + "0"
        self.folder = f"tapes/{name}"
        super().prove()
        self.p.header["tape"] |= {"folders": [name], "listed": self.e.public_files}
