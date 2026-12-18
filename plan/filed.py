# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A public file of bytes (spec/PROTOCOL.md, section 13). It lies among the tapes, under its digest."""

from plan.equation import Eq
from plan.program import PRIME, log2


class Filed:
    def __init__(self, engine, name, rows, length):
        """Each card has so many rows, an even number."""
        self.e, self.p, self.name, self.rows, self.length = engine, engine.p, name, rows, length
        self.numbers = [*range(128), *range(-128, 0)]  # that the bytes stand for

    def tensors(self, p):
        return [p.ints("bytes", 1, row=self.rows, col=self.length)]

    def lay(self, p, tensors):
        for step in "fetch", "await":
            p.call(step, {"file": f"tapes/{self.name}"}, writes={"out": tensors[0]})

    def give(self):
        return self.e.index.give("index/steps", self.tensors, self.lay)

    def long_coins(self, /, **axes):
        """A tape takes few coins."""
        e, p, [n] = self.e, self.p, axes.values()
        if not e.settings.tape:
            return e.coins(**axes)
        r = p.note("singles", e.coins(round=max(1, log2(n))))
        e.risk("joins", r.size / PRIME)
        return p.note("eq", Eq(p.eq(r := r.slice("round", 0, log2(n)), **axes), r))

    def weigh(self, on_row, on_col):
        """The verifier reads four bytes as the digits of an address."""
        p, run, (card, high, low, byte) = self.p, self.length // 4, self.point
        self.lay(p, own := self.tensors(p))
        value = p.sum(p.field("value", branch=1), on_row, p.sum("row", *own, on_col))
        tables = p.sum("byte v", byte, p.const(self.numbers, v=256))
        p.emit(
            "tapes",
            {
                "out": (out := p.field("values", branch=1)).spot(),
                "in": value.spot(),
                "files": [self.name],
                "card": card.spot(),
                "high": high.spot(),
                "low": low.spot(),
                "run": run,
                "gates": self.rows * run // 2,
                "tables": [tables.at(byte=d).spot() for d in range(4)],
                "bits": [8] * 4,
            },
            (),
            [out],
            p_reads=[value],
            v_reads=[card, high, low, tables],
        )
        return out

    def tie(self, c, part, kinds, **told):
        """This part of a commitment is the file, where the weights that kinds(on_row, on_col) yields aren't 0.
        With a tape the file lies in the index, and else the verifier weighs it."""
        e, p = self.e, self.p
        own = e.settings.tape and self.give()
        card, high, low, byte = self.point = (
            e.coins(card=p.cards),
            self.long_coins(row=self.rows),
            self.long_coins(low=self.length // 4),
            e.coins(byte=4),
        )
        on_row, on_col = p.sum("row", card.by_card("card"), high), p.sum("low byte", low, byte).reshape(col=self.length)
        if own:
            e.public_files += (["bytes", self.name, self.rows, self.length],)
            e.claim_rows(own, 0, p.sum("row", on_row, scale=-1), on_col)
            self.lay(p, own.long_rows.tensors)
            e.open_weights(own)
        else:
            e.constant(self.weigh(on_row, on_col), scale=-1)
        p.note("filed", self, on=self.point, c=own, **told)
        for a, b in kinds(on_row, on_col):
            e.claim_rows(c, part, a, b)
