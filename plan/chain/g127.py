# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The equation in G = GF(2^127), and its switch to the binary one (spec/LONG.md, section 3)."""

from dataclasses import replace
from types import SimpleNamespace

from plan.commitments import Sheet
from plan.equation import Equation
from plan.chain.long import Program, weigh_columns
from plan.program import PRIME, dims_of

ORDER = 2**127 - 1  # of G's group
DIGITS = 32  # of a count of bits


class Lines(Program):
    """Writes the same program, with G in place of the prime field."""

    last_apart = False

    def __init__(self, program):
        self.__dict__ = program.__dict__

    def new(self, kind, *args, **axes):
        return super().new(kind.replace("field", "g127"), *args, **axes)

    def output(self, out, inputs, kind="g127", *args, **more):
        return super().output(out, inputs, kind, *args, **more)

    def const(self, data, /, kind="g127", **axes):
        return super().const(data, kind, **axes)

    def plus_one(self, array):
        return self.sum(self.copy(tuple(array.axes), array), add=True)

    def power(self, out, base, exponent, logs=None):
        """out = base^exponent, multiplied over the axes that out lacks."""
        out = self.output(out, [base, exponent])
        dims = dims_of([base, out, exponent])
        self.emit(
            "power",
            {"dims": list(dims.values()), "out": out.view(dims), "base": base.view(dims), "in": exponent.view(dims)}
            | ({"logs": logs.spot()} if logs else {}),
            [base, exponent],
            [out],
            p_reads=[logs] * bool(logs),
        )
        return out

    def tobits(self, source):
        out = super().tobits(source)
        self.lines[-1].can = "pv"
        return out

    def recast(self, planes, source):
        assert planes.size == 4 * source.size
        self.emit("recast", {"out": planes.spot(), "in": source.spot(), "n": source.size}, [source], [planes], can="p")


class Third(Equation):
    """Its rounds and errors are counted with the first equation's."""

    def __init__(self, engine, work, pool):
        self.p, self.cards, self.settings = Lines(engine.p), engine.cards, replace(engine.settings, work=work)
        self.first, self.work, self.count_round = engine, engine.work, engine.count_round
        self.total, self.shares = self.p.zero(self.p.field("phi")), {}
        self.pool, self.on_pool, self.used = self.p.random(i=pool), self.p.zero(self.p.field("weights", i=pool)), 0
        self.own_pool = self.p.copy("i", self.pool.share("i", self.cards))  # to be hashed

    def risk(self, kind, chance):
        self.first.risk(f"{kind} in G", chance * PRIME / ORDER)

    def coins(self, /, each=False, **axes):
        self.work(self.settings.work)
        self.risk("joins", 1 / PRIME)
        return self.p.coins(each, **axes)

    def constant(self, *factors):
        """Takes the product of these arrays' totals."""
        self.p.sum(self.phi, *(self.p.sum("", x, each=False) for x in factors), add=True)

    def masks(self, i):
        self.used += i
        assert self.used <= self.pool.size, "the pool is too small"
        return [x.slice("i", self.used - i, i) for x in (self.pool, self.on_pool)]

    def switch(self, groups):
        """Ends the equation. A group is c, on a pair's bits, and terms (root, piece, its first column, weights by name)."""
        first, p, G, cards = self.first, self.first.p, self.p, self.cards
        sheet, counts, made = Sheet(p, "switch"), p.zero(p.field("counts", True, left=128, k=128)), []
        elements, etas = [], []
        for c, terms in groups:
            M, fields, reads = p.zero(p.new("ext", "M", i=128)), [], []
            for root, piece, start, weights in terms:
                sums = "left" in weights and p.new("planes", "sums", True, i=128 * 128)
                count = (
                    weights["dense"].size // 32 if "dense" in weights else weights["right"].size * weights["pages"].size
                )
                fields.append(
                    {"count": count}
                    | {key: a.spot() for key, a in weights.items()}
                    | ({"len": weights["right"].size, "sums": sums.buffer.name} if sums else {})
                )
                reads.append(([*weights.values()], [sums] * bool(sums)))
            p.emit(
                "gather",
                {
                    "out": M.spot(),
                    "terms": [f | {"in": piece.name, "from": start} for f, (_, piece, start, _) in zip(fields, terms)],
                },
                [*(piece for _, piece, *_ in terms), *(a for both, _ in reads for a in both)],
                [M, *(a for _, own in reads for a in own)],
                can="p",
            )
            bits = p.unpack(M.share("i", cards), sheet.add(i=128 // cards, bit=128))
            on_bits = G.tobits(G.sum("i bit", G.const([2**n for n in range(127)] + [0]), c).share("i", cards))
            spaced = p.zero(p.field("bits", True, i=128 // cards, bit=128, k=128))
            p.copy(spaced.at(k=0), bits)
            p.bitsum(counts, spaced, on_bits)
            made.append((bits, on_bits, fields, reads))
            elements.append(M)
        digits = p.binary(
            sheet.add(j=128 // cards, digit=DIGITS), p.sum("left", counts.at(k=0), each=False).share("left", cards), 0
        )
        first.commit_sheet(sheet)
        for M, (bits, *_) in zip(elements, made):
            p.note("spelled", M.share("i", cards), bits=bits)
        first.work()
        for (bits, _, fields, reads), (_, terms) in zip(made, groups):
            etas.append(eta := p.coins(kind="ext", i=128))
            first.risk("switches", 2.0**-127)
            first.spelled.append(SimpleNamespace(sheet=sheet, bits=bits, weights=eta.share("i", cards)))
            for f, (both, own), (root, piece, start, _) in zip(fields, reads, terms):
                weigh_columns(root, piece, start, f | {"at": None, "eta": eta.spot()}, [eta, *both], own)
        p.note("switch", self, made=elements, etas=etas)
        first.ends.append(lambda: self.end(made, digits))

    def end(self, made, digits):
        first, p = self.first, self.first.p
        on_number, on_lowest = (first.coins(apart=True, j=128) for _ in range(2))
        weighed = []
        for bits, on_bits, *_ in made:
            weighed.append(p.bitweights(on_bits, on_number))
            first.term(bits, weighed[-1])
        first.term(
            digits, on_number.share("j", self.cards), p.const([2**b for b in range(DIGITS)], digit=DIGITS), scale=-1
        )
        first.term(digits.at(digit=0), on_lowest.share("j", self.cards))
        first.constant(of_phi := p.bitweights(self.p.tobits(self.phi), on_lowest), scale=-1)
        coins = first.coins(each=True, j=digits.axes["j"]), first.coins(digit=DIGITS)
        first.term(digits, *coins, power=2)
        first.term(digits, *coins, scale=-1)
        p.note(
            "third_end",
            self,
            digits=digits,
            on_number=on_number,
            on_lowest=on_lowest,
            coins=coins,
            weighed=[*weighed, of_phi],
        )
