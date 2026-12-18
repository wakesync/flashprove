# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Late terms on implicit sums (spec/LONG.md, sections 2 and 5)."""

from dataclasses import replace
from functools import cache
from types import SimpleNamespace

from plan.cuts import weights_of
from plan.equation import Summand
from plan.exact import BITS, DEGREE, UNIT, Late, within
from plan.exact import WORDS as NUMBER
from plan.folds import Folder, live
from plan.late import LateTerms
from plan.program import log2
from plan.tensors import Implicit, Public, Term, size, sizes

WORDS, LOW = 24, 64  # of 32 bits in a fold; the bytes of V that its first number takes


class Longer(Late):
    def __init__(self, work, *args):
        super().__init__(*args)
        self.settings = replace(self.settings, work=work)
        self.folds, self.on_cells = [], None

    def carry_fold(self, fold, on_m):
        """Takes on_m x the integers in fold, on (m, word), over all cards. Returns the two numbers that will hold this."""
        numbers = [
            self.sheet.add(word=NUMBER) if self.e.advice else self.new_number() for _ in range(2)
        ]  # With advice each card has its own.
        coefs = [self.p.field("coefficients", True, j=DEGREE) for _ in numbers]
        for i, words in enumerate(numbers):
            self.claim_number(words, self.p.const(256 ** (LOW * i) / UNIT))
            self.carried.append((coefs[i],))
        self.folds.append((coefs, fold, on_m))
        return numbers

    def reduced(self, array):
        return self.p.note("reduced", super().reduced(array), source=array)

    def claim_cells(self, arrays, on_rows, on_place, most, in_turn, then):
        """Takes terms on int arrays whose last axis is place. After the closing, 'then' gets the weights modulo p."""
        self.on_cells = SimpleNamespace(
            age=self.age, arrays=arrays, a=on_rows, b=on_place, most=most, in_turn=in_turn, then=then
        )

    def end(self):
        super().end()
        if c := self.on_cells:
            c.b = self.p.sum("place", c.b, self.since.at(age=c.age))

    def lay(self):
        p = self.p
        for (low, high), fold, on_m in self.folds:
            both = p.zero(p.field("coefficients", True, j=LOW + DEGREE))
            p.sum(both.substitute("j", word=(WORDS, 4), digit=(4, 4)), self.digits(on_m), fold, add=True)
            p.copy(p.zero(low).slice("j", 0, LOW), both.slice("j", 0, LOW))
            p.copy(high, both.slice("j", LOW, DEGREE))
        return super().lay()

    def spelled_claims(self):
        """Here residues are spelled in bytes, since the arrays' entries are large."""
        (total, most), p, c = super().spelled_claims(), self.p, self.on_cells
        if c:
            Z, on_place = p.zero(p.field("by bits", True, left=128, k=128)), p.tobits(c.b)
            for x, a in zip(c.in_turn(c.arrays), c.a):
                p.subsets(Z, x.reshape(row=a.size, col=c.b.size), p.tobits(a.reshape(row=a.size)), on_place)
                most += self.cards * 16 * 255**2 * c.most * x.size
            by_bytes = p.sum(
                "a b", Z.reshape(a=16, i=8, b=16, k=8), p.const(BITS[:8]), p.const(BITS[:8], k=8), each=False
            )
            p.sum(total.substitute("j", a=(16, 1), b=(16, 1)), by_bytes, add=True)
        return total, most

    def claim_tables(self, point, values, on_a, on_b):
        """With advice, the weights on held tables have a page of their own."""
        if not (advice := self.e.advice) or not (
            held := [t for t in point.a if t in self.e.long_held and t not in self.e.tick.tables]
        ):
            return super().claim_tables(point, values, on_a, on_b)
        page, others = advice.slow, {t: a for t, a in point.a.items() if t not in held}
        rest = SimpleNamespace(a=others, b=point.b, taken={})
        if others:
            super().claim_tables(rest, values, on_a, on_b)
        page.late, b = self, page.spell(point.b, on_b)
        point.taken, point.pages = rest.taken, dict.fromkeys(held, page)
        for t in held:
            page.weighed.append(t.pieces)
            point.taken[t] = self.e.dense_claim(t, page.spell(point.a[t], on_a), b, within(values, point.a[t]))

    def join(self):
        on_a, on_b = super().join()
        if c := self.on_cells:
            c.then([self.spell(a, on_a.split("j", digit=16)) for a in c.a], self.spell(c.b, on_b.split("j", digit=16)))


class Residues(Public):
    """Those of an earlier prime, read as integers."""

    def __init__(self, axes, array):
        super().__init__(axes, array=array.reshape(**sizes(axes)))
        self.given, self.prime = self.array, 0

    def load(self, program):
        if self.prime != program.prime:
            self.prime, self.array = program.prime, program.spell(self.given, program.const([1, 2**64]))
        return self.array


class Folds(Folder):
    def at_once(self, factors, axes):
        """A sum's step .fold takes weights on its features."""
        (leaf, variables), *weights = factors
        if (
            getattr(leaf, "fold", None)
            and variables == leaf.axes
            and set(axes) == set(live(rows := leaf.groups[0]))
            and not any(x.reads for x, _ in weights)
        ):
            features, result = live(leaf.groups[1]), self.new(live(rows), leaf.card, factors)
            leaf.fold(
                self.write(self.new(features, None, weights), self.reduce(weights, features))[0].array, result[0].array
            )
            return result if axes == live(rows) else self.multiply([result], axes)
        return super().at_once(factors, axes)


class ChainTerms(LateTerms):
    folder_kind, run, late_kind = Folds, None, Longer

    def equation(self, *args):
        return self.late_kind(self.F.chain.late_work, *args)

    def due(self, closing):
        return self.returning(closing) or self.run

    def tick(self, masks, tables, commitments, rules):
        lead, run, self.run = self.F.lead, self.run, None
        if run:
            assert not self.returning({*tables, *commitments}), "no other number may return with the folds"
            self.least_bits = 8 * LOW + 577
            self.p.note("run_returns", run)
            self.F.lead = lambda *args: run.late_steps(self) or lead(*args)
        late = super().tick(masks, tables, commitments, rules)
        self.F.lead = lead
        self.F.engine.held += [r.carried.sheet for r in self.F.regions if r.carried and r not in self.F.closed]
        return late

    @cache
    def leaf_length(self, x):
        if isinstance(x, Implicit):
            return max(x.bits + log2(x.unit.numerator) - log2(x.unit.denominator), 0), log2(x.unit.denominator)
        return (126, 0) if isinstance(x, Residues) else super().leaf_length(x)

    def move_down(self, rules, needed):
        def waits(secrets):
            return len(secrets) == 1 and hasattr(secrets[0][0], "region")

        super().move_down(rules, lambda secrets: not waits(secrets))
        for region in dict.fromkeys(secrets[0][0].region for secrets in self.terms):
            if not self.point_of(claims := self.on(region), region):
                self.sumcheck([(claim, live(region.tokens + region.heads)) for claim in self.take(claims)])
        for region in dict.fromkeys(secrets[0][0].region for secrets in self.terms):
            self.carry(region, self.take(self.on(region)))
        self.folder.forget()

    def on(self, region):
        return [term for secrets, own in self.terms.items() for term in own if secrets[0][0].region is region]

    def point_of(self, claims, region):
        """The vectors of eq on the rows, by axis, if all claims have just these."""
        points = []
        for claim in claims:
            rows = [a for a in region.tokens + region.heads if a.size > 1]
            factors = [f for has, group in weights_of(claim) if has.intersection(rows) for f in group]
            if sorted(vs for _, vs in factors) != sorted((v,) for v in rows) or not all(
                hasattr(leaf, "rounds") for leaf, _ in factors
            ):
                return None
            points.append({vs[0]: leaf for leaf, vs in factors})
        return points[0] if all(point == points[0] for point in points) else None

    def carry(self, region, claims):
        assert not region.carried, f"the sums of {region} are read in two ticks"
        p, point, left = self.p, self.point_of(claims, region), log2(region.g)
        on_m, on_band = p.const([1], m=1), p.const([1], band=1)
        for axis in (a for a in reversed(region.tokens) if a.size > 1):
            (made, start), low = point[axis].rounds, min(left, log2(axis.size))
            on_m = p.sum("high m", made.eq(start, high=2**low), on_m).reshape(m=on_m.size << low)
            on_band = p.sum("high band", made.eq(start + low, high=axis.size >> low), on_band).reshape(
                band=on_band.size * axis.size >> low
            )
            left -= low
        on_head = self.array(
            [Term(1, tuple((point[axis], (axis,)) for axis in region.heads if axis.size > 1))], region.heads
        )
        a = p.sum("head band", on_head.reshape(head=on_head.size), on_band)

        def weights(kind, features=(), out=None):
            own = [claim for claim in claims if claim.factors[0][0].kind == kind]
            terms = [
                Term(claim.coef, tuple(f for f in claim.factors[1:] if f[0] not in point.values())).times(
                    Term(claim.factors[0][0].unit, ())
                )
                for claim in own
            ]
            lay = p.sum if self.F.engine.advice else p.copy  # A late tape's outputs are late lines'.
            return lay(
                out or p.field("on features", i=size(features)), self.array(terms, features).reshape(i=size(features))
            )

        c0 = p.field("on features", i=len(region.totals))
        for i, kind in enumerate(region.totals):
            weights(kind, out=c0.slice("i", i, 1))
        c, fold = weights("mix", region.features), p.ints("fold", 5, m=region.g, word=WORDS)
        region.write_fold(a, c0, c, fold)
        region.carried = SimpleNamespace(
            a=a, on_m=on_m, c0=c0, c=c, fold=fold, numbers=self.engine.carry_fold(fold, on_m), sheet=self.engine.sheet
        )
        p.note("carry", region, claims=claims, point=point)

    def take_back(self, region):
        """Joins that V is its sum. Returns the term on the fold."""
        p, late, carried = self.p, self.engine, region.carried
        coin = late.coins()
        for i, words in enumerate(carried.numbers):
            late.take_back(words, carried.sheet, p.sum("", coin, p.const(256 ** (LOW * i) / UNIT)))
        on_m, on_word = p.sum("m", coin, late.reduced(carried.on_m)), p.const(
            [1 << 32 * i for i in range(WORDS)], word=WORDS
        )
        p.note(
            "take_back", region, coin=coin, s=(s := Summand([on_m], [p.sum("m", carried.fold, on_word, each=False)]))
        )
        return s
