# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables of bits as leaves on ((side, place), card of a side, row, lane): their references, entry rules and copies. See spec/PROTOCOL.md, section 2."""

from functools import cache, partial
from itertools import accumulate, batched, pairwise, takewhile
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.rules import is_bit
from plan.moves.syntax import ONE, Claim, Leaf, List, Table, Var, define, equal, product, props, tie, variables


def own_variables(leaf):
    return tuple(map(Var, ("p", "c", "row", "lane"), leaf.shape))


def pairs_of(t):
    return [pair for rule in t.rules for pair in batched(rule, 2)]


def rule_groups(t):
    """Each is a rule's number, and the numbers of the pairs whose products it adds. Those ahead of the first sum share a variable."""
    n, firsts = len([*takewhile(lambda rule: len(rule) == 2, t.rules)]), accumulate(
        (len(rule) // 2 for rule in t.rules), initial=0
    )
    return ([(Var("rule", n), [Var("rule", n)])] if n else []) + [
        (i, range(*ends)) for i, ends in enumerate(pairwise(firsts))
    ][n:]


def all_of(entries):
    return [entries.bits, *entries.zeros, *(form.claim for form in entries.forms), *entries.rules]


@cache
def with_rows(leaf, n):
    """The same table, cut off or filled up with rows of zeros."""
    (p, c, _, lane), row, r = own_variables(leaf), Var("row", n), Var("r", min(n, leaf.shape[2]))
    if n <= leaf.shape[2]:
        return define(leaf.name, [p, c, row, lane], leaf(p, c, row, lane))
    return define(leaf.name, [p, c, row, lane], (tie(row, r) * leaf(p, c, r, lane)).sum(r))


class Tables:
    def __init__(self, *args):
        super().__init__(*args)
        self.sides, self.references, self.nears, self.picks = min(self.F.engine.settings.sides, self.cards), {}, {}, {}
        self.tick_of = {t: tick for tick, _ in self.notes("root_A") for t in tick.tables}

    @cache
    def axes(self, t, columns=False):
        """A table lies by sides even if its tick has one side. Its columns in the near matrix then have other axes."""
        sides = tick.sides if (tick := self.tick_of[t.pieces]).last or columns else self.sides
        sizes = dict(
            p=sides * t.places,
            side=sides,
            c=self.cards // sides,
            card=self.cards,
            place=t.places,
            a=t.shape[1],
            j1=t.shape[0],
            j2=t.shape[2],
            row=t.R,
            slot=t.slots,
            plane=t.width,
            lane=32,
        )
        v = SimpleNamespace(**dict(zip(sizes, variables(**sizes))))
        v.all, v.digits = (v.p, v.c, v.row, v.lane), (v.side, v.j1, v.a, v.j2)
        return v

    def entry(self, leaf, side, c, place, *rest):
        """An entry by any split of the card. The last tick has one side, although the tick before it had two."""
        if leaf.shape[1] == c.size:
            return leaf(side * (leaf.shape[0] // side.size) + place, c, *rest)
        if leaf.shape[1] < c.size:
            half, own = variables(its_half=c.size // leaf.shape[1], card_of_its_half=leaf.shape[1])
            return (tie(c, (half, own)) * self.entry(leaf, half, own, place, *rest)).sum(half, own)
        return leaf(place, (side, c), *rest)

    def one_sided(self, t):
        return self.axes(t).side is not self.axes(t, True).side

    @cache
    def in_columns(self, t, leaf):
        """The leaf as its tick has it."""
        if not self.one_sided(t):
            return leaf
        w, (*_, row, lane) = self.axes(t, True), own_variables(leaf)
        return define(leaf.name, [w.p, w.c, row, lane], self.entry(leaf, w.side, w.c, w.p.aff, row, lane))

    def by_sides(self, t, leaf):
        """The other way."""
        v = self.axes(t)
        return (
            define(
                leaf.name,
                v.all,
                (tie(v.p, (v.side, v.place)) * leaf(v.place, (v.side, v.c), v.row, v.lane)).sum(v.side, v.place),
            )
            if self.one_sided(t)
            else leaf
        )

    def show_by_parts(self, claim, parts, **how):
        """Shows the claim at these digits of its free variables."""
        fine = self.show(Claim(t.at(parts) for t in claim.terms), **how)
        return self.show(
            claim, adding=[(fine, -product(tie(*pair) for pair in parts.items()).sum(*sum(parts.values(), ())))]
        )

    # References

    def near(self, t):
        return self.nears[t]

    def same(self, t):
        return rules.same(self.reference(t), self.near(t), self.axes(t).all)

    def reference(self, t):
        if t not in self.references:
            self.references[t] = self.coded_table(t).T if t.coded else with_rows(bits := self.hashed_bits(t), t.R)
            if not t.coded:
                self.show(
                    is_bit(self.references[t](*self.axes(t).all)),
                    by=[self.references[t], is_bit(bits(*own_variables(bits)))],
                )
        return self.references[t]

    def hashed_rows(self, t):
        """The copy of a tick's hashed tables has the rows of the widest, so the references have them too."""
        return max(
            other.R for other in self.tick_of[t].tables if type(other.words) is type(t.words) and not other.coded
        )

    def compared(self, t):
        """The reference, with all rows in which the near matrix is compared with it."""
        return with_rows(self.hashed_bits(t), self.hashed_rows(t)) if t.words and not t.coded else self.reference(t)

    @cache
    def coded_table(self, t):
        v = self.axes(t)
        T = Leaf(t.name, (x.size for x in v.all))
        T.words = self.hashed_bits(t)
        claims = *all_of(own := self.entry_claims(t, T)), self.spelling(
            t, partial(T, v.p, v.c), partial(T.words, v.p, v.c)
        )
        table = Table(
            T,
            List([v.p]),
            List(v.all[1:]),
            List(List(c.terms) for c in claims),
            List(),
            props([*self.choice_rules, rules.FORMAT]),
            List(own.forms),
        )
        self.tables[table] = None
        self.ghost(T, ("isRef", table), [T.words])
        self.infer(rules.refBits(table))
        return table

    def coded_setting(self, t, M, C, spelled):
        """C has the entry rules and the claim that it spells the words that M picks, so it is the reference there."""
        table, own, d = self.coded_table(t), self.entry_claims(t, C), Var("d", C.shape[0])
        rule = self.setting_rule(table, M, C, d, [], dict(zip(table.inner, own.forms)))
        once = self.one_hot(M)[1:2] if M else []
        for need, claim in zip(rule.needs[len(table.rests[0]) + 1 :], (*all_of(own), spelled)):
            self.show(need, by=once, adding=[(claim, -ONE, {Var("p", d.size): d})])
        return self.infer(rule)[0]

    # Entry rules

    @cache
    def stack(self, t, side):
        """The coefficients and constants of one form of each pair. A copy with planes of zeros extends its source's."""
        forms, source = [pair[side] for pair in pairs_of(t)], getattr(getattr(t, "whole", None) or t, "source", None)
        if not (source and source.width < t.width):
            return self.numbers(
                [f.get(i, 0) for f in forms for i in range(t.width)], (len(forms), t.width)
            ), self.numbers(f.get(None, 0) for f in forms)
        (rule, plane), more, coefs, c0 = (
            variables(rule=len(forms), plane=t.width),
            list(enumerate(forms))[len(pairs_of(source)) :],
            [],
            [],
        )
        if source.rules:
            (r, q), old = variables(r=len(pairs_of(source)), q=source.width), self.stack(source, side)
            coefs, c0 = [(tie(rule, r) * tie(plane, q) * old[0](r, q)).sum(r, q)], [(tie(rule, r) * old[1](r)).sum(r)]
        return (
            define(
                "numbers",
                [rule, plane],
                *coefs,
                *(c * tie(rule, n) * tie(plane, i) for n, f in more for i, c in f.items() if i is not None),
            ),
            define("numbers", [rule], *c0, *(f[None] * tie(rule, n) for n, f in more if None in f)),
        )

    @cache
    def entry_claims(self, t, leaf):
        """The entry rules are claims on two stacks of forms."""
        (p, c, row, lane), used, forms = own_variables(leaf), t.slots * t.width, []
        for side in range(2 * bool(t.rules)):
            (rule, slot, plane), (coefs, c0) = variables(
                rule=len(pairs_of(t)), slot=t.slots, plane=t.width
            ), self.stack(t, side)
            forms.append(
                define(
                    f"forms of {leaf}",
                    [p, c, rule, slot, lane],
                    (coefs(rule, plane) * leaf(p, c, (slot, plane), lane)).sum(plane),
                    c0(rule),
                )
            )
            forms[-1].coefs, forms[-1].c0 = coefs, c0
        own = [Claim(product(f(p, c, k, slot, lane) for f in forms) for k in ks) for _, ks in rule_groups(t)]
        return SimpleNamespace(
            bits=is_bit(leaf(p, c, row, lane)),
            forms=forms,
            rules=own,
            dead=[],
            live=None,
            zeros=[equal(leaf(p, c, used + Var("unused", t.R - used), lane))] if used < t.R else [],
        )

    def inherit(self, t, leaf, copy, values, more=()):
        """The leaf is a part of the copy, laid out as t. values(g, rule, slot, lane) gives its form in terms of the copy's form g."""
        own, theirs = self.entry_claims(t, leaf), self.entry_claims(copy, self.near(copy))
        self.show(own.bits, by=[leaf, theirs.bits])
        for claim in own.zeros:
            self.show(claim, by=[leaf, *theirs.zeros])
        by = [leaf, *(x for g in theirs.forms for x in (g.coefs, g.c0) if x.claim)]
        alike = [
            self.show(equal(f.claim.terms[0], values(g, *f.claim.free[2:])), by=[f, g, *by])
            for f, g in zip(own.forms, theirs.forms)
        ]
        for claim in own.rules:
            self.show(claim, by=[*alike, *more, *theirs.rules])
