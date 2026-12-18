# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Blocks of squares, and the settings of tables with exact rules: loose ones for a near matrix, strict ones for a copy (spec/SECURITY.md, 4.5)."""

from functools import cache, cached_property
from types import SimpleNamespace

from plan.moves import fields, rules
from plan.moves.descent import reach
from plan.moves.fields import Let, Long, dyadic, ints
from plan.moves.longs import SLACK, Longs
from plan.moves.statement import all_of
from plan.moves.syntax import EXACT, ONE, Claim, List, Var, above, aff, define, equal, in_field, some, tie, variables
from plan.moves.tensors import children, leaves_of
from plan.moves.tables import own_variables
from plan.tensors import Form, Virtual, size

NOWHERE = Var("no place", 1)


def with_own_limbs(term):
    return term._replace(fs=tuple(f.leaf(*f.args[:-2]).fs[0] if isinstance(f.leaf, Long) else f for f in term.fs))


class Charts(Longs):
    def restate(self, x, term, by, d=NOWHERE, digits=(), values={}):
        """The term has the range of the debt x, at these values."""
        values = {v: aff(a) for v, a in values.items()}
        n = above([*term.vars, *digits, *Claim(x[1].terms).free])
        return self.infer(fields.restate(x[1], [term], d, list(digits), values, n), by=by)[0]

    def same_entries(self, a, b, by):
        with in_field(None):
            claim = self.show(equal(a, b), by)
        return self.infer(fields.alike(claim))[0]

    # Squares

    @cache
    def totals(self, rule):
        """By block, with the definitions and bounds that show them to be natural numbers."""
        [(total, (card, *axes))], b = rule.terms[0].factors, Var("its block", size(rule.axes[1:]))
        x, vs, card = self.long(total), self.vars(axes), self.var(card)
        flat = self.let("totals", [card, b], (tie(b, vs) * x(card, *vs)).sum(*vs))
        [form], [on, words, bits] = (a for a in leaves_of(total.definition.terms) if a.reads), x.let.body[0].leaves
        self.natural_claims(form.table, self.near(form.table.handle))
        bounds = [
            self.are_bits(on.reads[0].of),
            *self.law([], [rules.within(words.of, 0, 2**64 - 1), rules.within(bits.of, 0, 2**31)]),
        ]
        with in_field(EXACT):
            claim = words.in_limbs(Var("its limb", words.n), i := Var("i", words.shape[0]))
        return (
            flat,
            vs,
            bounds,
            [
                SimpleNamespace(claim=claim, let=Let(words.of, List([i]), words.n, words.g, List([-claim.terms[1]]))),
                on,
                x,
                flat,
            ],
        )

    def from_squares(self, rule, site):
        t, (flat, blocks, bounds, longs), (first, count) = site.table, self.totals(rule), rule.sites[site]
        [psi], card, by = self.exact_tensor(site.psi), self.var(t.card), [flat]
        if t.block:
            block, entry, vs, quarters = (
                aff(self.vars(a for a in t.place + t.slots if a not in t.block)),
                psi,
                self.vars(t.block),
                SLACK**2 * ONE,
            )
        else:
            places, others, per = (
                self.vars(t.place),
                self.vars(t.slots + t.lanes),
                4 * SLACK**2 // size(t.slots + t.lanes),
            )
            block, low, x, q = variables(its_own_block=count, low=per, x=count * per, q=size(t.place))
            G, used = self.let("by blocks", [card, x, *others], (tie(x, places) * psi).sum(*places)), define(
                "used", [x], tie(x, q).sum(q)
            )
            bounds = bounds + self.infer(rules.withinBy(used, [x], [-used.claim.terms[1]], [], 0, 1))
            entry, vs, quarters = (
                G(card, (block, low), *others),
                (low, *others),
                (SLACK**2 // per * ints(used)((block, low))).sum(low),
            )
        with in_field(EXACT):
            if not t.block:
                whole = G(card, x, *others)
                by += (
                    self.show(equal(whole * whole, (tie(x, places) * psi * psi).sum(*places)), [G]),
                    *self.infer(fields.lift(used.claim, bounds[-1:])),
                )
            made = fields.squares(
                [dyadic(rule.terms[0].coef) * flat(card, first + block), -quarters],
                entry,
                list(vs),
                SLACK,
                bounds,
                longs,
            )
            self.show(made.needs[0], by, [(self.exact_claim(rule), -tie(first + block, blocks).sum(*blocks))])
            [small] = self.infer(made)
            if not t.block:
                self.restate(self.restate(small, whole, [], x, (block, low)), psi, [G], values={x: places})

    # Settings

    def planes_cut_anew(self, t, X):
        (p, c, _, lane), (_, j2, slot), plane = self.layout(t).vs, self.cut_anew(t), Var("its plane", t.width)
        return self.same_entries(
            X((p, j2), c, (slot, plane), lane), self.natural(t, X)(p, c, (j2, slot, plane), lane), [self.natural(t, X)]
        )

    def setting(self, t, x, tables, M, by):
        """The tables, with the parts of x (t itself, or its copy), meet the chart's rules. Returns what the kernel's rule needs, its list
        of leaves, and the variable d of the tables' places."""
        chart, strict, v, lay = self.chart(t), x is not t, self.laid_axes(t.handle), self.layout(x)
        d, kinds, needs = Var("its draw", tables[0].shape[0]), (0, 1 + strict), []
        entries = [
            self.entry_claims(h, X)
            for h, X in zip((t.handle, self.relaid(x.beside.handle, v.slot.size) if strict else None), tables)
        ]
        leaves = dict(zip(chart.own, tables)) | {
            f: entries[at[1]].forms[at[0]] for f, at in chart.meaning.items() if type(at[1]) is int and at[1] <= strict
        }
        parts = {y: self.laid(x, self.long(a), y) for y in chart.longs if (a := chart.meaning[y.of][strict])}
        views, plain = parts | {ints(a): ints(b) for a, b in zip(chart.own, tables)}, SimpleNamespace(
            T=None, ps=[v.p], inner=leaves
        )
        for terms, claim in zip(
            chart.plain[0] + chart.plain[2] * strict, [claim for own in entries for claim in all_of(own)], strict=True
        ):
            needs.append(
                self.show(
                    Claim(rules.copied(plain, (M or tie)(d, v.p), leaves, d, terms)),
                    self.one_hot(M)[1:2] if M else [],
                    [(claim, -ONE, {Var("p", d.size): d})],
                )
            )
        pick, exact, (p, c, slot, lane) = (
            (ints(M) if M else tie)(d, v.p),
            SimpleNamespace(T=None, ps=[v.p], inner=views),
            lay.vs,
        )
        cut = x.abreast != size(x.slots) and self.cut_anew(t)
        index, spread = {self.var(x.card): lay.names[x.card]}, dict(zip((d, v.slot, v.lane), lay.digits.values()))
        natural = (
            {y: z.natural for y, z in parts.items()}
            | {y: y.natural for y in chart.given}
            | {ints(chart.own[0]): ints(self.natural(x, tables[0]))}
        )
        with in_field(EXACT):
            by = [*natural.values()][:-1] + [self.long(a, False) for a in chart.given.values()] + by
            anew = [*parts.values(), *chart.given, self.planes_cut_anew(t, tables[0])] if cut else []
            for terms, most, pair in (item for k in kinds for item in chart.exact[k]):
                need, a = Claim(rules.copied(exact, pick, views, d, terms)), pair[strict]
                if most:
                    N, small, at = (
                        natural[terms[0].leaves[0]],
                        self.small(a),
                        {u: aff(lay.digits.get(u, u)) for u in lay.vs},
                    )
                    small = self.restate(small, N(*at.values()), [N], values=index)
                    for u, digits in lay.digits.items():
                        small = self.restate(small, N(*(at := at | {u: u}).values()), [], u, digits)
                    how = (
                        (anew, d, (p, cut[1]), {slot: (cut[1], v.slot), lane: v.lane})
                        if cut
                        else (by, NOWHERE, (), {p: d, slot: v.slot, lane: v.lane})
                    )
                    needs.append(self.restate(small, *need.terms, *how))
                    continue
                said, read = (
                    (self.long(a).said, children(a))
                    if hasattr(a, "role")
                    else (self.exact_claim(a), leaves_of(a.terms))
                )
                how = dict(by=[*by, *(self.long(f) for f in read if isinstance(f, Form))], adding=[(said, -ONE, index)])
                if cut:
                    first = Claim(
                        with_own_limbs(rules.renamed(u, natural)).at({v.p: p, v.slot: slot, v.lane: lane})
                        for u in terms
                    )
                    self.show_by_parts(first, lay.digits, **how)
                    self.show_by_parts(
                        need, {d: (p, cut[1])}, by=anew, adding=[(first, -ONE, {slot: (cut[1], v.slot), lane: v.lane})]
                    )
                else:
                    self.show_by_parts(need, spread, **how)
                needs += self.infer(fields.nought(False, need))
        return (
            [*needs, chart.single],
            [(leaves | {y.of: z.of for y, z in parts.items()}).get(y, tables[0]) for y in chart.own],
            d,
        )

    @cached_property
    def outs(self):
        return {}

    def is_loose(self, t):
        chart, T, X, p = self.chart(t), self.reference(t.handle), self.near(t.handle), self.axes(t.handle).p
        needs, more, d = self.setting(t, t, [X], None, [])
        own = SimpleNamespace(T=ints(T), ps=[p], inner=[])
        with in_field(EXACT):
            gives = [
                Claim(
                    [
                        *rules.copied(own, tie(d, p), {}, d, terms),
                        *(-u for u in rules.copied(own, tie(d, p), {ints(T): ints(X)}, d, terms)),
                    ]
                )
                for terms in chart.outs
            ]
        self.because(needs, gives, ("exact", "none", ("loosely", T, chart.words, chart.outer, more, d)))
        self.outs.update((form, (claim, terms, d)) for form, claim, terms in zip(chart.shared, gives, chart.outs))

    @cache
    def out(self, t, form):
        """The form is the same on the reference and on the near matrix."""
        (claim, terms, d), lay, v, tables = (
            self.outs[form],
            self.layout(t),
            self.laid_axes(t.handle),
            [self.reference(t.handle), self.near(t.handle)],
        )
        (p, _, slot, lane), at, (old, new) = (
            lay.vs,
            (d, v.slot, v.lane),
            (self.long(form, near) for near in (False, True)),
        )
        with in_field(EXACT):
            if t.abreast != size(t.slots):
                both = Claim(
                    sign * rules.renamed(u, {ints(tables[0]): ints(self.natural(t, X))}).at({v.p: p, v.slot: slot})
                    for sign, X in zip((1, -1), tables)
                    for u in terms
                )
                j2, at = self.cut_anew(t)[1], (p, slot, v.lane)
                claim = self.show_by_parts(
                    both,
                    {slot: (j2, v.slot)},
                    by=[self.planes_cut_anew(t, X) for X in tables],
                    adding=[(claim, -ONE, {d: (p, j2)})],
                )
            index, around = self.naming(form.axes).values(), tie(self.var(t.card), lay.halves).sum(*lay.halves)
            return self.show(
                equal(old(*index), new(*index)), [old, new], [(claim, -around, dict(zip(at, lay.digits.values())))]
            )

    def is_strict(self, copy):
        t, h, beside = copy.source, copy.handle, copy.beside
        chart, M, C, X, lay, v = (
            self.chart(t),
            self.drawn(h),
            self.as_source(h),
            self.near(h),
            self.layout(copy),
            self.axes(t.handle),
        )
        picks, (side, c), q = self.drawing(copy), (v.side, v.c), Var("q", h.places)
        self.natural_claims(beside, self.near(beside.handle))
        old, (p, row, k, plane) = self.natural(beside, self.near(beside.handle)), variables(
            p=C.shape[0], row=v.slot.size * beside.width, k=beside.width, its_plane=t.width
        )
        place, slot = ((side, v.slot, q), 0) if t.abreast != size(t.slots) else ((side, q), v.slot)
        entry = old(place, c, aff(slot) * k.size + k, v.lane)
        second = define(
            beside.name,
            [p, c, row, v.lane],
            (tie(p, (side, q)) * tie(row, (v.slot, k)) * entry).sum(side, q, v.slot, k),
        )
        own, theirs = self.entry_claims(self.relaid(beside.handle, v.slot.size), second), self.entry_claims(
            beside.handle, old
        )
        self.show_by_parts(own.bits, {p: (side, q), row: (v.slot, k)}, by=[second, theirs.bits])
        forms = [
            self.show(equal(f((side, q), c, rule, v.slot, v.lane), g(place, c, rule, slot, v.lane)), [f, g, second])
            for f, g in zip(own.forms, theirs.forms)
            for rule in f.claim.free[2:3]
        ]
        for claim in own.rules:
            self.show_by_parts(claim, {p: (side, q)}, by=[*forms, *theirs.rules])

        def is_part(a):
            return getattr(a, "site", None) in copy.sites + beside.sites

        sums = [*(site.S for site in copy.sites if hasattr(site, "S")), *copy.exact_rules]
        drawn = reach(
            leaves_of([term for a in sums for term in a.terms]),
            lambda a: isinstance(a, Virtual) and a.name.endswith("/copy/distance"),
        )
        read = {a: None for x in (*sums, *(a.definition for a in drawn)) for a in leaves_of(x.terms)}
        opened = reach(
            [a for x in chart.given.values() for a in leaves_of(x.definition.terms)],
            lambda a: isinstance(a, Virtual) and a not in read,
        )
        with in_field(EXACT):
            by = [
                (*self.infer(fields.lift(claim, [rules.within(M, 0, 1)])), *how)
                for claim, *how in (x if type(x) is tuple else (x, 0) for x in picks)
            ]
            by += self.same_entries(
                C((side, q), c, (v.slot, plane), v.lane), X((side, q), c, v.slot * h.width + plane, v.lane), [C]
            ), self.same_entries(second((side, q), c, (v.slot, k), v.lane), entry, [second])
            by += [*chart.given, *map(self.long, drawn), *(self.long(a, False) for a in opened)]
            by += (
                self.exact_congruence(a, self.ticking)
                for a in read
                if a.reads & self.ticking
                and not (is_part(a) or a in drawn or isinstance(a, Form) and a.table in (copy, beside))
            )
        needs, more, d = self.setting(t, copy, [C, second], M, by)
        T, number = chart.own[0], len(chart.outer) + len(more)
        gives = [rules.picked(C, M(d, v.p), T, d, v.p, own_variables(T)[1:])]
        self.because(
            needs, gives, ("exact", "none", ("strictly", T, chart.words, chart.outer, [*more, M], some(number), d, v.p))
        )
        self.show(self.is_copy(h), adding=[(*gives, -ONE, {d: Var("d", d.size)})])
