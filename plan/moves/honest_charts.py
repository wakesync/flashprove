# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's copies of tables with exact rules, their second entries, and the totals of blocks. See spec/PROTOCOL.md, section 8.

The witness is promised to have |psi| <= 1/2 everywhere, and a second entry for each prescribed one.
"""

from functools import cache, cached_property, partial
from types import SimpleNamespace

from plan.moves import fields, rules
from plan.moves.charts import with_own_limbs
from plan.moves.fields import half, ints, ranged, two
from plan.moves.honest import fresh, placed
from plan.moves.rules import is_bit
from plan.moves.syntax import EXACT, ONE, Claim, Leaf, List, Var, aff, define, equal, in_field, tie, variables
from plan.moves.tables import all_of, own_variables
from plan.moves.tensors import children, leaves_of, natural_axes
from plan.tensors import Form, Table, Tensor, Term, Virtual, size


def strict(psi):
    return ranged([2 * psi], -1, 1)


def either(first, second):
    try:
        return first()
    except ValueError:
        return second()


class HonestCharts:
    @cached_property
    def true_psi(self):
        """By site of second entries: a term that is fixed before their root, and the claims that turn the near matrix's psi into it."""
        return {}

    @cache
    def laid(self, *args):
        return super().laid(*args)

    def restated(self, x, body, by, expand=0):
        self.reverse[x.said] = lambda claim=x.said: self.reason(claim, [x.said, *by], expand=expand)()
        return super().restated(x, body, by, expand)

    def lays(self, t):
        if t.on_copy:  # The witness is the near matrix.
            T, X = (self.natural(t, leaf(t.handle)) for leaf in (self.reference, self.near))
            h = t.handle if t.abreast == size(t.slots) else self.relaid(t.handle, t.shape[2] * t.abreast)
            self.origins |= {T: X} | dict(zip(*(self.entry_claims(h, leaf).forms for leaf in (T, X))))
        if t.aside and not self.picks:  # No draw precedes it.
            self.reference(t.handle).at_first = True
        return super().lays(t) or t.aside

    # The witness's second entries

    @cache
    def seconds(self, copy):
        t, beside = copy.source, copy.beside
        u = Table(
            t.name + "/second",
            t.card,
            *natural_axes(t),
            t.lanes,
            {name: len(planes) for name, planes in beside.fields.items()},
        )
        u.handle, u.longs = self.relaid(beside.handle, size(u.slots)), []
        self.references[u.handle] = Leaf(u.name, (*self.natural(t, self.near(t.handle)).shape[:2], u.handle.R, 32))
        return u

    @cache
    def everywhere(self, copy, a):
        """A copy's tensor at all places of its source."""
        t, u = copy.source, self.seconds(copy)
        if isinstance(a, Form):
            return (t if a.table is copy else u).form(a.coefs, a.c0)
        if isinstance(a, Virtual) and a.site.table is copy:
            return next(source for source, own in self.chart(t).meaning.values() if own is a)
        x = Tensor(
            t.axes,
            [
                Term(coef, tuple((self.everywhere(copy, leaf), t.axes) for leaf, _ in factors))
                for coef, factors in getattr(a, "definition", a).terms
            ],
        )
        return Virtual(f"{u.name}/{a.site.name.split('/')[-2]}/{a.role}", x, t.axes) if isinstance(a, Virtual) else x

    def named(self):
        yield from super().named()
        for copy in getattr(self.F, "exact_copies", ()):
            u = self.seconds(copy)
            W, plane, names = self.reference(u.handle), Var("its plane", u.width), self.naming(u.axes)
            halved = names | {u.card: self.halves(W)}
            yield self.line(
                None, "table", u.name, W, halved, self.bit_of_table(u, halved, plane).fs[0].args, ("plane", plane)
            )
            seen = set()
            for x in u.longs:
                site, role = x.of.name.removesuffix("~").rsplit("/", 1)
                yield self.line(
                    None,
                    "long",
                    f"{site}{'2' * (x.of.name in seen)}/{role}",
                    x.of,
                    names,
                    x(*names.values()).fs[0].args,
                )
                seen.add(x.of.name)

    def chart_rule(self, t, terms, views, M=None):
        """As setting() has it."""
        p = self.axes(t.handle).p
        d = Var("its draw", M.shape[0] if M else p.size)
        return Claim(
            rules.copied(SimpleNamespace(T=None, ps=[p], inner=views), (ints(M) if M else tie)(d, p), views, d, terms)
        )

    def is_loose(self, t):
        """The witness meets the chart's strict rules too, with the leaves chart.true."""
        super().is_loose(t)
        chart, X, lay, v, is_cut = (
            self.chart(t),
            self.near(t.handle),
            self.layout(t),
            self.laid_axes(t.handle),
            t.abreast != size(t.slots),
        )
        [copy] = (x for x in self.F.exact_copies if x.source is t)
        W, (p, c, slot, lane), j2 = (
            self.reference((u := self.seconds(copy)).handle),
            lay.vs,
            self.cut_anew(t)[1:2] * is_cut,
        )
        d, row = Var("its draw", v.p.size), Var("row", v.slot.size * u.width)
        second = define(u.name, [v.p, c, row, v.lane], *placed([v.p], [(p, *j2)], entry := W(p, c, (*j2, row), v.lane)))
        self.holds(is_bit(second(*own_variables(second))), [second, is_bit(W(*own_variables(W)))])
        parts = {y: self.laid(t, self.long(self.everywhere(copy, chart.meaning[y.of][1])), y) for y in chart.longs}
        chart.true, natural = (
            {ints(a): ints(b) for a, b in zip(chart.own, tables)} for tables in ((X, second), (self.natural(t, X), W))
        )
        chart.true |= parts
        natural |= {y: z.natural for y, z in parts.items()}
        promised, card, at = (
            all_of(self.entry_claims(u.handle, W)),
            {self.var(t.card): lay.names[t.card]},
            {slot: (*j2, v.slot), lane: v.lane},
        )
        with in_field(EXACT):
            anew = [
                self.same_entries(second((p, *j2), c, row, v.lane), entry, [second]),
                *([*parts.values(), self.planes_cut_anew(t, X)] if is_cut else []),
            ]
            for terms, most, (_, a) in chart.exact[2]:
                if most:
                    N, index = natural[y := terms[0].leaves[0]], {x: aff(lay.digits.get(x, x)) for x in lay.vs}
                    promised.append(strict(*self.exact_tensor(self.everywhere(copy, a.psi))))
                    small = self.restate(promised[-1], 2 * N(*index.values()), [N], values=card)
                    for x, digits in lay.digits.items():
                        small = self.restate(small, 2 * N(*(index := index | {x: x}).values()), [], x, digits)
                    self.restate(small, 2 * parts[y](v.p, c, v.slot, v.lane), anew, v.p, (p, *j2), at)
                    continue
                if isinstance(a := self.everywhere(copy, a), Virtual):
                    u.longs.append(self.long(a))
                said, read = (
                    (self.long(a).said, children(a))
                    if isinstance(a, Virtual)
                    else (self.exact_claim(a), leaves_of(a.terms))
                )
                forms = [self.long(f).said for f in read if isinstance(f, Form)]
                promised += (said, *forms)
                first = Claim(
                    with_own_limbs(rules.renamed(term, natural)).at({v.p: p, v.slot: slot, v.lane: lane})
                    for term in terms
                )
                self.show_by_parts(
                    first, lay.digits, by=[*forms, *map(natural.get, parts)], adding=[(said, -ONE, card)]
                )
                self.show_by_parts(
                    self.chart_rule(t, terms, chart.true), {d: (p, *j2)}, by=anew, adding=[(first, -ONE, at)]
                )
        self.promised |= dict.fromkeys(promised)

    # Copies

    def lay_seconds(self, copy, M):
        """Returns the equations that unfold their near matrix."""
        t, h, u = copy.source, copy.beside.handle, self.seconds(copy)
        v, T, W, is_cut = self.axes(t.handle), self.reference(h), self.reference(u.handle), t.abreast != size(t.slots)
        (p, q, k), j2 = variables(source=W.shape[0], q=copy.handle.places, k=u.width), self.cut_anew(t)[1:2] * is_cut
        place, slot = ((v.side, v.slot, q), ()) if is_cut else ((v.side, q), (v.slot,))
        same = self.same(h)
        p_of_T = Var("p", T.shape[0])
        pick, hot, own, known = (
            M((v.side, q), (p, *j2)).sum(p, *j2),
            self.one_hot(M)[:2],
            self.entry_claims(h, T),
            self.entry_claims(u.handle, W),
        )
        made = self.makes(
            T,
            vs := fresh(*T.shape),
            *placed(vs, [place, v.c, (*slot, k), v.lane], pick.inside(W(p, v.c, (*j2, v.slot, k), v.lane))),
        )
        for claim in own.bits, *own.zeros:
            self.holds(claim, [*made, *hot, known.bits])
        forms = [
            self.holds(
                equal(f(place, v.c, n, slot, v.lane), pick.inside(g(p, v.c, n, (*j2, v.slot), v.lane))),
                [f, g, *made, *hot],
            )[0]
            for f, g in zip(own.forms, known.forms)
            for n in f.claim.free[2:3]
        ]
        for claim, rule in zip(own.rules, known.rules):
            fine = self.holds(Claim(x.at({p_of_T: place}) for x in claim.terms), [*forms, *hot, rule])
            self.holds(claim, adding=[(*fine, -tie(p_of_T, place).sum(*place))])
        return [(same, 1), *made]

    def setting(self, t, copy, tables, M, by):
        """Each of a copy's leaves is the witness's at the drawn places, so its rules hold."""
        *_, d = found = super().setting(t, copy, tables, M, by)
        if not M:
            return found
        chart, v, lay, picked = self.chart(t), self.laid_axes(t.handle), self.layout(copy), []
        parts = {y: self.laid(copy, self.long(chart.meaning[y.of][1]), y) for y in chart.longs}
        views, pick, rest = (
            parts | {ints(a): ints(b) for a, b in zip(chart.own, tables)},
            ints(M)(d, v.p).sum(v.p),
            (v.c, v.slot, v.lane),
        )
        X, second = (chart.true[ints(x)].of for x in chart.own[:2])
        for C, source, how in zip(
            tables,
            (X, second),
            (
                [*self.is_gathered(copy.handle), (self.same(t.handle), 1), *self.trimmed(t.handle)],
                [second, *self.lay_seconds(copy, M)],
            ),
        ):
            [claim] = self.holds(
                rules.picked(C, M(d, v.p), source, d, v.p, own_variables(C)[1:]),
                [*{C} - {self.near(copy.handle)}, *how],
            )
            bounds = [self.are_bits(C), self.are_bits(source), rules.within(M, 0, 1)]
            with in_field(EXACT):
                picked += self.by_rule(fields.lift(claim, bounds))
        hot, card, spread = (
            self.one_hot(M)[:2],
            self.var(copy.card),
            dict(zip((d, v.slot, v.lane), lay.digits.values())),
        )
        by_halves = tie(card, lay.halves).sum(*lay.halves)

        def drawn_psi(a, y):
            [psi], entry = self.exact_tensor(a.psi), chart.true[y](v.p, *rest)
            with in_field(EXACT):
                [small] = self.by_rule(fields.rangedPick(strict(entry)[1], M, d, v.p))
                true = self.let(
                    "drawn psi", vs := self.vars(copy.axes), by_halves.inside(pick.inside(entry).at(spread))
                )
                self.restate(small, 2 * true(*vs), [true], card, lay.halves, spread)
                return true(*vs), self.holds(
                    equal(psi, true(*vs)),
                    [true, parts[y]],
                    [(equal(parts[y](d, *rest), pick.inside(entry)), -by_halves, spread)],
                )

        with in_field(EXACT):
            picked += (self.by_rule(fields.lift(claim, bounds[2:]))[0] for claim in hot)
            for terms, most, (_, a) in chart.exact[0] + chart.exact[2]:
                own, known = self.chart_rule(t, terms, views, M), (
                    self.chart_rule(t, terms, chart.true),
                    pick,
                    {Var("its draw", v.p.size): v.p},
                )
                if most:
                    self.true_psi[a] = drawn_psi(a, terms[0].leaves[0])
                elif isinstance(a, Virtual):
                    y = terms[0].leaves[0]
                    picked = picked + self.holds(
                        equal(parts[y](d, *rest), pick.inside(chart.true[y](v.p, *rest))), picked, [(own, -ONE), known]
                    )
                else:
                    self.holds(own, picked, [(known[0], -pick, known[2])])
                    below = *(self.long(x, False) for x in chart.given.values()), *(
                        self.long(f) for f in leaves_of(a.terms) if isinstance(f, Form)
                    )
                    self.holds(
                        self.exact_claim(a),
                        [*parts.values(), *(y.natural for y in chart.given), *below, *by],
                        [(own, -by_halves, spread)],
                    )
        return found

    # Blocks

    def room_of(self, psi):
        """The leaf 1/4 - psi^2. The kernel bounds it from psi's limbs, read as twice psi."""
        [x], u = psi.leaves, self.let("room", list(psi.free), half(2), -psi * psi)
        with in_field(EXACT):
            twice = self.doubled(x, params := x.let.params)
            self.restate(strict(psi), twice.terms[0], [twice])
        u.range = *twice.terms[0].leaves, params, -1, 1
        return u

    @cache
    def totals(self, rule):
        [(total, axes)], rooms, by, apart = rule.terms[0].factors, {}, [], []
        form, *powers = leaves_of(total.definition.terms)
        g = (size(form.table.slots + form.table.lanes) - 32) // 2
        for site, link in zip(rule.sites, (x for x in leaves_of(rule.terms) if hasattr(x, "per_block")), strict=True):
            near = bool(site.table.on_copy)
            if site in self.true_psi:
                psi, same = self.true_psi[site]
            else:
                [psi], same = self.exact_tensor(site.psi, near), (
                    [] if near else [(x, 1) for x in self.exact_to_near(site.psi)]
                )
                assert psi.leaves[0].g <= g
                self.promised[strict(psi)] = None
            rooms[u] = (self.exact_tensor(link)[0] * (u := self.room_of(psi))(*psi.free)).sum(*self.vars(site.axes[1:]))
            by += (u, *same)
            [own] = self.exact_tensor(site.psi)
            with in_field(EXACT):
                apart.append(
                    (
                        *(self.holds(equal(u(*psi.free), half(2), -own * own), [u, *same]) if own != psi else [u.said]),
                        -self.exact_tensor(link)[0].sum(*self.vars(site.axes[1:])),
                    )
                )
        N, vs, j = (
            self.natural(t := form.table, self.reference(t.handle)),
            List(map(self.var, axes)),
            Var("its bit", size(t.slots + t.lanes)),
        )
        with in_field(EXACT):
            [fits] = self.by_rule(
                fields.reached(list(rooms.values()), 0, 2**32 - 1, [], [u.range for u in rooms], rooms)
            )
            bits, spelling = fields.digits("bits of totals", vs, fits, j.size - 32, 1, j)
        names, digits = self.naming(t.axes, {t.card: self.halves(N)}), self.vars(t.slots + t.lanes)
        entry, value = self.bit_of_table(t, names, 0, False), bits(*map(names.get, axes), digits)
        made = self.makes(N, index := fresh(*N.shape), *placed(index, entry.fs[0].args, value))
        self.holds(is_bit(N(*own_variables(N))), [*made, *self.by_rule(rules.withinBits(bits, [*vs, j]))])
        [laid] = self.holds(equal(entry, value), made)
        with in_field(EXACT):
            spelled, _ = self.by_rule(spelling)
            more = self.law([], [equal(*self.exact_tensor(x), two(n * i)) for x, n, i in zip(powers, (32, 1), digits)])
            more = [
                *more,
                self.long(total),
                self.long(form),
                (self.same_integers(t), 1),
                *self.by_rule(fields.alike(laid)),
            ]
            [claim], adding = (
                self.holds(self.exact_claim(rule), by + more, adding := [(spelled, -half(j.size - 32))]),
                adding + apart,
            )
        self.truths[claim] = partial(
            either, self.truths[claim], self.reason(claim, more, adding)
        )  # A short last block may be counted in two ways.
        return super().totals(rule)
