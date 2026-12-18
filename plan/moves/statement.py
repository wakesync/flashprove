# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a function says to the kernel: its rules, which are the goals, and its prescribed tables (plan/function.py, copies.py)."""

from functools import cache
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.descent import Descent
from plan.moves.syntax import (
    LEVEL,
    ONE,
    Claim,
    Leaf,
    List,
    Table,
    Var,
    View,
    aff,
    define,
    equal,
    props,
    some,
    tie,
    variables,
    volume,
)
from plan.moves.tables import all_of
from plan.moves.tensors import LIMB, Tensors, children, flat_index, in_limbs, leaves_of, live, natural_axes, plain
from plan.bounds import narrowed
from plan.tensors import Form, size

IN_BOOK, IN_MATRIX = 32 * LEVEL, 64 * LEVEL  # These shifts keep a place's variables apart from all others.


class Statement(Descent, Tensors):
    def run(self):
        """The goals also hold the definitions of all that they read, down to tables and weights."""
        super().run()
        return self.add_definitions()

    def add_definitions(self):
        read = [
            leaf
            for x in self.goals
            for leaf in (
                x.leaves
                if isinstance(x, Claim)
                else (
                    Claim(x[1].terms).leaves
                    if x[0] == "ranged"
                    else x[1:2] if x[0] in ("within", "among", "rowsAmong") else ()
                )
            )
        ]
        read += [self.leaf(a, False) for a in self.integers] + [x.leaves[0] for *_, x in self.named_words()]
        ends = [
            *self.references.values(),
            *map(self.spoken_of, getattr(self.F, "tables", ())),
            *map(self.leaf, self.all_advice),
        ]
        self.goals.update(dict.fromkeys(definitions(read, ends)))
        return self

    @property
    def integers(self):
        return [
            a
            for a in getattr(self.F, "stores", ())
            if not (a.array.buffer.exact or any(getattr(t, "on_copy", None) for t in a.reads))
        ] + [a for a, _ in getattr(self.F, "compared", ()) if a.name.endswith("/plus")]

    def spoken_of(self, t):
        return self.spoken.get(t) or self.natural(t, self.reference(t.handle))

    def line(self, table, kind, name, leaf, names, args, *more):
        axes = [
            pair
            for axis, v in names.items()
            for pair in (zip(("side", "c"), v) if isinstance(v, tuple) else [(axis, v or self.var(axis))])
        ]
        return (
            self.side,
            some(table),
            kind,
            word(name),
            leaf,
            [(word(axis), v) for axis, v in (*more, *axes)],
            list(args),
        )

    def table_line(self, t):
        plane, names = Var("its plane", t.width), self.naming(t.axes, {t.card: self.halves(self.reference(t.handle))})
        return self.line(
            None,
            "table",
            t.name,
            self.spoken_of(t),
            names,
            self.bit_of_table(t, names, plane, False).fs[0].args,
            ("plane", plane),
        )

    def named(self):
        """For whoever checks the rules against the function: where its tables, stored tensors and weights lie."""
        for t in (t for t in self.F.tables if not t.aside):
            T = self.reference(t.handle)
            yield self.table_line(t)
            for (a, _), x in () if t.hashed or t.on_copy else self.book(t)[1].items():
                if a.array:
                    yield self.line(
                        T, "stored", a.name, x.leaf, {axis: x.names[axis] for axis in a.axes}, x.rule[0].fs[0].args
                    )
        for c, _ in self.notes("choice"):
            card = Var("card", self.cards)
            yield self.line(None, "weight", "choice", self.weight(c, 0), {"card": card}, map(aff, (card, 0, 0)))
        weights = [
            ("guard" if c.name == "safeguard" and not self.p.once else "weight", c.values())
            for c in self.F.commitments
            if c is not self.F.words
        ]
        yield from (
            self.line(None, "weight", name, x.leaves[0], axes, x.fs[0].args) for name, axes, x in self.named_words()
        )
        for kind, tensors in (
            ("stored", self.integers),
            *weights,
            ("advice", (w for w in self.all_advice if w not in self.rooms)),
        ):
            for a in tensors:
                names = self.naming(a.axes) | ({"limb": LIMB} if in_limbs(a) else {})
                yield self.line(None, kind, a.name, self.leaf(a, False), names, map(aff, names.values()))

    def on_table(self, t):
        if not t.hashed and t.handle not in self.references:
            self.references[t.handle] = Leaf(t.name, (v.size for v in self.axes(t.handle).all))

    def on_due(self, tables, copies, due):
        self.due = tables, copies, due

    def on_ticking(self, tick):
        """From here on, terms and rules speak of the near matrix."""
        tables, copies, due = self.due
        self.ticking = frozenset(tables + copies)
        due = self.state_exact(tables, copies, due)
        for t, h in ((t, t.handle) for t in tables if not t.on_copy):
            if not t.hashed:
                self.show(self.same(h), adding=[self.one_setting(t, t, None, self.near(h), self.axes(h).p, ONE)])
            old, new = (self.entry_claims(h, X) for X in (self.reference(h), self.near(h)))
            alike = [
                self.show(rules.same(f, g, f.claim.free), [f, g, self.same(h)]) for f, g in zip(old.forms, new.forms)
            ]
            for goal, claim in zip(*([x.bits, *x.zeros, *x.rules] for x in (old, new))):
                self.show(goal, [self.same(h), *alike], [(claim, -ONE)])
            for goal in self.only_where_live(t):
                self.goals[self.show(goal, [self.same(h), *self.dead_entries(h, self.near(h))])] = None
            self.goals.update(dict.fromkeys(self.natural_claims(t, self.reference(h)) * (not t.aside)))
        for copy, h in ((copy, copy.handle) for copy in copies if not copy.source.on_copy):
            M = self.drawn(h)
            self.show(
                self.is_copy(h),
                [],
                adding=[self.one_setting(copy.source, copy, M, self.as_source(h), Var("d", M.shape[0]), -ONE)],
            )
        for a, bits in due + [item for t in tables for item in [(a, None) for a in t.rules] + t.wholes]:
            self.goals[self.in_references(a) if bits is None else rules.within(self.leaf(a, False), *self.span(a))] = (
                None
            )
        self.terms_to_near()

    def in_references(self, a):
        old, new = (Claim(self.tensor(self.where_it_holds(a), near)) for near in (False, True))
        return old if old == new else self.show(old, self.to_near(a), [(new, -ONE)])

    # Whole tensors

    def span(self, a):
        """At least the range that any test lets through."""
        return -(most := narrowed(a, 2**self.F.whole_bits)), most

    @cache
    def quotients(self, a):
        """The tensor as a table's rules read it: a list, which one_setting fills, of (a leaf, the groups of its variables, the tensor's indices in these)."""
        return []

    def is_whole(self, a, tested, debt):
        """The leaf 'tested' is the tensor, and has this debt."""
        entry = tested.claim.terms[0]
        if not a.name.endswith("/copy"):
            own = self.leaf(a, False)
            self.infer(
                rules.withinBy(own, own.claim.free, [entry], [debt], *self.span(a)),
                by=[tested, *self.to_near(a), *self.absorbs(a)],
            )
        for flat, groups, index in self.quotients(a):
            self.infer(
                rules.withinFlat(flat, groups, [entry.at(index)], [debt], *self.span(a)),
                by=[tested, flat, *self.absorbs(a)],
            )

    # Prescribed tables

    @cache
    def book(self, t):
        """The table for the kernel. Each tensor that reads it is an inner leaf there, with the place first, and has its definition as a rule."""
        T, p, inner = self.reference(t.handle), self.axes(t.handle).p, {}
        (side, c), places = self.halves(T), [v and v.moved(IN_BOOK) for v in self.naming(t.place).values()]
        ps = live(side := side.moved(IN_BOOK), *places)

        def reader(place, axes):
            def read(leaf, vs, names):
                if t in leaf.reads:
                    x = inner_leaf(plain(leaf), tuple(leaf.axes[vs.index(v)] for v in place))
                    return x.leaf(ps, c, *(names[vs[leaf.axes.index(axis)]] for axis in x.others))

            return self.naming(axes, {t.card: (side, c), **dict(zip(place, places))}), False, read

        def inner_leaf(leaf, place):
            if (leaf, place) not in inner:
                others, how = [axis for axis in leaf.axes if axis.size > 1 and axis not in (t.card, *place)], reader(
                    place, leaf.axes
                )
                vs, body = [how[0][axis] for axis in others], self.body(leaf, *how)
                own = Leaf(f"inner {leaf.name}", (p.size, c.size, *(v.size for v in vs)))
                inner[leaf, place] = SimpleNamespace(
                    leaf=own, others=others, vs=vs, names=how[0], rule=equal(own(ps, c, *vs), *body).terms
                )
            return inner[leaf, place]

        own = [[self.term(term, *reader(t.place, a.axes)) for term in self.where_it_holds(a).terms] for a in t.rules]
        wholes = [(List(inner_leaf(a, t.place).rule[:1]), *self.span(a)) for a, _ in t.wholes]
        entries = self.entry_claims(t.handle, T)
        every = [
            *([term.at({p: ps}) for term in claim.terms] for claim in all_of(entries)),
            *(x.rule for x in inner.values()),
            *own,
            *(claim.terms for claim in self.only_where_live(t, IN_BOOK)),
        ]
        formal = List([*entries.forms, *(x.leaf for x in inner.values())])
        outer = [leaf for leaf in Claim(term for terms in every for term in terms).leaves if leaf not in (T, *formal)]
        read = outer + [leaf for claim in self.choice_rules for leaf in claim.leaves]
        rests = [*self.choice_rules, *definitions(read, [*self.references.values(), *self.stored])]
        rests = props([*dict.fromkeys(rests + self.resting(rests, read)), rules.FORMAT])
        table = Table(
            T, List(ps), List(self.axes(t.handle).all[1:]), List(map(List, every)), List(wholes), rests, formal
        )
        self.tables[table] = None
        self.ghost(T, ("isRef", table), outer)
        self.infer(rules.refBits(table))
        return table, inner

    def one_setting(self, t, x, M, X, first, sign):
        """X, the near matrix of the table t or of its copy x, keeps the table's rules. So it is the reference, at the places
        that M picks. Returns the use of that claim, with this first index and sign."""
        (table, inner), d = self.book(t), Var("its place", X.shape[0])
        (side, c), entries, by = self.halves(X), self.entry_claims(t.handle, X), self.gathering(x) if M else []
        at = {axis: v and v.moved(IN_MATRIX) for axis, v in self.naming(x.place).items()} | {
            t.card: (side.moved(IN_MATRIX), c)
        }
        ds = live(at[t.card][0], *map(at.get, x.place))

        leaves, reasons = {}, []
        for (leaf, place), own in inner.items():
            a = x.leaf(leaf, place) if M else leaf
            names = (
                dict(zip(x.place if M else place, map(at.get, x.place)))
                | dict(zip(own.others, own.vs))
                | {t.card: at[t.card]}
            )
            entry = self.leaf(a)(*(names.get(axis, 0) for axis in a.axes))
            leaves[own.leaf] = define(a.name, [d, c, *own.vs], (tie(d, ds) * entry).sum(*ds))
            index = dict(zip(self.leaf(a).claim.free, entry.fs[0].args))
            self.quotients(a).append((leaves[own.leaf], [ds, [c], *([v] for v in own.vs)], index))
            stated = isinstance(a, Form) == isinstance(leaf, Form)  # A copy may read a stored form from its planes.
            by = [*by, *self.absorbs(a) * (not stated)]
            reasons.append((stated and self.leaf(a).claim, index, children(leaf)))
        index = {self.var(axis): v for axis, v in at.items() if v}
        reasons += [
            (Claim(self.tensor(self.where_it_holds(mine))), index, leaves_of(a.terms))
            for a, mine in zip(t.rules, x.rules, strict=True)
        ]

        quotients = [(leaves[(own := inner[a, t.place]).leaf], [d, c, *own.vs]) for a, _ in t.wholes]
        rule = self.setting_rule(table, M, X, d, quotients, dict(zip(table.inner, [*entries.forms, *leaves.values()])))
        needs = (need for need in rule.needs[len(table.rests[0]) :] if isinstance(need, Claim))
        for claim, need in zip(all_of(entries), needs):
            self.show(need, by[:1] + [M.alive for _ in entries.dead if M], [(claim, -ONE, {Var("p", d.size): d})])
        for (claim, index, read), need in zip(reasons, needs):
            others = [
                self.congruence(leaf, self.ticking)
                for leaf in read
                if t not in leaf.reads and leaf.reads & self.ticking
            ]
            self.show_by_parts(
                need, {d: ds}, by=[*leaves.values(), *others, *by], adding=[(claim, -ONE, index)] * bool(claim)
            )
        for _, need in zip(self.only_where_live(t), needs):
            self.show_by_parts(need, {d: ds}, by=[*by[:4], *self.dead_entries(t.handle, X)])
        for need in needs:
            self.show(need, by[:1])
        return *self.infer(rule), sign, {d: first}

    def drawing(self, copy):
        """Gives a copy's list of places its meaning. Returns equations on that list."""
        t, M, X = copy.source, self.picks[copy.handle.source], self.near(copy.handle)
        if (by_sides := self.drawn(copy.handle)) is not M:  # All cards have the same places.
            X = Leaf("one side", (1, self.cards))
        other, is_cut = self.halves(X)[0].moved(LEVEL), t.abreast != size(t.slots)
        (draws, _), (places, inner), j2 = (
            natural_axes(copy),
            natural_axes(t),
            [Var("drawn j2", t.shape[2]) for _ in range(is_cut)],
        )

        def entry(*index):
            card, *index = index if copy.link.card else (0, *index)
            draw, place = flat_index(draws, index[is_cut:]), aff(live(other)) * size(places) + flat_index(
                places, index[len(copy.place) :]
            )
            within = tie(flat_index(inner, index[-len(inner) :]), aff(j2) * t.abreast + index[0]) if is_cut else ONE
            return (
                within
                * self.by_halves(
                    X, card, lambda side, _: M(aff(side) * size(draws) + draw, place * volume(j2) + aff(j2))
                )
            ).sum(*live(other), *j2)

        self.meanings[copy.link] = entry

        runs = other.size * (size(copy.j1) if t.handle.keeps_chunks else 1)
        d, p, q, j, i, k, a = variables(
            d=M.shape[0], p=M.shape[1], q=M.shape[1], j=runs, i=M.shape[0] // runs, k=runs, a=M.shape[1] // runs
        )
        twice, total, *_ = self.one_hot(M)
        self.twice[copy.link], by = twice, [self.one_hot(by_sides)[1], by_sides] * (by_sides is not M) + [total, twice]
        if runs > 1:
            said = self.in_runs(M, j, i, k, a)
            own_run = said, 0, lambda values: values[j] != values[k]
            by += [own_run, self.show(equal(M((j, i), (j, a)).sum(a), ONE), [own_run], [(total, -ONE, {d: (j, i)})])]
        return by

    def gathering(self, copy):
        """Returns equations that turn what the copy gathers into sums over its list of places."""
        t, by = copy.source, self.drawing(copy)
        by += {self.as_source(copy.handle)} - {self.near(copy.handle)}
        for (leaf, place), own in copy.leaves.items():  # Those that a tensor reads come before it.
            if t not in leaf.reads:
                gathered = copy.through_link(leaf, place)
                claim = equal(self.bare(own), *(self.term(term, self.naming(own.axes)) for term in gathered.terms))
                by.append(self.show(claim, [self.leaf(own), *[self.leaf(leaf)] * (not leaf.array or leaf.brief), *by]))
        return by


def definitions(leaves, ends):
    """Of these leaves and all that they read, short of the ends."""
    seen, todo, found = set(ends), list(leaves), []
    for leaf in todo:
        if isinstance(leaf, View) and leaf not in seen:
            seen.add(leaf)
            found += (said := [x for x in (getattr(leaf, "goal", None), getattr(leaf, "said", None)) if x][:1])
            todo += said[0].leaves if said else [leaf.of]
        elif leaf not in seen and leaf.move and leaf.claim:
            seen.add(leaf)
            found.append(leaf.claim)
            todo += leaf.reads
    return found


def word(name):
    return str(name).replace(" ", "_")
