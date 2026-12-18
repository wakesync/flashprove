# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The planner's tensors as exact rules read them, and what a function with such rules says to the kernel (spec/SECURITY.md, 4.5)."""

from fractions import Fraction
from functools import cache, cached_property
from types import SimpleNamespace

from plan.moves import fields, rules
from plan.moves.fields import Extent, Long, dyadic as constant, exactly, halves, ints, long
from plan.moves.statement import Statement, definitions
from plan.moves.syntax import (
    EXACT,
    FIELD,
    ONE,
    Chart,
    Claim,
    Law,
    Leaf,
    List,
    Var,
    View,
    above,
    aff,
    define,
    equal,
    in_field,
    product,
    props,
    tie,
    variables,
)
from plan.moves.tables import all_of, own_variables
from plan.moves.tensors import children, flat_index, leaves_of, live, natural_axes, plain
from plan.program import LIMBS, PRIME
from plan.rationals import rational
from plan.tensors import Form, Map, Tensor, Term, Virtual, Weight, size

SHARED, OUTPUTS = ("E1", "E2", "F1", "F2", "size", "rate", "highest", "masked"), ("value", "highest", "masked")
SLACK, UNIT, ONE_IN_LIMBS, INNER_LIMBS = 32, 133, 2**69, 250


reading = cache(Long)


class Formal(int):
    """A leaf of a chart."""


def in_limbs(x, n, signed):
    x += sum(signed << 64 * i + 63 for i in range(n))
    return [(x >> 64 * i) % 2**64 - signed * 2**63 for i in range(n)]


def role(leaf):
    return getattr(leaf, "role", None)


def again(site):
    """A table's second site of one kind has a 2 in its names."""
    sites = getattr(getattr(site, "table", None), "sites", [])
    return "2" * (site in sites and any(x.kind == site.kind for x in sites[: sites.index(site)]))


def by_name(a):
    return (
        ([f for f in a.definition.terms[0].factors if f[0].reads], ("query", "unit", "window", "key"))
        if a.name.endswith("/scan_y/distance")
        else ()
    )


class Longs(Statement):
    def exact_term(self, term, names={}, near=True):
        every = self.naming(term.variables, names)
        factors = [self.exact_factor(leaf, [every[v] for v in vs], near) for leaf, vs in term.factors]
        return (constant(term.coef) * product(factors)).sum(*(x for v, x in every.items() if x and v not in names))

    def exact_tensor(self, a, near=True):
        return [self.exact_term(term, self.naming(a.axes), near) for term in a.terms]

    def exact_claim(self, a, near=True):
        with in_field(EXACT):
            return Claim(self.exact_tensor(a, near))

    def exact_factor(self, leaf, index, near=True):
        if leaf not in self.meanings and (leaf.reads or leaf.made_of or isinstance(leaf, Virtual)):
            return self.long(leaf, near)(*index)
        if per := getattr(leaf, "per_block", 0):
            source, block, low = (
                flat_index(leaf.source, index),
                flat_index(leaf.target, index[len(leaf.source) :]),
                live(Var("place in its block", per)),
            )
            return tie(source + per * leaf.first, per * block + aff(low)).sum(*low)
        if leaf in self.meanings or isinstance(leaf, Map):
            return as_integers(self.factor(leaf, index, near))
        return (
            self.exact_numbers(tuple(leaf.data.flat), leaf.data.shape)(*index)
            if leaf.data.size > 1
            else constant(leaf.data.item())
        )

    @cache
    def exact_numbers(self, values, shape):
        g = max(rational(x).as_integer_ratio()[1].bit_length() - 1 for x in values)
        whole = [int(rational(x) * 2**g) for x in values]
        if not g and max(map(abs, whole)) < 2**126:
            return ints(self.numbers(whole, shape))
        n = max(map(abs, whole)).bit_length() // 64 + 1 + (max(map(abs, whole)).bit_length() % 64 > 61)
        return reading(self.numbers([d for x in whole for d in in_limbs(x, n, min(whole) < 0)], (*shape, n)), g)

    def form_terms(self, form, entry):
        """From entry(plane)."""
        if len(form.coefs) == 1:
            [(plane, c)] = form.coefs.items()
            return [constant(c) * entry(plane)] + [constant(form.c0)] * bool(form.c0)
        plane, even = self.plane_of(form), 1 + (not any(c % 2 for c in form.coefs.values()))
        total = (
            even
            * self.exact_numbers(
                tuple(Fraction(form.coefs.get(i, 0)) / even for i in range(plane.size)), (plane.size,)
            )(plane)
            * entry(plane)
        )
        return [total.sum(plane)] * bool(form.coefs) + [constant(form.c0)] * bool(form.c0)

    # Long leaves. The .said of each is the planner's definition.

    def long(self, leaf, near=True):
        with in_field(None):
            x = self.long_version(plain(leaf), ticking := leaf.reads & self.ticking if near else frozenset())
        if not ticking:
            self.called.setdefault(leaf, x)
        return x

    def definition(self, x):
        """In the current field."""
        return (
            x.claim
            if x.said == exactly(x.claim or x.said) and x.let
            else x.said if FIELD[-1] is EXACT else self.infer(fields.down(x.said))[0]
        )

    @cache
    def long_version(self, leaf, ticking):
        names, near = self.naming(leaf.axes), bool(ticking)
        params, name = [x or Var(f"only {i}", 1) for i, x in enumerate(names.values())], leaf.name + "~" * near
        if isinstance(leaf, Weight):
            return self.long_weight(leaf, params)
        if isinstance(leaf, Form):
            body = self.form_terms(leaf, lambda plane: as_integers(self.bit_of_table(leaf.table, names, plane, near)))
        else:
            axes, terms = (
                (leaf.definition.axes, leaf.definition.terms)
                if isinstance(leaf, Virtual)
                else (leaf.axes, leaf.made_of)
            )
            own = {axis if axis in axes else (axis,): x for axis, x in names.items()}
            body = [self.exact_term(term, own, near) for term in terms]
        if role(leaf) == "value" and (halved := self.half_of(leaf.site.size)):  # It then counts twice the unit of E.
            E = self.long(leaf.site.E, near)
            x = self.let(name, params, reading(E.of, E.g - 1)(*params) * self.long(halved, near)(*params))
            return self.restated(
                x,
                body,
                [
                    *(self.long(a, near) for a in (leaf.site.size, leaf.site.size.definition, halved)),
                    self.doubled(E, params),
                ],
            )
        return self.let(name, params, *body)

    def half_of(self, part):
        form = role(part) == "size" and part.definition
        once = form and (
            len(form.coefs) == 1 or any(c % 4 for c in form.coefs.values())
        )  # form_terms takes out one factor 2.
        return (
            once
            and not any(c % 2 for c in (form.c0, *form.coefs.values()))
            and form.table.form({i: c // 2 for i, c in form.coefs.items()}, form.c0 // 2)
        )

    def let(self, name, params, *body, like=None):
        with in_field(EXACT):
            x = long(name, params, like and like.g, *body, n=like and like.n)
            x.said = x.claim
        return x

    def restated(self, x, body, by, expand=0):
        with in_field(EXACT):
            x.said = self.show(equal(x.said.terms[0], *body), [x.said, *by], expand=expand)
        return x

    def doubled(self, x, params):
        with in_field(EXACT):
            limbs = [y.in_limbs(Var("its limb", x.n), *params) for y in (reading(x.of, x.g - 1), x)]
            return self.show(equal(limbs[0].terms[0], 2 * x(*params)), limbs)

    def long_weight(self, w, params):
        limbs = self.leaf(w)
        if not w.array.buffer.exact:
            return ints(limbs)
        if w.name.endswith(getattr(self.F, "short_weights", ())):
            return self.short_weight(w, params)
        return self.bits_of_weight(w, params) if w.name.endswith(self.F.bit_weights) else reading(limbs, UNIT)

    def from_format(self, w, gives):
        return self.law([*self.choice_rules, *definitions([self.leaf(w)], []), rules.FORMAT], gives)

    @cache
    def small_limbs(self, w):
        return self.from_format(w, [rules.within(self.leaf(w), 1 - 2**71, 2**71 - 1)])[0]

    def bits_of_weight(self, w, params):
        """Weights that are 0 or 1 count whole numbers."""
        limbs, only = self.leaf(w), Var("one limb", 1)
        usual, b = limbs(*params, 1), define(
            w.name + "/bit", [*params, only], pow(ONE_IN_LIMBS, -1, PRIME) * limbs(*params, 1)
        )
        *zeros, either = self.from_format(
            w, [*(equal(limbs(*params, i)) for i in (0, 2, 3)), equal(usual * usual, ONE_IN_LIMBS * usual)]
        )
        [bits] = self.infer(rules.bitWithin(b, [*params, only]), by=[b, either])
        back, x, number = (
            self.show(equal(usual, ONE_IN_LIMBS * b(*params, 0)), [b]),
            reading(b, 0),
            reading(limbs, UNIT),
        )
        with in_field(EXACT):
            by = [
                self.infer(fields.lift(claim, [self.small_limbs(w), *more]))[0]
                for claim, more in [(back, [bits]), *((zero, []) for zero in zeros)]
            ]
            x.said = self.show(
                equal(x(*params), number(*params)),
                [*(y.in_limbs(Var("its limb", y.n), *params) for y in (x, number)), *by],
                expand=LIMBS,
            )
        return x

    def short_weight(self, w, params):
        """Weights that are multiples of 2^grid count these."""
        limbs, (j, r) = self.leaf(w), divmod(UNIT + w.grid, 64)
        low = define(w.name + "/low", params, pow(2**r, -1, PRIME) * limbs(*params, j))
        *zeros, small = self.law(
            [*self.choice_rules, *definitions([limbs], []), low.claim, rules.FORMAT],
            [rules.within(low, -(2 ** (71 - r)), 2 ** (71 - r)), *(equal(limbs(*params, i)) for i in range(j))],
        )
        back, number = self.show(equal(limbs(*params, j), 2**r * low(*params)), [low]), reading(limbs, UNIT)
        with in_field(EXACT):
            by = [
                self.infer(fields.lift(claim, [self.small_limbs(w), *more]))[0]
                for claim, more in [(back, [small]), *((zero, []) for zero in zeros)]
            ]
            unit = fields.half(-w.grid)
            x = self.let(
                w.name + "/short",
                params,
                unit * ints(low)(*params),
                *(unit * fields.two(64 * (i - j) - r) * ints(limbs)(*params, i) for i in range(j + 1, LIMBS)),
            )
            by.append(number.in_limbs(Var("its limb", number.n), *params))
        return self.restated(x, [number(*params)], by, LIMBS)

    def exact_to_near(self, a):
        with in_field(None):
            return [
                self.exact_congruence(leaf, self.ticking) for leaf in leaves_of(a.terms) if leaf.reads & self.ticking
            ]

    @cache
    def exact_congruence(self, leaf, ticking):
        old, new, index = self.long(leaf, False), self.long(leaf), self.naming(leaf.axes).values()
        if isinstance(leaf, Form) and leaf.table.on_copy:
            return self.out(leaf.table, leaf)
        by = (
            [self.same_integers(leaf.table)]
            if isinstance(leaf, Form)
            else [self.exact_congruence(x, ticking) for x in children(leaf) if x.reads & ticking]
        )
        with in_field(EXACT):
            return self.show(equal(old(*index), new(*index)), [old.said, new.said, *by])

    @cache
    def same_integers(self, t):
        with in_field(None):
            T, X = (self.natural(t, x(t.handle)) for x in (self.reference, self.near))
            same = self.show(
                rules.same(T, X, own_variables(T)), [*[T, X] * (t.abreast != size(t.slots)), self.same(t.handle)]
            )
        with in_field(EXACT):
            return self.infer(fields.alike(same))[0]

    # Goals

    @cached_property
    def spoken(self):
        """By prescribed table with exact rules, the near matrix. The goals speak of it."""
        return {}

    @cached_property
    def called(self):
        """The versions of which the goals speak."""
        return {}

    def small(self, site, near=True):
        return "ranged", Extent(List(self.exact_tensor(site.psi, near)), -SLACK, SLACK, True)

    def state_exact(self, tables, copies, due):
        """Returns the rules that aren't exact."""
        for t in (t for t in tables if t.on_copy):
            self.is_loose(t)
            self.spoken[t] = self.natural(t, self.near(t.handle))
            self.goals.update(
                dict.fromkeys([*self.natural_claims(t, self.near(t.handle)), *map(self.exact_claim, t.exact_rules)])
            )
            self.called.update((a, self.long(a)) for a in self.F.parts if getattr(a, "site", None) in t.sites)
            for a in dict.fromkeys(getattr(site, name) for site in t.sites for name in OUTPUTS if hasattr(site, name)):
                self.long(a, False).goal = self.exact_congruence(a, self.ticking)
        for a in (a for t in tables if not t.on_copy for a in t.exact_rules):
            old, new = (self.exact_claim(a, near) for near in (False, True))
            with in_field(EXACT):
                self.goals[old if old == new else self.show(old, self.exact_to_near(a), [(new, -ONE)])] = None
        for copy in (copy for copy in copies if copy.source.on_copy):
            self.is_strict(copy)
        for a in (a for a, _ in due if a in self.F.exact_rules):
            for site in getattr(a, "sites", ()):
                self.from_squares(a, site)
            for site in (site for site in getattr(a, "sites", ()) if site.table.block):
                self.goals[self.small(site) if site.table.on_copy else self.small_in_references(site)] = None
            if not hasattr(a, "sites"):
                old, new = (self.exact_claim(a, near) for near in (False, True))
                with in_field(EXACT):
                    self.goals[old if old == new else self.show(old, self.exact_to_near(a), [(new, -ONE)])] = None
        return [item for item in due if item[0] not in self.F.exact_rules]

    def small_in_references(self, site):
        old, new = (self.small(site, near) for near in (False, True))
        with in_field(EXACT):
            rule = fields.restate(new[1], old[1].terms, Var("no place", 1), [], {}, above(Claim(old[1].terms).free))
            return old if old == new else self.infer(rule, by=self.exact_to_near(site.psi))[0]

    def named(self):
        yield from super().named()
        used = {leaf for x in self.goals if isinstance(x, Claim) for leaf in x.leaves}
        weights = [w for c in self.F.commitments for w in c.values() if w.array.buffer.exact]
        for a in (*self.F.parts, *self.F.stores, *weights) if self.F.exact_rules else ():
            x, names = self.called.get(a), self.naming(a.axes)
            if isinstance(a, Weight):
                yield self.line(
                    None, "long", a.name, self.leaf(a), names, reading(self.leaf(a), UNIT)(*names.values()).fs[0].args
                )
            if x in used and x.of is not self.leaf_if_weight(a):
                name = f"{a.site.name}2/{a.role}" if again(getattr(a, "site", None)) else x.of.name.removesuffix("~")
                yield self.line(None, "long", name, x.of, names, x(*names.values()).fs[0].args)
            for (f, _), own in zip(*by_name(a)):  # The product of these factors must stay folded.
                yield self.line(
                    None,
                    "long",
                    a.name.replace("distance", own),
                    (x := self.called[f]).of,
                    names := self.naming(f.axes),
                    x(*names.values()).fs[0].args,
                )
        for book in self.charts.values():
            number = list(self.laws).index(book.law)
            yield from (self.line(number, *item) for item in book.lines)

    def leaf_if_weight(self, a):
        return isinstance(a, Weight) and self.leaf(a)

    # Prescribed tables

    @cached_property
    def charts(self):
        return {}

    @cache
    def layout(self, t):
        """Variables .vs for the place, card, slot and lane of self.natural(t), their .digits, and the .names of the axes."""
        (side, c), groups = (self.halves(self.near(t.handle))[0], self.axes(t.handle).c), (*natural_axes(t), t.lanes)
        names = self.naming(t.axes, {t.card: aff(live(side, c))})
        p, slot, lane = variables(its_place=side.size * size(groups[0]), its_slot=size(groups[1]), its_lane=32)
        digits = {
            v: live(*more, *map(names.get, axes)) for v, more, axes in zip((p, slot, lane), ([side], [], []), groups)
        }
        return SimpleNamespace(vs=(p, c, slot, lane), digits=digits, names=names, halves=live(side, c))

    def laid(self, t, x, like=None):
        """A long leaf on the table's axes, as the engine lays the table. Its .natural lies as self.natural(t)."""
        v, is_cut = self.layout(t), t.abreast != size(t.slots)
        entry = product(tie(*pair) for pair in v.digits.items()) * x(*v.names.values())
        y = N = self.let(f"laid {x}", v.vs, entry.sum(*sum(v.digits.values(), ())), like=None if is_cut else like)
        if is_cut:
            (p, c, _, lane), (d, j2, slot) = v.vs, self.cut_anew(t)
            y = self.let(
                N.name, [d, c, slot, lane], (tie(d, (p, j2)) * N(p, c, (j2, slot), lane)).sum(p, j2), like=like
            )
        y.natural = N
        return y

    def laid_axes(self, h):
        """The slot's name is no axis of a function."""
        return SimpleNamespace(**vars(self.axes(h)) | {"slot": Var("laid slot", h.slots)})

    def cut_anew(self, t):
        return variables(new_place=self.axes(t.handle).p.size, new_j2=t.shape[2], new_slot=t.abreast)

    @cache
    def chart(self, t):
        """Its .words for the kernel, on leaves numbered by their places in .outer and then in .own, which has the table, and leaves that only its rules read.
        .meaning sends those to the planner's: one for the table, unless only copies have it, and one for the copy. .given does so for the outer ones.
        """
        h, T, [copy] = t.handle, self.reference(t.handle), [x for x in self.F.exact_copies if x.source is t]
        v, key, beside = self.laid_axes(h), t.name.split("/")[-1] + "/laid", copy.beside
        vs, second = (v.p, v.c, v.slot, v.lane), Leaf(key + "/second", (v.p.size, v.c.size, h.slots * beside.width, 32))
        axes, own, given, meaning = (
            dict(zip(("p", "c", "slot", "lane"), vs)),
            {},
            {},
            {T: (t, copy), second: (None, beside)},
        )
        lines = [
            (
                "table",
                x.name if x is second else key,
                x,
                axes,
                x(v.p, v.c, n * v.slot + k, v.lane).fs[0].args,
                ("plane", k),
            )
            for x, k, n in (
                (T, Var("its plane", h.width), h.width),
                (second, Var("its plane", beside.width), beside.width),
            )
        ]

        def on_planes(form):
            X, width = (second, beside.width) if form.table is beside else (T, h.width)
            return self.form_terms(form, lambda plane: ints(X)(v.p, v.c, v.slot * width + plane, v.lane))

        def outer(name, a):
            a = Virtual(name, a, t.axes)
            given[x := self.laid(t, self.long(a, False))] = a
            lines.append(("long", name, x.of, axes, x(*vs).fs[0].args))
            return x(*vs)

        def terms(a, name):
            """All that doesn't read the table is one given tensor, or one factor."""
            mine, others = (
                [term for term in a.terms if any(reads(leaf) for leaf, _ in term.factors) == k] for k in (True, False)
            )
            found = (
                [outer(name, Tensor(a.axes, others))]
                if any(term.factors for term in others)
                else [constant(term.coef) for term in others]
            )
            for coef, factors in mine:
                if isinstance(form := factors[0][0], Form):
                    found += (constant(coef) * u for u in on_planes(form))
                elif all((reads(leaf) or vs == t.axes) and vs == leaf.axes for leaf, vs in factors):
                    found.append(
                        constant(coef)
                        * product(part(leaf) if reads(leaf) else outer(name, leaf) for leaf, _ in factors)
                    )
                else:
                    found += (constant(coef) * u for u in with_factor(factors, name.replace("given", "factor")))
            return found

        def with_factor(factors, name):
            """The other factors are one given tensor."""
            mine, others = ([f for f in factors if reads(f[0]) == k] for k in (True, False))
            assert all(vs == leaf.axes for leaf, vs in mine)
            return [outer(name, Tensor(t.axes, [Term(1, tuple(others))])) * product(part(leaf) for leaf, _ in mine)]

        def reads(leaf):
            return not leaf.reads.isdisjoint((t, copy, beside)) or role(leaf) == "distance" and leaf.site.table is t

        def part(a):
            a = sources.get(a, a)
            if a not in own:
                more, kind = a.site.table is beside, a.site.kind.removesuffix("/second") + again(a.site)
                body = terms(a.definition, kind + "/given")
                g = (
                    max([-a.site.grid, *(map(halves, body) if more else ())])
                    if a.role == "distance"
                    else max(map(halves, body))
                    - bool(a.role == "value" and self.half_of(getattr(a.site, "size", None)))
                )
                own[a] = x = Long(Leaf(a.name, (*(u.size for u in vs), INNER_LIMBS)), g)
                meaning[x.of] = None if more else a, copies[a]
                lines.append(("long", f"{key}{'/second' * more}/{kind}/{a.role}", x.of, axes, x(*vs).fs[0].args))
                exact[2 * more].append(([x(*vs), *(-u for u in body)], 0, meaning[x.of]))
            return own[a](*vs)

        by_role = {(a.site, a.role): a for a in self.F.parts if hasattr(a, "site")}
        copies = {
            a: by_role.get((dict(zip(t.sites, copy.sites)).get(site, site), name))
            for (site, name), a in by_role.items()
            if site in t.sites + beside.sites
        }
        sources, exact, count = {b: a for a, b in copies.items()}, ([], [], []), len(beside.sites)
        for more, site in [(1, site) for site in t.sites] + [(2, site) for site in beside.sites]:
            if getattr(site, "psi", 0):
                exact[more].append(([part(site.psi)], SLACK, (site, site)))
            for name in (name for name in OUTPUTS if hasattr(site, name)):
                part(getattr(site, name))
        exact[0].extend(
            (
                [-u for u in terms(-a, "hint/given" if n else "mask/given")],
                0,
                (Tensor(a.axes, a.terms), Tensor(b.axes, b.terms)),
            )
            for n, (a, b) in enumerate(zip(t.exact_rules, copy.exact_rules[count:], strict=True))
        )
        exact[2].extend((terms(a, None), 0, (None, a)) for a in copy.exact_rules[:count])
        shared = [
            a.definition for site in t.sites for name in SHARED if hasattr(a := getattr(site, name, None), "definition")
        ]
        entries = self.entry_claims(h, T), self.entry_claims(self.relaid(beside.handle, h.slots), second)
        meaning |= {f: (side, more) for more, x in enumerate(entries) for side, f in enumerate(x.forms)}

        every = (
            [[claim.terms for claim in x] for x in (all_of(entries[0]), [], all_of(entries[1]))],
            [[ts for ts, *_ in x] for x in exact],
            [list(map(on_planes, shared))],
        )
        read = {leaf: None for kind in every for lists in kind for ts in lists for term in ts for leaf in term.leaves}
        others = list(dict.fromkeys([rules.DOMAIN, *(x.of for x in read if x.of not in meaning)]))
        numbers = {x: i for i, x in enumerate([*others, *meaning])}
        names = {
            x: Formal(8 * numbers[x.of] + x.kind if isinstance(x, View) else numbers[x]) for x in (*read, *meaning)
        }

        def local(ts):
            return List(rules.renamed(term, names) for term in ts)

        ruled = [
            (List(map(local, every[0][k])), List(Extent(local(ts), -most, most, True) for ts, most, _ in exact[k]))
            for k in range(3)
        ]
        words = Chart(
            names[T],
            List([v.p]),
            List(own_variables(T)[1:]),
            List(map(names.get, list(meaning)[1:])),
            *ruled,
            List(map(local, *every[2])),
        )
        if words not in self.charts:
            lines = [(kind, name, names.get(x, x) if x in meaning else x, *rest) for kind, name, x, *rest in lines]
            self.charts[words] = SimpleNamespace(
                law=Law(props([]), props([("single", words, List(others))])), outer=others, lines=lines
            )
            self.laws[self.charts[words].law] = None
        first = self.charts[words]
        self.because(
            [],
            [single := ("single", words, List(others))],
            ("law", first.law, [pair for pair in zip(first.outer, others) if pair[0] is not pair[1]]),
        )
        self.ghost(T, ("is", T, "chart", words, List(others)), others[1:])
        self.because([], [entries[0].bits], ("exact", "none", ("chartBits", T, words, List(others), v.p)))
        return SimpleNamespace(
            words=words,
            outer=others,
            own=list(meaning),
            meaning=meaning,
            given=given,
            shared=shared,
            single=single,
            plain=every[0],
            exact=exact,
            outs=every[2][0],
            longs=list(own.values()),
        )


def as_integers(term):
    return rules.renamed(term, {leaf: ints(leaf) for leaf in term.leaves if not isinstance(leaf, View)})
