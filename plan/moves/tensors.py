# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The planner's tensors as the kernel's terms. An axis is one variable, and one of size 1 reads as 0. See spec/PROTOCOL.md, section 2.

A form or a virtual tensor is a defined leaf. It reads the tables' references, and has a second version for the tick in which
one of them speaks of the near matrix.
"""

from functools import cache, cached_property
from math import isqrt
from types import SimpleNamespace

from plan.moves.algebra import stand
from plan.moves.syntax import LEVEL, ONE, Var, aff, define, equal, in_field, product, tie, variables
from plan.program import LIMBS, PRIME
from plan.tensors import Form, Map, Public, Virtual, Weight, size

LIMB = Var("limb of a weight", LIMBS)


def in_limbs(leaf):
    return isinstance(leaf, Weight) and bool(leaf.file.buffer.exact)


def signed(n):
    return (int(n) + PRIME // 2) % PRIME - PRIME // 2


def plain(leaf):
    """A one-hot is its form."""
    return leaf.table.form(leaf.coefs, leaf.c0) if isinstance(leaf, Form) else leaf


@cache
def as_leaf(a, axes):
    return Virtual("coefficients", a, axes)


def coefficients(t):
    return as_leaf(t.varying.coefs, t.varying.axes)


def children(leaf):
    if isinstance(leaf, Form):
        return [coefficients(leaf.table)] if leaf.varying else []
    return leaves_of(leaf.definition.terms if isinstance(leaf, Virtual) else leaf.made_of)


def leaves_of(terms):
    return list(dict.fromkeys(plain(leaf) for term in terms for leaf, _ in term.factors))


def live(*vs):
    return tuple(v for v in vs if v and v.top)


def natural_axes(t):
    """Those of its places and of its slots."""
    if t.abreast != size(t.slots):
        return t.j1 + t.along, t.j2 + t.slots
    return (t.place[1:], t.place[:1]) if t.handle.slots != t.abreast else (t.place, t.slots)


class Relaid(SimpleNamespace):
    __hash__, __eq__ = object.__hash__, object.__eq__


def pair_cut(x):
    return size(x.source) >= 2**10 and next(
        (k for k in range(1, len(x.target)) if size(x.target[:k]) == size(x.target[k:])), 0
    )


NESTED = "first", "deep", "parent", "last"


class Tensors:
    ticking = frozenset()

    @cached_property
    def meanings(self):
        """For some public leaves, a function from the indices to a term."""
        return {}

    @cached_property
    def stored(self):
        return set()

    def var(self, axis):
        return Var(axis.base, axis.size)

    def vars(self, axes):
        return live(*map(self.var, axes))

    def naming(self, variables, names={}):
        """Extends the names by a new variable for each of these that lacks one."""
        names, taken = dict(names), {v for a in names.values() for _, v in aff(a).ms}
        for v in (v for v in variables if v not in names):
            x = self.var(v)
            while x in taken:
                x = x.moved(LEVEL)
            names[v] = x if x.top else 0
            taken.add(x)
        return names

    def term(self, term, names={}, near=True, read=None):
        """Sums over the variables that have no name. read(leaf, its variables, all names) may stand in for a factor."""
        every = self.naming(term.variables, names)
        factors = [
            read and read(leaf, vs, every) or self.factor(leaf, [every[v] for v in vs], near)
            for leaf, vs in term.factors
        ]
        return (signed(term.coef) * product(factors)).sum(*(x for v, x in every.items() if x and v not in names))

    def tensor(self, a, near=True):
        return [self.term(term, self.naming(a.axes), near) for term in a.terms]

    def factor(self, leaf, index, near=True):
        if leaf in self.meanings:
            return self.meanings[leaf](*index)
        if in_limbs(leaf):
            return (self.on_limbs(leaf) * self.leaf(leaf)(*index, LIMB)).sum(LIMB)
        if leaf.reads or leaf.made_of or isinstance(leaf, Virtual):
            return self.leaf(leaf, near)(*index)
        if isinstance(leaf, Map):
            source, target = flat_index(leaf.source, index), flat_index(leaf.target, rest := index[len(leaf.source) :])
            if self.in_fold and (k := pair_cut(leaf)) and self.F.lineup.startswith("long"):
                return self.in_pairs(self.data_of(leaf))(
                    source, flat_index(leaf.target[:k], rest), flat_index(leaf.target[k:], rest[k:])
                )
            return (
                self.data_of(leaf)(source, target)
                if size(leaf.source) > 1 or leaf.data is None
                else tie(target, leaf.data.item())
            )
        if leaf.data is not None:
            return self.data_of(leaf)(*index) if leaf.data.size > 1 else signed(leaf.data.item()) * ONE
        return self.array(leaf.array, dict(zip(leaf.axes, index)) | ({"card": index[0]} if leaf.card else {}))

    in_fold = False

    @cache
    def in_pairs(self, M):
        """The tape's compiler finds no way through a long list of pairs unless each half has an index."""
        d, a, b = variables(d=M.shape[0], p=isqrt(M.shape[1]), q=isqrt(M.shape[1]))
        stand([view := define("pairs", [d, a, b], M(d, (a, b)))], True)
        return view

    def flat_in(self, axes, index):
        return flat_index(axes, index)

    def on_limbs(self, w):
        return self.numbers(w.on_limb or [2 ** (64 * i) for i in range(LIMBS)])(LIMB)

    # Data

    def on_layout(self, layout, least):
        """The verifier makes these lists from each batch's layout."""
        shape = size(layout.spans), layout.span.size
        self.lists = {
            array.buffer: self.shared(form, lambda: self.public(form, shape, form, least))
            for form, array in zip(
                NESTED if layout.nested else ("first", "depth"),
                (layout.first, layout.depth, layout.parent, layout.last),
            )
        }

    @cache
    def data_of(self, leaf):
        if leaf.data is None:
            return self.lists[leaf.array.buffer]
        if isinstance(leaf, Public):
            return self.numbers(leaf.data.flat, leaf.data.shape)
        return self.listed("pick", (size(leaf.source), size(leaf.target)), tuple(leaf.data.flat))

    def numbers(self, values, shape=None):
        values = tuple(map(signed, values))
        return self.listed("dense", shape or (len(values),), values)

    @cache
    def listed(self, form, shape, values):
        return self.public("map" if form == "pick" else "numbers", shape, form, values)

    # Defined leaves

    def leaf(self, leaf, near=True):
        return self.version(plain(leaf), leaf.reads & self.ticking if near else frozenset())

    @cache
    def version(self, leaf, ticking):
        names = self.naming(leaf.axes)
        params = [x or Var(f"only {i}", 1) for i, x in enumerate(names.values())]
        own = define(
            leaf.name + "~" * bool(ticking), params + [LIMB] * in_limbs(leaf), *self.body(leaf, names, bool(ticking))
        )
        if (
            isinstance(leaf, Virtual)
            and leaf.array
            and not leaf.name.endswith(("/local", *["/routed/lever"] * bool(self.p.nothing)))
        ):
            self.stored.add(own)
        return own

    def body(self, leaf, names, near, read=None):
        if isinstance(leaf, Weight):
            same, vs = self.in_commitment(leaf, names)
            w = self.weight(leaf.commitment.handle, leaf.part)
            return [
                (same * w(*vs, *[LIMB if in_limbs(leaf) else 0][: len(w.shape) - 3])).sum(*vs[:2] * (not leaf.card))
            ]
        if not isinstance(leaf, Form):
            axes, terms = (
                (leaf.definition.axes, leaf.definition.terms)
                if isinstance(leaf, Virtual)
                else (leaf.axes, leaf.made_of)
            )
            own = {
                axis if axis in axes else (axis,): x for axis, x in names.items()
            }  # The other axes only keep their names taken.
            self.in_fold, before = not (leaf.reads or isinstance(leaf, Virtual)), self.in_fold
            terms = [self.term(term, own, near, read) for term in terms]
            self.in_fold = before
            return terms
        t = leaf.table
        if not leaf.varying:
            plane = self.plane_of(leaf)
            total = self.plane_weights(leaf, plane) * self.bit_of_table(t, names, plane, near)
            return [total.sum(plane)] * bool(leaf.coefs) + [leaf.c0 * ONE] * bool(leaf.c0)
        (_, *chunk, planes), coefs = t.varying.axes, self.leaf(coefficients(t), near)
        plane, index = Var("its plane", planes.size - 1), self.naming(chunk, names)
        own = live(*(index[axis] for axis in chunk if axis not in names))  # A copy has one axis for its source's chunk.
        same = tie(own, flat_index(t.j1, map(names.get, t.j1))) if own else ONE
        first, others = ((same * coefs(~min(leaf.coefs), *map(index.get, chunk), i)).sum(*own) for i in (0, 1 + plane))
        return [(others * self.bit_of_table(t, names, plane, near)).sum(plane), first]

    def in_commitment(self, w, names):
        """Its (card, row, col) there. If it lies whole on every card, the first two are new variables, which the term ties to its rows."""
        rows, columns = (flat_index(axes, map(names.get, axes)) for axes in (w.rows[bool(w.card) :], w.columns))
        if w.card:
            return ONE, (names[w.card], rows, columns)
        share = Var("its card", self.cards), Var("row of its card", size(w.rows) // self.cards)
        return tie(share, rows), (*share, columns)

    def plane_of(self, form):
        """It ends at the form's last plane, since a copy may have more planes than its source."""
        return Var("its plane", 1 + max([0, *form.coefs]))

    def plane_weights(self, form, plane):
        return self.numbers(form.coefs.get(i, 0) for i in range(plane.size))(plane)

    def halves(self, X):
        return Var("its side", self.cards // X.shape[1]), Var("card of its side", X.shape[1])

    def by_halves(self, X, card, entry):
        """entry(side, card of that side) for a card, which may be such a pair already."""
        side, c = self.halves(X)
        if isinstance(card, tuple) or not side.top:
            return entry(*card if isinstance(card, tuple) else (0, card))
        return (tie(card, live(side, c)) * entry(side, c if c.top else 0)).sum(*live(side, c))

    def bit_of_table(self, t, names, plane, near=True):
        X = self.near(t.handle) if near and t in self.ticking else self.reference(t.handle)
        X, (places, slots) = self.natural(t, X), natural_axes(t)
        place, slot, lane = (flat_index(axes, map(names.get, axes)) for axes in (places, slots, t.lanes))
        return self.by_halves(
            X, names[t.card], lambda side, c: X(aff(side) * size(places) + place, c, slot * t.width + plane, lane)
        )

    @cache
    def natural(self, t, X):
        """If the engine cuts its places anew, the same table with all of j2 among the slots."""
        if t.abreast == size(t.slots):
            return X
        p, c, row, lane, j2, r = variables(
            p=X.shape[0] // t.shape[2],
            c=X.shape[1],
            row=t.shape[2] * t.abreast * t.width,
            lane=32,
            j2=t.shape[2],
            r=t.abreast * t.width,
        )
        with in_field(None):
            return define(X.name, [p, c, row, lane], (tie(row, (j2, r)) * X((p, j2), c, r, lane)).sum(j2, r))

    @cache
    def relaid(self, h, slots):
        """The table's rules, for a leaf with so many slots and no other rows."""
        return Relaid(slots=slots, width=h.width, R=slots * h.width, rules=h.rules)

    def natural_claims(self, t, X):
        old, N = self.entry_claims(t.handle, X), self.natural(t, X)
        if N is X:
            return [old.bits, *old.zeros, *old.rules]
        new, parts = self.entry_claims(self.relaid(t.handle, slots := t.shape[2] * t.abreast), N), variables(
            its_j2=t.shape[2], its_slot=t.abreast, r=t.abreast * t.width
        )
        alike = [
            self.show(equal(f(p, c, rule, parts[:2], lane), g((p, parts[0]), c, rule, parts[1], lane)), [f, g, N])
            for f, g in zip(new.forms, old.forms)
            for p, c, rule, _, lane in [f.claim.free]
        ]
        return [
            self.show_by_parts(new.bits, {Var("row", N.shape[2]): parts[::2]}, by=[N, old.bits]),
            *(
                self.show_by_parts(
                    claim,
                    {Var("slot", slots): parts[:2]},
                    by=alike,
                    adding=[
                        (
                            own,
                            -ONE,
                            {Var("p", X.shape[0]): (Var("p", N.shape[0]), parts[0]), Var("slot", t.abreast): parts[1]},
                        )
                    ],
                )
                for claim, own in zip(new.rules, old.rules)
            ),
        ]

    def to_near(self, a):
        """Equations that turn the leaves of a tensor's terms into their versions of this tick."""
        return [self.congruence(leaf, self.ticking) for leaf in leaves_of(a.terms) if leaf.reads & self.ticking]

    @cache
    def congruence(self, leaf, ticking):
        old, new = self.leaf(leaf, False), self.leaf(leaf)
        by = [self.congruence(x, ticking) for x in children(leaf) if x.reads & ticking]
        if isinstance(leaf, Form) and (t := leaf.table) in ticking:
            by += [
                *(
                    self.natural(t, X)
                    for X in (self.reference(t.handle), self.near(t.handle))
                    if t.abreast != size(t.slots)
                ),
                self.same(t.handle),
            ]
        index = self.naming(leaf.axes).values()
        return self.show(equal(old(*index), new(*index)), [old, new, *by])


def flat_index(axes, index):
    return sum((aff(i) * size(axes[n + 1 :]) for n, (_, i) in enumerate(zip(axes, index))), aff(0))
