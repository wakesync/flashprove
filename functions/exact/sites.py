# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tables of entries (gadgets.py) and of long numbers, with their rules (FUNCTION.md, section 2)."""

from fractions import Fraction
from functools import cache
from math import inf
from types import SimpleNamespace

from functions.exact.format import (
    BLOCK,
    GRID,
    POINT,
    STORE,
    cell_bytes,
    distance_bytes,
    entry,
    grid_bytes,
    square_words,
)
from functions.exact.gadgets import SLACK
from functions.exact.order import FORMS, Order
from plan.cuts import classes
from plan.folds import expanded
from plan.program import ceil_div, round_up, row_major
from plan.rationals import rational
from plan.tensors import Axis, Form, Leaf, Map, Public, Tensor, Term, Virtual, Weight, flat, size, sizes

ROWS = 256  # in a place
OF_DISTANCES = "psi", "distance", "D", "B", "B1", "B2"
OUTPUTS = "value", "highest", "masked", "cell"
assert BLOCK <= 4 * SLACK**2, "a block could hide a sum outside its cell"


def two(e):
    return Fraction(2) ** e


def tail(axes, n):
    """The last axes, with so many entries."""
    return next(axes[i:] for i in reversed(range(len(axes))) if size(axes[i:]) == n)


def fields_of(kinds):
    return {f"{name}_{i}": n for i, kind in enumerate(kinds) for name, n in entry(kind).fields.items()}


def idle_entry(kinds):
    """The planes for the sum 0. A score is masked."""

    def codes(kind, S):
        key, n = (e := entry(kind)).code(S, *[True] * (kind == "score"))
        return key, n, *e.measure(S - e.boundary(key, n))

    bits = []
    for kind in kinds:
        *own, D, phi = codes(first := kind.removesuffix("/second"), 0)
        planes = (
            entry(kind).planes(*own, D)
            if kind == first
            else entry(kind).planes(*codes(kind, phi)[:4]) | {"short": entry("margin").planes(0, 0, 0, D)["short"]}
        )
        bits += [planes[name] >> b & 1 for name, n in entry(kind).fields.items() for b in range(n)]
    return tuple(bits)


def view(t, i, kind):
    return SimpleNamespace(bit=t.bit, never=t.never, **{name: getattr(t, f"{name}_{i}") for name in entry(kind).fields})


def roles_of(sites, *only):
    return {role: x for i, site in enumerate(sites) for role, x in site.roles(str(i), *only).items()}


@cache
def reads_planes(a):
    """Whether it reads more of a prescribed entry than the rule of a block fixes."""
    if isinstance(a, Virtual):
        return getattr(a, "role", None) not in OUTPUTS and reads_planes(a.definition)
    if isinstance(a, Leaf):
        return isinstance(a, Form) and bool(a.table.on_copy)
    return any(reads_planes(leaf) for term in a.terms for leaf, _ in term.factors)


@cache
def grid_of(a):
    """Its entries are multiples of two to this power."""
    match a:
        case Virtual():
            return grid_of(a.definition)
        case Form():
            return min(grid_of(c) for c in (a.c0, *a.coefs.values()) if c)
        case Public(data=None):
            return 0  # a layout's bits
        case Public():
            return min(grid_of(c) for c in a.data.flat if c)
        case Leaf(grid=int(grid)):
            return grid
        case Weight():
            return (
                0 if a.name.endswith(("/sources", "/unused", "/awake", "/live")) else GRID
            )  # once.py shows that those are bits.
        case Map():
            return 0
        case Tensor():
            return min(grid_of(coef) + sum(grid_of(leaf) for leaf, _ in factors) for coef, factors in a.terms)
    n, denominator = rational(a).as_integer_ratio()
    assert denominator.bit_count() == 1
    return (n & -n).bit_length() - denominator.bit_length()


class Sums:
    """Exact numbers that the pass leaves for the prover. A copy takes those that are 'drawn' along."""

    table = None

    def __init__(self, F, name, axes, kind="sums"):
        self.F, self.name, self.axes, self.kind, self.n = F, name, flat(axes), kind, size(flat(axes)[1:])
        sizes = ({"distances": distance_bytes(kind, self.n)} if entry(kind).words else {}) | (
            {"cells": cell_bytes(self.n)} if entry(kind).cell.fields else {}
        )
        self.buffers = {role: F.buffer(f"{name}/{role}", "raw", n) for role, n in sizes.items()}

    def roles(self, prefix="", *only):
        return {prefix + role: self.buffers[role] for role in only or self.buffers}

    def part(self, role, definition):
        return self.own(role, self.F.stored(f"{self.name}/{role}", definition, self.axes, "late"))

    def own(self, role, a):
        a.site, a.role, a.source = (
            self,
            role,
            () if role == "sum" else ("distances" if role in OF_DISTANCES else "cells",),
        )
        a.make = lambda: self.write(a)
        return a

    def write(self, part):
        """The GPU prover reads the codes in its place."""
        args, reads = {"site": self.kind, "part": part.role}, self.roles("", *part.source)
        if hasattr(part, "grids"):
            args["row"], reads["grids"] = self.table.row, part.grids
        codes = next(iter(reads.values())).buffer
        self.F.program.coded[part.array.buffer] = codes, args | {"codes": codes.name} | {
            role: x.buffer.name for role, x in reads.items()
        }
        self.F.call("exact_part", args, reads, {"out": part.array})

    def equals(self, S, kept=False):
        """If they are kept, a copy's rules read them and not their definition."""
        self.S, self.kept, self.distance = S, kept, self.part("distance", S)
        return self.distance

    def draw(self, copy, writes, *only):
        args = {"site": self.kind, "entries": self.n, "run": 32 * size(copy.slots)}
        self.F.call("exact_draw", args, {"places": copy.link.array} | self.roles("in_", *only), writes)


class Site(Sums):
    """One entry in each slot and lane of a table. Other rules may read only its value, highest, masked and the form zero."""

    def __init__(self, F, name, table, kind, forms):
        super().__init__(F, name, table.axes, kind)
        self.table, self.forms, self.grid, cell = table, forms, entry(kind).grid, entry(kind).cell
        for role in sorted(role for role in forms.keys() & FORMS if not isinstance(forms[role], int)):
            form = table.form(forms[role].coefs, forms[role].c0)
            setattr(self, role, a := self.part(role, form * two(-POINT) if role in ("B1", "E1") else form))
            a.folded_by = table, a
        self.B = self.part("B", self.B1 * self.B2) if entry(kind).words else None
        self.boundary = self.line * two(cell.line_unit) if "line" in forms else 0
        if "F1" in forms:  # ../hybrid
            self.E = self.E2 * forms["E1"] * two(-POINT)
            self.value = self.part(
                "value", self.F2 * self.part("mantissa", self.size * self.size) * forms["F1"] * two(-POINT)
            )
        elif "E1" in forms:
            self.E = self.part("E", self.E1 * self.E2)
            self.value = self.part(
                "value", self.E * (self.part("mantissa", self.size * self.rate) if "rate" in forms else self.size)
            )
        if "edge" in forms:
            self.boundary += self.E * self.edge * two(cell.edge_unit)

    def equals(self, S):
        self.S, self.distance = S, self.part("distance", S - self.boundary)
        self.psi = self.part("psi", self.distance * self.B - self.D - two(-1))

    def strictly(self, short):
        """A copy's rule on this field of its second entry."""
        return self.table.form(self.forms["short"].coefs) - short


class Words:
    """A hashed table whose lanes are the bits of a word. Each field is a tensor of integers that aren't negative."""

    def __init__(self, sites, name, fields, rows, features):
        self.sites, self.n, self.firsts, first = sites, round_up(sum(fields.values()), 4), {}, 0
        self.table = sites.F.table(
            name,
            (rows, features),
            Axis(f"word{self.n}", self.n),
            sites.bit,
            {"on": 1},
            chunk=features,
            hashed=True,
            rows=ROWS,
        )
        for field, count in fields.items():
            setattr(self, field, self.number(f"{name}/{field}", first, count))
            self.firsts[field], first = first, first + count

    def number(self, name, first, count):
        F, t, public = self.sites.F, self.table, self.sites.public
        weights = public(t.slots, first, tuple(2 ** (32 * i) for i in range(count))) * public(
            t.lanes, 0, tuple(2**i for i in range(32))
        )
        a = F.stored(name, (t.on * weights).sum(t.slots, t.lanes), t.axes[:-2], "late")
        a.role, a.make = "words", lambda: F.call(
            "exact_words", {"words": self.n, "first": first, "count": count}, {"table": t}, {"out": a.array}
        )
        return a

    def pick(self, field, values):
        """The sum of the values at the field's ones."""
        t = self.table
        return (t.on * self.sites.public(t.axes[-2:], 32 * self.firsts[field], tuple(values))).sum(t.slots, t.lanes)


class Sites:
    order, recut = Order, [["score"]]

    def __init__(self, F):
        self.F, self.tick, self.bit = F, F.tick, Axis("bit", 32)
        self.unhashed, self.unchecked = [], []  # tables for the next root A; those whose sites' rules join after it
        self.uploads = (
            []
        )  # weights to fetch, each after so many of this tick's late sum-checks, or from 100 on at its draw
        self.tight, self.lent = 0, []  # Where memory is tight, this tick's tables lend some of theirs.
        self.resting = []  # buffers that are dropped after this tick
        F.before_tick, F.lead = self.before_tick, lambda *args: self.order(*args, self.upload).run()

    def lend(self, t):
        """The scores' cells leave room for the check sums, and other tables' planes for the late sum-checks.
        If tight is 2, so do the codes of q and k, and the scores' planes."""
        site = t.sites[0]
        for *call, _ in t.calls * (self.tight > 1):
            site.buffers = Sums(self.F, site.name, site.axes, site.kind).buffers
            self.F.call(*call, site.roles())
        if scores := site.kind == "score":
            self.cells_again(t)
        if self.tight > scores:
            if not t.hashed:
                with self.F.program.recipe():
                    self.lay(t, True)
            self.F.program.drop(t.planes)

    def upload(self, done):
        while self.lent:
            self.lend(self.lent.pop())
        while self.uploads and self.uploads[0][0] <= done:
            self.F.fetch(self.uploads.pop(0)[1])

    def cells_again(self, t, slots=1):
        buffers = t.sites[0].buffers
        buffers["cells"] = self.F.buffer(t.sites[0].name + "/cells", "raw", cell_bytes(t.sites[0].n))
        self.F.call(
            "exact_restore",
            {"sites": ["score"], "slots": slots},
            {"bits": t.handle.planes} | roles_of(t.sites, "distances"),
            roles_of(t.sites, "cells"),
        )

    @cache
    def public(self, axes, first, values):
        return self.F.public(axes, [0] * first + [*values] + [0] * (size(axes) - first - len(values)))

    def number(self, bits, axes):
        """What the bits spell along these axes."""
        for i, axis in enumerate(axes):
            bits = bits * self.public((axis,), 0, tuple(1 << k * size(axes[i + 1 :]) for k in range(axis.size)))
        return bits.sum(axes)

    def words(self, name, fields, rows, features=()):
        w = Words(self, name, fields, [a for a in flat(rows) if not a.is_card], features)
        self.unhashed.append(w.table)
        return w

    def table(self, name, kinds, rows, features, slots=1, chunk=None, hashed=False):
        """Its .sites are of these kinds, and each may read those before it. So many axes ahead of the lanes are slots."""
        rows, features = [a for a in flat(rows) if not a.is_card], flat(features)
        lanes = tail(features, 32)
        outer = features[: len(features) - len(lanes) - slots]
        t = self.F.table(
            name,
            (rows, outer),
            features[len(outer) : -len(lanes)],
            lanes,
            fields_of(kinds),
            chunk=chunk or outer,
            hashed=hashed,
            rows=ROWS * (hashed or kinds in self.recut),
        )  # A copy would read a matrix product's input once for each slot.
        t.block, t.row = (rows[-1], *tail(features, 128)), size(features)
        assert size(t.block) == BLOCK
        forms = [entry(kind).read(view(t, i, kind)) for i, kind in enumerate(kinds)]
        self.add_sites(t, kinds, forms)
        if hashed:
            self.code(t)
            self.unhashed.append(t)
            self.unchecked.append(t)
            return t
        t.sources = lambda others=t.sources: others().union(
            *(site.S.reads for site in t.sites if entry(site.kind).words)
        ) - {t}
        t.on_copy = lambda copy: self.copy(copy, kinds, forms)
        return t

    def code(self, t):
        self.F.code_bits(t, [form for i, s in enumerate(t.sites) for form in entry(s.kind).hashed(view(t, i, s.kind))])

    def add_sites(self, t, kinds, forms):
        def fold(asked):
            reads, writes = {}, {}
            for a, (weights, out) in asked.items():
                i = str(t.sites.index(a.site))
                reads |= a.site.roles(i, *a.source) | {f"{i}{a.role}_weights": weights}
                writes[f"{i}{a.role}_fold"] = out
            self.F.call(
                "exact_fold",
                {"sites": kinds, "J1": size(t.j1), "A": size(t.along), "J2": size(t.j2), "slots": size(t.slots)},
                reads,
                writes,
            )

        t.sites = [
            Site(self.F, f"{t.name}/{kind.removeprefix('long_').removeprefix('wide_').removeprefix('normed_')}", t, kind, own)
            for kind, own in zip(kinds, forms)
        ]
        t.one_point, t.fold_call, t.calls = True, fold, []  # The calls make codes just before they are laid.

    def copy(self, copy, kinds, forms):
        """A copy's sites have the sums of the drawn places, and a hashed table of second entries holds their phi to [0, 1)."""

        def drawn(leaf):
            if leaf not in own and getattr(leaf, "role", None) == "distance":
                sums, few = leaf.site, Sums(self.F, leaf.site.name + "/copy", copy.axes)
                sums.draw(copy, few.roles())
                own[leaf] = few.equals((copy.link * leaf).sum(place) if sums.kept else restrict(sums.S))
            assert leaf in own or t not in leaf.reads
            return leaf in own

        def restrict(a):
            terms = []
            for coef, factors in (x for term in a.terms for x in expanded(term, a.axes)):
                factors = [
                    (own[leaf], copy.axes_of(variables, place)) if drawn(leaf) else (leaf, variables)
                    for leaf, variables in factors
                ]
                factors += [(copy.link, copy.link.axes)] * any(
                    v in place for _, variables in factors for v in variables
                )
                terms.append(Term(coef, tuple(factors)).renamed({v: v.fresh() for v in place}))
            return Tensor(copy.axes, terms)

        t, place, own, seconds = (
            copy.source,
            copy.link.target,
            {},
            [kind + "/second" for kind in kinds if entry(kind).second],
        )
        self.upload(inf)
        beside = self.F.table(
            copy.name + "/second", copy.place, copy.slots, copy.lanes, fields_of(seconds), chunk=copy.chunk, hashed=True
        )
        copy.fixed, copy.beside, beside.aside, beside.block, beside.row = True, beside, True, None, 128
        if getattr(t, "tenancy", None):
            beside.tenancy = t.tenancy._replace(idle=idle_entry(seconds))
        self.add_sites(copy, kinds, forms)
        self.add_sites(beside, seconds, [entry(kind).read(view(beside, i, kind)) for i, kind in enumerate(seconds)])
        unused = enumerate(beside.sites)
        for source, site in zip(t.sites, copy.sites):
            i, second = next(unused)
            copy.exact_rules.append(site.strictly(view(beside, i, second.kind).short))
            only = ["distances"] * (self.tight > 0 and kinds == ["score"])
            source.draw(copy, site.roles("", *only) | second.roles("second_"), *only)
            if only:
                self.cells_again(copy, t.abreast // size(copy.slots))
            site.equals(restrict(source.S))
            second.equals(site.psi + two(-1))
            own |= {getattr(source, role): getattr(site, role) for role in OUTPUTS if hasattr(site, role)}
        copy.exact_rules += map(restrict, t.exact_rules)
        self.unhashed.append(beside)
        self.unchecked.append(beside)

    def before_tick(self, ticking):
        """Lays the tables whose rules join now. Returns those of blocks and of second entries, which tick at once, and all that root A takes."""
        others = [a for a, _ in self.F.waiting] + [
            a
            for t in ticking
            for a in (*t.rules, *t.exact_rules, *(s.S for s in getattr(t, "sites", ()) if entry(s.kind).words))
        ]
        assert not any(map(reads_planes, others)), "a rule reads planes that a prescribed entry leaves free"
        tables, self.unchecked = self.unchecked + [t for t in ticking if hasattr(t, "sites") and not t.hashed], []
        if self.tight and any(t.sites[0].kind == "score" for t in tables):
            self.lent = [
                t
                for t in ticking
                if hasattr(t, "sites") and (not t.hashed or t.planes.buffer in self.F.program.recipes)
            ]
        while self.resting:
            self.F.program.drop(self.resting.pop())
        with self.F.tag("lay"):
            for t in tables:
                for call in t.calls:
                    self.F.call(*call)
                self.lay(t, t in ticking)
            squares = list(
                map(
                    self.squares,
                    classes(
                        [s for t in tables for s in t.sites if entry(s.kind).words], lambda s: square_words(s.kind)
                    ),
                )
            )
        hashed, self.unhashed = [t for t in self.unhashed if not t.fixed], []
        return squares + [t for t in tables if not t.block], hashed

    def lay(self, t, ticks):
        """Of a hashed store only the committed bits wait. Its planes and cells come back from these."""

        def make(**more):
            F.call("exact_lay", args | more, roles_of(t.sites), bits | {"table": t})
            p.lines[-1].optional = True
            p.drop(t.planes)

        F, p, args = self.F, self.F.program, {"sites": [s.kind for s in t.sites], "slots": t.abreast}
        if ticks or not t.coded or [type(entry(s.kind).cell) for s in t.sites] != [type(STORE)]:
            return F.call("exact_lay", args, roles_of(t.sites), {"table": t})
        bits, cells = {"bits": t.coded.planes}, roles_of(t.sites, "cells")
        t.coded.make, p.room = make, p.room or inf
        for output in {"table": t}, cells:
            with p.recipe():
                F.call("exact_restore", args, bits, output)
        self.resting += (t.planes, *cells.values())

    def squares(self, sites):
        """No block's sum of phi (1 - phi) is negative."""
        F, words, counts = self.F, square_words(sites[0].kind), [ceil_div(s.n, BLOCK) for s in sites]
        for s in (s for s in sites if s.table.block):  # A second entry's grid follows from its first's.
            assert grid_of(s.S) >= entry(s.kind).grid, f"the sums of {s.name} are finer than its last level"
        rows = round_up(ceil_div(sum(counts), 64), F.card.size)
        blocks = Axis(f"blocks{rows}", rows), Axis("block", 64)
        w = self.words(f"squares{len(F.ticked)}.{words}", {"total": words}, *blocks)
        listed = [{"site": s.kind, "entries": s.n, "row": s.table.row} for s in sites]
        reads, writes = roles_of(sites, "distances"), {"table": w.table}
        for i, s in enumerate(sites):  # for the GPU prover's first rounds
            writes[f"{i}grids"] = s.psi.grids = F.buffer(s.name + "/grids", "raw", grid_bytes(s.kind, counts[i]))
        F.call("exact_squares", {"words": words, "sites": listed}, reads, writes)
        F.exact(
            rule := w.total * two(32 - 32 * words)
            + sum(
                (self.blocks(s.table, sum(counts[:i]), blocks) * (s.psi * s.psi - two(-2))).sum(s.axes[1:])
                for i, s in enumerate(sites)
            )
        )
        rule.sites, w.table.aside = {s: (sum(counts[:i]), counts[i]) for i, s in enumerate(sites)}, True
        return w.table

    def blocks(self, t, first, target):
        """Sends each of a table's entries to the number of its block."""
        p, source = self.F.program, tuple(a for a in t.place + t.slots if a not in (t.block or t.slots))
        assert t.block or not BLOCK % (32 * size(t.slots)), f"{t} would cross a block"
        numbers = p.index(p.new("list", "blocks", **sizes(source)), steps=row_major(sizes(source)))
        link = Map(
            source,
            target,
            array=p.index(
                source, first, terms=[(numbers, per := 1 if t.block else BLOCK // (32 * size(t.slots)), 0, 1)]
            ),
        )
        link.first, link.per_block = first, per
        return link
