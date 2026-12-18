# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Checks that a function's rules leave its hashed tables one value, for any weights of their sizes (it needs z3).

Take two settings of all tables that keep the rules, and find form after form on which they must agree. Most follow
from one rule, as in unique.py. For the others z3 gets the rules of a few tables at one token, with all that is
settled as unknown numbers. Where such a rule adds up an axis, only two or three indices stand for it, with the range
of the whole sum. That part is a search and not a proof. It trusts unique.py, and bounds.py that no rule wraps.
"""

import re
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import gcd
from time import time

import z3

from plan import unique
from plan.bounds import Bounds, signed
from plan.tensors import Form, Map, Public, Virtual, size

GIVEN = r"(token|next)\d|noise|score|races|safeguard/marks"  # The client's check holds these, or they can only overstate a gap.
TOKEN = {"card": 0, "slot": 0, "span": 0, "tile": 0, "row": 0, "fold": 0, "keyspan": 0, "pos": 1} | {
    f"fold{n}": 0 for n in range(2, 64)
}
SECONDS, PATIENCE, MOST_VARIABLES = 20, 240, 500  # seconds for one question to z3, and for one step


def primitive(coefs):
    """A factor, and the form without it."""
    factor = gcd(*coefs.values()) * (1 if coefs[min(coefs)] > 0 else -1)
    return factor, tuple(sorted((i, c // factor) for i, c in coefs.items()))


def coefs_of(form):
    return dict(unique.key(form)[0])


def by_field(form, but=()):
    parts = (
        {i: form.coefs[i] for i in field if i in form.coefs and i not in but} for field in form.table.fields.values()
    )
    return [primitive(part) for part in parts if part]


def moved_axes(x, variables):
    """{axis: variable} where a factor is summed or renamed, but for a token's axes."""
    return {axis: v for axis, v in zip(x.axes, variables) if v != axis and v.size > 1 and v.base not in TOKEN}


class Forcing:
    def __init__(self, F):
        self.tables, self.bounds = F.tables, Bounds(F, F.weight_size)
        self.rules = self.waiting = [*self.bounds.rules, *sorted(self.bounds.wholes, key=repr)]
        # that are settled,
        self.planes = {t: set(range(t.width) if re.fullmatch(GIVEN, t.name) else ()) for t in F.tables}
        self.pins = {t: () for t in F.tables}  # and other forms that are
        self.parts = defaultdict(set)  # (table, axis) -> the indices at which all of the table is
        self.case = {}  # axis -> the only indices that count for now
        self.cached, self.tried, self.searched = {}, set(), ()

    # What is still open

    def open_part(self, t, coefs):
        return {i: c for i, c in coefs.items() if i not in self.planes[t] and c}

    def pinned(self, t, coefs):
        return ((primitive(coefs)[1], 0), 0) in self.pins[t]

    def images(self, term):
        """The values that maps leave to some of a term's variables."""
        return {
            vs[-1]: set(x.data.flat)
            for x, vs in term.factors
            if isinstance(x, Map) and x.data is not None and len(x.target) == 1
        }

    def terms(self, a):
        terms = a.definition.terms if isinstance(a, Virtual) else a.terms
        return (
            [t for t in terms if all(own & self.case.get(v, own) for v, own in self.images(t).items())]
            if self.case
            else terms
        )

    def open_factors(self, term):
        return [
            (x, vs)
            for x, vs in term.factors
            if self.open(x)
            and not (
                isinstance(x, Form)
                and any(
                    own <= self.parts[x.table, x.axes[vs.index(v)]] for v, own in self.images(term).items() if v in vs
                )
            )
        ]

    def open(self, a):
        """The tables of which a tensor reads something unsettled."""
        if a not in self.cached:
            if all(t not in self.planes or len(self.planes[t]) == t.width for t in a.reads):
                self.cached[a] = frozenset()
            elif isinstance(a, Form):
                coefs = self.open_part(a.table, coefs_of(a))
                self.cached[a] = frozenset(
                    [a.table] if coefs and (a.table in self.searched or not self.pinned(a.table, coefs)) else ()
                )
            else:
                self.cached[a] = frozenset().union(
                    *(self.open(x) for term in self.terms(a) for x, _ in self.open_factors(term))
                )
        return self.cached[a]

    # Steps within one entry

    def pin(self, t, coefs, modulus=0):
        """Notes that a form is settled, perhaps only by a modulus. Returns whether that is news."""
        if not (coefs := self.open_part(t, coefs)):
            return False
        pin = (tuple(sorted(coefs.items())) if modulus else primitive(coefs)[1], 0), modulus
        if pin in self.pins[t]:
            return False
        rules = tuple(tuple(map(unique.key, rule)) for rule in t.entry_rules)
        self.pins[t] += (pin,)
        self.planes[t].update(form[0][0] for (form, _), m in simplified(rules, pin) if len(form) == 1 and not m)
        for field in t.fields.values():
            pins = self.pins[t] + tuple((unique.plane(i), 0) for i in sorted(self.planes[t]))
            if (left := tuple(unique.plane(i) for i in field if i not in self.planes[t])) and not unique.two_settings(
                rules, pins, left
            ):
                self.planes[t].update(field)
        self.cached = {}
        return True

    def settle(self, t):
        self.planes[t], self.cached = set(range(t.width)), {}
        return True

    def alone(self, t):
        if not t.hashed and all(self.open(a) <= {t} for a in t.rules + [a for a, _ in t.wholes]):
            return self.settle(t)
        for a in (a for a in self.waiting if t in a.reads and self.open(a) == {t}):
            needs, ((coefs, _), modulus) = unique.pin_of(a, t, self.bounds.whole_range(a) * (a in self.bounds.wholes))
            if not any(self.open(t.form(dict(form))) for form, _ in needs) and self.pin(t, dict(coefs), modulus):
                return True

    # Steps for z3

    def together(self, t, near, most=1):
        sets = {self.open(a) for a in self.waiting if t in a.reads and t in self.open(a) and self.open(a) <= near}
        sets |= {
            own | self.open(a)
            for own in sets
            for a in self.waiting
            if own & a.reads and own & self.open(a) and self.open(a) <= near
        }
        for tables in sorted(
            sets | {a | b for a, b in combinations(sets, 2)},
            key=lambda own: (len(own), sorted(map(self.tables.index, own))),
        ):
            rules = tuple(a for a in self.waiting if tables & a.reads and self.open(a) and self.open(a) <= tables)
            state = rules, str(self.case), frozenset((x, len(self.pins[x])) for x in tables)
            if len(tables) <= most and state not in self.tried and time() < self.deadline:
                self.tried.add(state)
                if sum(self.pin(form.table, form.coefs) for form in self.search(tables)):
                    return True

    def search(self, tables):
        self.searched, self.cached = tables, {}  # z3 must see what lies behind their pins.
        rules = tuple(a for a in self.rules if tables & a.reads and self.open(a) and self.open(a) <= tables)
        attempts = product(
            dict.fromkeys(tuple(filter(test, rules)) for test in (self.is_local, self.is_plain, None)), range(4)
        )
        forms = next(filter(None, (Search(self, tables, *attempt).run() for attempt in attempts)), [])
        self.searched, self.cached = (), {}
        return forms

    def is_local(self, a):
        return all(
            not moved_axes(x, vs) and (isinstance(x, Form) or self.is_local(x))
            for term in self.terms(a)
            for x, vs in self.open_factors(term)
        )

    def is_plain(self, a):
        """Whether it multiplies open numbers by nothing open but bits."""
        terms = [[x for x, _ in self.open_factors(term)] for term in self.terms(a)]
        return all(
            all(isinstance(x, Form) or self.is_plain(x) for x in own)
            and sum(len(getattr(x, "coefs", "")) != 1 for x in own) < 2
            for own in terms
        )

    def in_parts(self, t):
        """Some of a table's entries may depend on others, which maps pick out."""
        cases = {
            (v, frozenset(own))
            for a in self.waiting
            if t in self.open(a)
            for term in a.terms
            for v, own in self.images(term).items()
            if v in t.axes and v not in TOKEN
        }
        cases |= {
            (axis, frozenset(range(axis.size)).difference(*(own for v, own in cases if v == axis))) for axis, _ in cases
        }
        for axis, own in sorted((v, sorted(own)) for v, own in cases if not own <= self.parts[t, v]):
            before, self.case, self.cached = (set(self.planes[t]), self.pins[t]), {axis: set(own)}, {}
            while self.alone(t) or self.together(t, {t}):
                pass
            done = len(self.planes[t]) == t.width
            (self.planes[t], self.pins[t]), self.case, self.cached = before, {}, {}
            if done:
                self.parts[t, axis].update(own)
                return len(self.parts[t, axis]) < axis.size or self.settle(t)

    def unforced(self, by_hand=""):
        """Each "table.field" at which the argument sticks. It goes on as if these were settled, and doesn't try those argued by hand."""
        while waiting := [a for a in self.waiting if self.open(a)]:
            self.waiting, left = waiting, frozenset().union(*map(self.open, waiting))
            first = [t for t in self.tables if t in left][:9]
            if any(map(self.alone, first)):
                continue
            hashed, self.deadline = [t for t in first if t.hashed][:3], time() + PATIENCE
            fields = {
                t: [name for name, field in t.fields.items() if not self.planes[t].issuperset(field)] for t in hashed
            }
            argued = {t: [name for name in fields[t] if re.fullmatch(by_hand, f"{t}.{name}")] for t in hashed}
            searches = (
                self.together(t, set(first), most) or self.in_parts(t)
                for most in range(1, 5)
                for t in hashed
                if not argued[t]
            )
            if argued[t := hashed[0]] or not any(searches):
                name, *_ = argued[t] + fields[t]
                yield f"{t}.{name}"
                self.pin(t, getattr(t, name).coefs)


simplified = cache(unique.simplified)


class TooLarge(Exception):
    pass


def added(value):
    """A value is a list of (coefficient, 1 or a z3 bit or integer)."""
    return z3.Sum([z3.IntVal(0)] + [z3.If(x, c, 0) if z3.is_bool(x) else c * x for c, x in value if c])


class Search:
    """Two settings of some tables at one token. Depth 1 adds the entry rules of tables that have few, 2 all, and 3 nearby settled rules."""

    def __init__(self, forcing, tables, rules, depth):
        self.f, self.tables, self.rules, self.depth = forcing, sorted(tables, key=forcing.tables.index), rules, depth
        self.samples, self.forms = {}, {}
        self.stretch = {}  # (table, plane) -> how many entries one may stand for
        self.variables, self.entries, self.facts, self.products = {}, defaultdict(dict), [], {}
        for a in rules:
            self.survey(a)
        fine = [t for t in self.tables if depth > (len(t.entry_rules) > 2)]
        self.entry_rules = {t: self.near_rules(t) if t in fine else [] for t in tables}
        self.forms |= {t.number(field): None for t in fine if t.hashed for field in t.fields.values()}
        self.numbers = {t: self.numbers_of(t) for t in tables}

    def near_rules(self, t):
        """The entry rules with a factor whose planes all came up, in the rules or in such an entry rule."""
        planes = {i for table, i in self.stretch if table is t}
        for _ in range(2):
            rules = [
                pair
                for pair in t.entry_rules
                if len(pair) == 2
                and any((own := self.f.open_part(t, x.coefs)) and planes.issuperset(own) for x in pair)
            ]
            planes.update(i for f, g in rules for i in f.coefs | g.coefs)
        return [(self.plainer(f), self.plainer(g)) for f, g in rules]

    def plainer(self, form):
        """A form that is 0 in the same cases."""
        return form.table.number(sorted(form.coefs)) if not form.c0 and min(form.coefs.values()) > 0 else form

    def sample(self, axes, *more):
        for axis in (axis for axis in axes if axis.base not in TOKEN):
            self.samples.setdefault(axis.base, {0, axis.size - 1}).update(i for i in more if i < axis.size)

    def survey(self, a):
        for term in filter(self.f.open_factors, self.f.terms(a)):
            images = self.f.images(term)
            picked = any(
                isinstance(x, Form) and x.table.form(x.coefs, x.c0) in self.f.bounds.one_hots for x, _ in term.factors
            )
            self.sample(v for x, variables in term.factors if isinstance(x, Public) for v in variables if v in a.axes)
            for v in images.keys() & a.axes:
                self.sample([v], min(images[v]))
            for x, variables in self.f.open_factors(term):
                moved = moved_axes(x, variables)
                self.sample([*moved, *moved.values()], len(moved) == 1)
                if isinstance(x, Virtual):
                    self.survey(x)
                    continue
                self.forms[x], count = None, size(
                    v for v in moved.values() if not (v in a.axes or v in images or picked)
                )
                self.stretch |= {
                    (x.table, i): max(self.stretch.get((x.table, i), 1), Fraction(count - 1, 2)) for i in x.coefs
                }

    def numbers_of(self, t):
        """Open planes that all forms read in one ratio count as one number, {plane: weight}."""
        forms = [coefs_of(x) for x in (*self.forms, *sum(self.entry_rules[t], ())) if x.table is t]
        numbers = defaultdict(dict)
        for i in (i for i in range(t.width) if i not in self.f.planes[t]):
            if column := {k: x[i] for k, x in enumerate(forms) if i in x}:
                weight, ratio = primitive(column)
                numbers[ratio][i] = weight
        return [dict(primitive(number)[1]) for number in numbers.values()]

    def indices(self, v):
        if v.base in self.f.case:
            return [min(self.f.case[v.base])]
        return sorted(map(int, self.samples.get(v.base, [TOKEN.get(v.base, 0)])))

    def variable(self, name, least=-(2**200), most=2**200):
        if name not in self.variables:
            if len(self.variables) > MOST_VARIABLES:
                raise TooLarge
            x = self.variables[name] = (z3.Bool if (least, most) == (0, 1) else z3.Int)(f"x{len(self.variables)}")
            self.facts += [] if z3.is_bool(x) else [least <= x, x <= most]
        return self.variables[name]

    def number(self, name, weights, times=1):
        return self.variable(name, *(int(times * sum(pick(c, 0) for c in weights)) for pick in (min, max)))

    def form(self, x, index, side, settled=False):
        t, value = x.table, [(x.c0, 1)]
        earlier = dict(zip(t.axes, index)).get("pos", TOKEN["pos"]) < TOKEN["pos"]  # settled, by induction
        own = {} if settled or earlier else self.f.open_part(t, x.coefs)
        value += [(factor, self.number((t, part, index), dict(part).values())) for factor, part in by_field(x, own)]
        for number in self.numbers[t] if own else ():
            self.entries[t][index] = None
            if (i := min(number)) in own:
                times = self.stretch.get((t, i), 1) if len(number) > 1 else 1
                value.append((own[i] // number[i], self.number((t, i, index, side), number.values(), times)))
        return [(c, y) for c, y in value if c]

    def leaf(self, x, index, side):
        if isinstance(x, Form):
            return [(1, self.variable((x, index, side)))] if x.varying else self.form(x, index, side)
        if (x, index, side) not in self.variables:
            divisor, y = self.f.bounds.divisor(x), self.variable((x, index, side))
            self.is_zero([(-divisor, y), *self.tensor(x, dict(zip(x.axes, index)), side, divisor)])
        return [(1, self.variables[x, index, side])]

    def settled(self, factors, at):
        """One value for each group of factors that share a summed variable."""
        while factors:
            group, summed = factors[:1], set()
            while summed != (summed := {v for _, vs in group for v in vs if v not in at}):
                group = [factor for factor in factors if summed.intersection(factor[1])]
            factors, (x, variables) = [factor for factor in factors[1:] if not summed.intersection(factor[1])], group[0]
            index, order = tuple(map(at.get, variables)), [v for _, vs in group for v in vs]
            if not summed and isinstance(x, Form) and not x.varying:
                yield self.form(x, index, None, settled=True)
            elif not summed and isinstance(x, Public) and x.data is not None:
                yield [(signed(int(x.data[index])), 1)]
            else:
                name, most = tuple(
                    (y, tuple(at.get(v, ~order.index(v)) for v in vs)) for y, vs in group
                ), self.f.bounds.product(tuple(group), summed)
                yield [(1, self.variable(name, -most, most))]

    def term(self, factors, unsettled, at, side):
        for i, (x, variables) in enumerate(factors):
            if isinstance(x, Map) and x.data is not None and at.keys() >= set(source := variables[: len(x.source)]):
                target = {
                    v: int(index[tuple(map(at.get, source))]) for v, index in zip(variables[len(source) :], x.indices())
                }
                return (
                    self.term(factors[:i] + factors[i + 1 :], unsettled, at | target, side)
                    if target | at == at | target
                    else []
                )
        for v in (v for _, variables in unsettled for v in variables if v not in at):
            return [part for i in self.indices(v) for part in self.term(factors, unsettled, at | {v: i}, side)]
        value, *others = [self.leaf(x, tuple(map(at.get, variables)), side) for x, variables in unsettled] + [[(1, 1)]]
        for i, other in enumerate(
            [*others, *self.settled([factor for factor in factors if factor not in unsettled], at)]
        ):
            value = self.times(value, other, (factors, *at.items(), i))
        return value

    def times(self, a, b, name):
        """Unless a factor is made of bits, all that z3 learns is how the product grows from one setting to the other."""
        for bits, value in (a, b), (b, a):
            if len(a) * len(b) < MOST_VARIABLES and all(type(x) is int or z3.is_bool(x) for _, x in bits):
                return [
                    (
                        c * d,
                        (
                            y
                            if type(x) is int
                            else x if type(y) is int else z3.And(x, y) if z3.is_bool(y) else z3.If(x, y, 0)
                        ),
                    )
                    for c, x in bits
                    for d, y in value
                ]
        if (factor := gcd(*(c for c, x in a if type(x) is not int))) > 1:
            rest = self.times([(c // factor, x) for c, x in a if type(x) is not int], b, name)
            return self.times([(c, x) for c, x in a if type(x) is int], b, name) + [(factor * c, x) for c, x in rest]
        own = added(a), added(b), z3.Function("times", *[z3.IntSort()] * 3)(added(a), added(b))
        other = self.products.setdefault(name, own)
        for (x, y, xy), (u, v, uv) in [(own, other), (other, own)] * (own is not other):
            growth = z3.If(x < u, v, 0) + z3.If(y < v, z3.If(x < u, u - 1, u), 0)
            self.facts.append(z3.Implies(z3.And(0 <= x, x <= u, 0 <= y, y <= v), xy + growth <= uv))
        return [(1, own[2])]

    def tensor(self, a, at, side, scale=1):
        for t in self.f.terms(a):
            value = self.term(
                t.factors, unsettled := self.f.open_factors(t), {v: 0 for v in t.variables if v.size == 1} | at, side
            )
            if not unsettled and any(x in self.f.bounds.facts for x, _ in t.factors):
                most = self.f.bounds.term(t, set(t.variables) - set(a.axes))
                self.facts += [-most <= added(value), added(value) <= most]
            yield from ((signed(scale * t.coef) * c, x) for c, x in value)

    def is_zero(self, value):
        """The heavy terms' total gets a name wherever they have a large common factor, so that z3 sees packed numbers."""
        heavy, factor = [], 0
        for c, x in sorted((part for part in value if part[0]), key=lambda part: -(part[0] & -part[0])):
            if factor > 16 * gcd(factor, c) and len(heavy) > 1:
                self.facts.append((total := z3.FreshInt()) == added([(d // factor, y) for d, y in heavy]))
                self.facts.append(z3.Or(total < 0, total == 0, total > 0))
                heavy = [(factor, total)]
            heavy, factor = heavy + [(c, x)], gcd(factor, c)
        self.facts.append(added(heavy) == 0)

    def state(self, a, sides):
        for index, side in product(product(*map(self.indices, a.axes)), sides):
            if a in self.f.bounds.wholes:
                self.leaf(a, index, side)
            else:
                self.is_zero(self.tensor(a, dict(zip(a.axes, index)), side))

    def state_all(self):
        for a in self.rules:
            self.state(a, "ab")
        stated = set(self.f.bounds.wholes)
        for _ in range(2 * (self.depth == 3)):  # Settled rules may tell more about the settled forms that came up.
            names = {name[:2] for name in self.variables}
            for a in (a for a in self.f.rules if a not in stated and not self.f.open(a)):
                if any(
                    (x.table, part) in names
                    for t in a.terms
                    for x, _ in t.factors
                    if isinstance(x, Form)
                    for _, part in by_field(x)
                ):
                    stated.add(a), self.state(a, "a")
        for t, entries in self.entries.items():
            for pair, index, side in product(self.entry_rules[t], list(entries), "ab"):
                self.facts.append(z3.Or([added(self.form(x, index, side)) == 0 for x in pair]))
            if self.entry_rules[t] and any(
                rule[2:] for rule in t.entry_rules
            ):  # z3 doesn't get these, but the signs that follow
                rules = tuple(tuple(map(unique.key, rule)) for rule in t.entry_rules)
                signs = (sign * x for x in self.forms if x.table is t and not x.varying for sign in (1, -1))
                for x in (x for x in signs if not unique.can_be_negative(rules, unique.key(x))):
                    self.facts += [
                        added(self.form(x, index, side)) >= 0 for index, side in product(list(entries), "ab")
                    ]

    def solve(self, *claims):
        solver = z3.Solver()
        solver.set(timeout=1000 * SECONDS), solver.add(*self.facts, *claims)
        return solver.check(), solver

    def run(self):
        """Further forms that z3 finds to be the same in both settings."""
        try:
            self.state_all()
            return self.same_forms()
        except TooLarge:
            return []

    def same_forms(self):
        found, models, tries = [], [], 2
        for x in sorted(self.forms, key=lambda x: (len(x.coefs) > 1, not x.table.hashed)):
            if (
                x.varying
                or not self.f.open(x)
                or self.f.pinned(x.table, self.f.open_part(x.table, x.coefs))
                or not self.entries[x.table]
            ):
                continue
            pairs = [[added(self.form(x, index, side)) for side in "ab"] for index in list(self.entries[x.table])]
            claim = z3.Or([a < b for a, b in pairs])
            if tries and not any(z3.is_true(model.eval(claim)) for model in models):
                answer, solver = self.solve(claim)
                models, tries = models + ([solver.model()] if answer == z3.sat else []), tries - (answer == z3.unknown)
                if answer == z3.unsat:
                    found.append(x)
                    self.facts += [a == b for a, b in pairs]
        return (
            found if found and self.solve()[0] != z3.unsat else []
        )  # On so few indices the rules might have no setting at all.
