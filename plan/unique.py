# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Proves what a function owes about its tables (spec/PROTOCOL.md, section 2), with the CP-SAT solver:

- no entry rule's product can be negative;
- an entry of a prescribed table has at most one setting, whatever field values its rules read;
- a coded table's forms are bits, and tell all settings apart.

That the rules force the hashed tables too is left to forced.py.
"""

from fractions import Fraction
from functools import cache
from itertools import permutations
from math import gcd, isqrt, lcm

from ortools.sat.python import cp_model

from plan import bounds
from plan.folds import substitute
from plan.program import PRIME
from plan.tensors import Form, Tensor, Virtual

BASE = 256


def key(form):
    if form.varying:  # It is fixed once all planes that it may read are.
        form = form.table.number(range(form.table.varying.axes[-1].size - 1))
    return tuple(sorted(form.coefs.items())), form.c0


def extent(form):
    return sum(abs(c) for _, c in form[0]) + abs(form[1])


class Search:
    """A search for two settings of an entry, a and b. A sum is a list of (coefficient, bit or 1)."""

    def __init__(self, common=()):
        self.model = cp_model.CpModel()
        self.planes = {(side, i): x for i in common for x in [self.bit()] for side in "ab"}

    def bit(self):
        return self.model.NewBoolVar("")

    def value(self, form, side, sign=1):
        self.planes.update({(side, i): self.bit() for i, _ in form[0] if (side, i) not in self.planes})
        return [(sign * c, self.planes[side, i]) for i, c in form[0]] + [(sign * form[1], 1)]

    def number(self, most, unit=1):
        return [(unit << i, self.bit()) for i in range(most.bit_length())]

    def zero(self, total):
        """A bit that can be set only if the sum is 0. The solver's integers are short, so it adds column by column."""
        flag, carry = self.bit(), 0
        while max(abs(c) for c, _ in total) > BASE:
            digits = [(c + BASE // 2) % BASE - BASE // 2 for c, _ in total]
            column = carry + sum(d * x for d, (_, x) in zip(digits, total))
            carry = self.model.NewIntVar(-len(total), len(total), "")
            self.model.Add(column == BASE * carry).OnlyEnforceIf(flag)
            total = [((c - d) // BASE, x) for d, (c, x) in zip(digits, total)]
        self.model.Add(carry + sum(c * x for c, x in total) == 0).OnlyEnforceIf(flag)
        return flag

    def negative(self, total):
        return self.zero(total + [(1, 1)] + self.number(sum(abs(c) for c, _ in total)))

    def gap(self, form):
        return self.value(form, "a") + self.value(form, "b", -1)

    def products(self, rule, side):
        """The value of a rule with several products."""

        def both(x, y):
            self.model.AddMinEquality(z := self.bit(), [x, y])
            return z

        return [
            (c * d, both(x, y))
            for f, g in zip(rule[::2], rule[1::2])
            for c, x in self.value(f, side)
            for d, y in self.value(g, side)
            if c * d
        ]

    def keep(self, entry_rules, side):
        for rule in entry_rules:
            self.model.AddBoolOr(
                [self.zero(self.products(rule, side))]
                if rule[2:]
                else [self.zero(self.value(form, side)) for form in set(rule)]
            )

    def example(self):
        """The planes that are set in some solution, or None."""
        solver = cp_model.CpSolver()
        solver.parameters.num_workers, solver.parameters.linearization_level, solver.parameters.symmetry_level = 1, 0, 0
        if solver.Solve(self.model) != cp_model.INFEASIBLE:
            return {
                side: sorted(i for (s, i), x in self.planes.items() if s == side and solver.Value(x)) for side in "ab"
            }


@cache
def check_signs(entry_rules):
    for i, (f, g, *more) in enumerate(entry_rules):
        for sign in (1, -1) if more or f[0] != g[0] or abs(f[1] - g[1]) > 1 else ():
            s = Search()
            s.keep(entry_rules[:i], "a")
            s.model.AddBoolAnd(
                [s.negative(s.products(entry_rules[i], "a"))]
                if more
                else [s.negative(s.value(f, "a", sign)), s.negative(s.value(g, "a", -sign))]
            )
            found = s.example()
            assert found is None, f"entry rule {i} is negative with planes {found['a']} set"


@cache
def can_be_negative(entry_rules, form):
    s = Search()
    s.keep(entry_rules, "a")
    s.model.AddBoolAnd([s.negative(s.value(form, "a"))])
    return s.example() is not None


@cache
def two_settings(entry_rules, pins, forms):
    """Two settings that keep the entry rules and agree on the pins, but differ on one of the forms."""
    s = Search(common=[form[0][0][0] for form, modulus in pins if len(form[0]) == 1 and not modulus])
    for side in "ab":
        s.keep(entry_rules, side)
    for form, modulus in *pins, *(
        (f, 0) for f, *others in entry_rules if others == [f]
    ):  # The solver is slow to subtract two counts.
        most = modulus and extent(form) // modulus
        s.model.AddBoolOr([s.zero(s.gap(form) + s.number(2 * most, modulus) + [(-most * modulus, 1)])])
    s.model.AddBoolOr([s.negative(s.gap(form)) for form in forms])  # a and b may change places
    return s.example()


def fraction(x):
    """A field element as an integer, as an integer over a power of two, or else as the smallest fraction."""
    signed = [Fraction((x * 2**k + PRIME // 2) % PRIME - PRIME // 2, 2**k) for k in range(96)]
    a, b, s, t = PRIME, x % PRIME, 0, 1
    while b > isqrt(PRIME // 2):
        a, b, s, t = b, a % b, t, s - a // b * t
    return min(*signed, Fraction(b, t), key=lambda f: abs(f.numerator) * f.denominator)


def forms_in(a, table):
    """The table's forms that a tensor reads."""
    if table not in a.reads or isinstance(a, Form):
        return {key(a)} if table in a.reads else set()
    terms = a.definition.terms if isinstance(a, Virtual) else a.terms
    return set().union(*(forms_in(leaf, table) for term in terms for leaf, _ in term.factors))


def pin_of(rule, table, whole_range):
    """A rule as (the forms that it needs, the pin that it then gives). A pin is (form, modulus or 0)."""
    needs, coefs, terms = set(), {}, list(rule.terms)
    while terms:
        term = terms.pop()
        (leaf, variables), *others = term.factors or [(None, ())]
        if isinstance(leaf, Form) and leaf.varying:
            leaf = leaf.table.varying.multiples.get(~min(leaf.coefs), leaf)
        if (
            isinstance(leaf, Virtual)
            and not others
            and table in leaf.reads
            and (leaf is rule or not is_quotient(leaf, table))
        ):
            terms += substitute(term, 0, rule.axes)
        elif (
            isinstance(leaf, Form)
            and not (others or leaf.varying)
            and leaf.table is table
            and variables == table.axes
            and set(variables) <= set(rule.axes)
        ):
            coefs |= {i: coefs.get(i, 0) + c * fraction(term.coef) for i, c in leaf.coefs.items()}
        else:
            needs.update(*(forms_in(leaf, table) for leaf, _ in term.factors))
    divisor = lcm(*(c.denominator for c in coefs.values()))
    common = 1 if whole_range else gcd(*(c.numerator for c in coefs.values())) or 1
    form = tuple(sorted((i, int(c * divisor / common)) for i, c in coefs.items() if c)), 0
    assert extent(form) + 2 * divisor * whole_range < PRIME, "a rule could wrap"
    return tuple(sorted(needs)), (form, divisor if whole_range else 0)


def roots_and_ratios(table, rules):
    """Pins from rules c q d + rest + ..., where c = 2^k, q and rest are numbers, and another rule holds rest / c under d.
    If d is q itself, under 2 q + 1 is enough. Either way c q d + rest grows with q."""

    def own(term):
        forms = [
            leaf
            for leaf, variables in term.factors
            if isinstance(leaf, Form) and leaf.table is table and variables == table.axes and not leaf.varying
        ]
        return forms if len(forms) == len(term.factors) else []

    def positive(form):
        return min([form.c0, *form.coefs.values()]) >= 0

    zeros = [table.form({})] + [
        own(a.terms[0])[0] for a in rules if a.axes == table.axes and len(a.terms) == len(own(a.terms[0])) == 1
    ]
    for rule in (a for a in rules if set(table.axes) <= set(a.axes)):
        for i, j in permutations(range(len(rule.terms)), 2):
            product, added, c = rule.terms[i], rule.terms[j], rule.terms[i].coef
            if len(own(product)) == 2 and len(own(added)) == added.coef == c.bit_count() == 1:
                q, d, rest = own(product) + own(added)
                excess = rest[c.bit_length() - 1 :] - (2 * q if d is q else d - 1)
                small = c * extent(key(q)) * extent(key(d)) + extent(key(rest)) < PRIME
                if (
                    small
                    and positive(q)
                    and rest is rest[:]
                    and any(positive(zero - excess) and extent(key(zero)) < PRIME for zero in zeros)
                ):
                    needs = [
                        leaf for k, term in enumerate(rule.terms) if k not in (i, j) for leaf, _ in term.factors
                    ] + [d] * (d is not q)
                    yield tuple(sorted(set().union(*(forms_in(leaf, table) for leaf in needs)))), (key(q), 0)


def mirrors(table, entry_rules, rules):
    """Pins from rules p (f - p), where f is a form and d p = g + o with a form g and an o that doesn't read the table.
    In a field p is 0 or f, so o is -g or d f - g. The planes on which two such settings can't differ are fixed."""
    for rule in (a for a in rules if a.axes == table.axes):
        match rule.terms:
            case [
                (
                    1,
                    [
                        (Virtual() as p, on),
                        (
                            Virtual(
                                axes=table.axes,
                                definition=Tensor(terms=[(1, [(Form(varying=False) as f, at)]), (minus, [same])]),
                            ),
                            also,
                        ),
                    ],
                )
            ]:
                needs, ((coefs, _), d) = pin_of(p, table, 1)
                cases = tuple(key(x - table.form(dict(coefs))) for x in (0, d * f))
                alike = (
                    on == at == also == p.axes == table.axes
                    and same == (p, on)
                    and fraction(minus) == -1
                    and f.table is table
                )
                if alike and not needs and 2 * max(map(extent, cases)) < PRIME:
                    yield from (((), (plane(i), 0)) for i, _ in coefs if not two_cases(entry_rules, cases, plane(i)))


@cache
def two_cases(entry_rules, cases, form):
    """Two settings in which one's value of some case is the other's of some case, but which differ on the form."""
    s = Search()
    for side in "ab":
        s.keep(entry_rules, side)
    s.model.AddBoolOr([s.zero(s.value(x, "a") + s.value(y, "b", -1)) for x in cases for y in cases])
    s.model.AddBoolOr([s.negative(s.gap(form))])
    return s.example()


def is_quotient(leaf, table):
    return any(leaf is a for a, _ in table.wholes)


def plane(i):
    return ((i, 1),), 0


def simplified(entry_rules, pin):
    """Most pins fix their own planes alone. That is quickest seen plane by plane, from the heaviest down."""
    coefs, planes = dict(pin[0][0]), ()
    near = tuple(pair for pair in entry_rules if all(i in coefs for form in pair for i, _ in form[0]))
    touching = tuple(pair for pair in entry_rules if any(i in coefs for form in pair for i, _ in form[0]))
    for i in sorted(coefs, key=lambda i: -abs(coefs[i])):
        if all(two_settings(rules, (pin, *planes), (plane(i),)) for rules in (near, touching)):
            return pin, *planes
        planes += ((plane(i), 0),)
    return planes


def check_fixed(table, entry_rules, rules, forms):
    """Takes the rules in turn, as what they need becomes fixed. In the end the forms must be."""
    waiting, pins = [pin_of(rule, table, whole_range) for rule, whole_range in rules], ()
    waiting += roots_and_ratios(table, zeros := [rule for rule, whole_range in rules if not whole_range])
    waiting += mirrors(table, entry_rules, zeros)
    while ready := [item for item in waiting if two_settings(entry_rules, pins, item[0]) is None]:
        waiting = [item for item in waiting if item not in ready]
        for _, ((coefs, c0), modulus) in sorted(ready, key=lambda item: len(item[1][0][0]) > 1):  # Single planes shorten the others.
            pins += simplified(
                entry_rules, ((tuple((i, c) for i, c in coefs if (plane(i), 0) not in pins), c0), modulus)
            )
    for form in sorted(forms):
        if (form, 0) not in pins:
            found = two_settings(entry_rules, pins, (form,))
            assert found is None, f"two settings may both pass, with these planes set: {found}"
            pins += ((form, 0),)


def check_code(t, entry_rules):
    """Under a binary root, a coded table's forms are bits that tell all settings apart."""
    forms = [tuple((i, c) for i, c in enumerate(coefs) if c) for coefs in t.coded.coefs]
    s = Search()
    s.keep(entry_rules, "a")
    s.model.AddBoolOr([s.negative(s.value((form, c0), "a", sign)) for form in forms for c0, sign in ((0, 1), (-1, -1))])
    assert (found := s.example()) is None, f"a form of the code is no bit with planes {found['a']} set"
    found = two_settings(entry_rules, tuple(((form, 0), 0) for form in forms), tuple(map(plane, range(t.width))))
    assert found is None, f"two settings have one code, with these planes set: {found}"


def check_tables(F, by_hand=()):
    """Raises AssertionError at the first table that fails. Returns a report. It leaves out those whose names end with a suffix in by_hand."""
    tables = [t for t in F.tables if not t.name.endswith(by_hand)]
    whole_range = bounds.whole_range(F)
    for t in tables:
        try:
            entry_rules = tuple(tuple(map(key, rule)) for rule in t.entry_rules)
            check_signs(entry_rules)
            if t.coded:
                check_code(t, entry_rules)
            if t.hashed:
                continue
            rules = [(a, 0) for a in t.rules] + [(a, bounds.narrowed(a, whole_range)) for a, _ in t.wholes]
            check_fixed(t, entry_rules, rules, map(plane, range(t.width)))
        except AssertionError as error:
            raise AssertionError(f"{t} with fields {t.fields}: {error}") from None
    left = "".join(f"; not {t}" for t in F.tables if t.name.endswith(by_hand))
    return f"{len(tables)} tables checked, {sum(not t.hashed for t in tables)} of them prescribed{left}"
