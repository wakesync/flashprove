# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Proves that no rule can wrap: one that holds in the field holds in the integers. See spec/SECURITY.md, section 1.

Sizes come from the tables' planes and the ranges of the weights that the one-time program proves.
They hold for hostile tables and weights. What a function states by F.known, F.compared and F.multiples is taken on trust.
Exact rules and those in F.in_field are left out.
"""

import re
from functools import cache
from math import log2

import numpy as np

from plan.check import Trace
from plan.rationals import PRIME, rational
from plan.rooms import is_roomy, masks_of, meet
from plan.tensors import Form, Implicit, Map, Public, Told, Virtual, Weight, joined_axes, own_sizes, size

HUGE = PRIME**2  # what a fraction counts as, or a number past the prime


def signed(x):
    return (x + PRIME // 2) % PRIME - PRIME // 2


def as_whole(x):
    return HUGE if (x := rational(x)) % 1 or abs(x) >= PRIME else int(x)


def ends(form):
    """Its least and largest value. Of planes whose sum is ruled to be a bit, at most one is set."""
    if any(c % 1 for c in (form.c0, *form.coefs.values())):
        return [-HUGE, HUGE]
    groups, left = [], dict(form.coefs)
    for f, g, *more in form.table.entry_rules:
        if not more and (f.c0, g.c0) == (0, -1) and f.coefs == g.coefs and set(f.coefs.values()) == {1}:
            groups.append([left.pop(plane, 0) for plane in f.coefs])
    groups += [[c] for c in left.values()]
    return [form.c0 + sum(pick(0, *group) for group in groups) for pick in (min, max)]


def whole_range(F):
    """The most that a test of whole numbers lets through. It holds one tick's tables, the copies of the tick before,
    and at worst all others that aren't a ticked table's own."""

    def total(wholes):
        return sum(size(a.axes) * 2**bits for a, bits in wholes)

    if F.plan and F.engine.settings.moves:  # The kernel is told only this range.
        assert (
            F.engine.whole_range or 0
        ) <= 2**F.whole_bits, "a test of whole numbers allows more than the schedule says"
        return 2**F.whole_bits
    if F.plan and F.engine.whole_range:
        return F.engine.whole_range
    ticked = {t for tables in F.ticked for t in tables}
    others = [w for t in F.tables if t not in ticked for w in t.wholes] + [
        w for w in F.joined + F.waiting if w[1] is not None
    ]
    return 32 * (total(others) + max((total(w for t in tables for w in t.wholes) for tables in F.ticked), default=0))


def narrowed(a, most):
    return min(most, 2**a.reach) if getattr(a, "reach", None) else most


class Bounds:
    def __init__(self, F, weight_size):
        joined, self.trace = F.joined + F.waiting, Trace(F, {})
        self.rules = [a for t in F.tables for a in t.rules] + [a for a, bits in joined if bits is None]
        self.rules += [a for key in ("identities", "narrowing") for a in getattr(getattr(F, "once", None), key, [])]
        wholes = [w for t in F.tables for w in t.wholes] + [w for w in joined if w[1] is not None]
        self.weight_size, self.compared, self.wholes = weight_size, dict(F.compared), {a for a, _ in wholes}
        self.whole_range = lambda a, most=whole_range(F): narrowed(a, most) * (
            2 if F.plan else 1
        )  # Two settings' quotients could differ by twice the range.
        spared = F.in_field | F.exact_rules - F.usual_rules
        self.rules, self.wholes = [a for a in self.rules if a not in spared], self.wholes - F.in_field
        self.multiples = F.multiples
        self.facts = {}  # by their first secret factor
        for a, most in F.facts:
            self.facts.setdefault(next(x for x, _ in a.terms[0].factors if x.reads), []).append((a, most))
        self.one_hots = {}  # form -> the axes over which a rule makes its sum 1
        for a in self.rules:
            match [(signed(t.coef), t.factors) for t in a.terms]:
                case [(1, [(Form(c0=0) as form, variables)]), (-1, [])] if (
                    min(form.coefs.values()) > 0 and not form.varying
                ):
                    hot = {axis for axis, v in zip(form.axes, variables) if v not in a.axes}
                    own = own_sizes([(form, variables)])
                    holds = getattr(a, "holds", None) or joined_axes(a.axes, a.terms, meet)
                    partly = any(masks_of(x.size) - masks_of(own.get(x)) for x in holds)
                    if not partly and ends(form)[1] * size(hot) < PRIME:  # Else the sum itself may wrap.
                        self.one_hots[form] = hot
        for a, _ in F.facts:
            if abs(rational(a.terms[0].coef)) < 1 or any(self.broken(x) for x, _ in a.terms[0].factors):
                raise ValueError("a fact has a fraction")

    @cache
    def broken(self, x):
        """Whether its entries may be fractions."""
        if isinstance(x, Virtual) and not hasattr(x, "most"):
            terms = () if x in self.wholes or x in self.compared else x.definition.terms
            return any(rational(t.coef) % 1 or any(self.broken(y) for y, _ in t.factors) for t in terms)
        return self.leaf(x) >= PRIME

    @cache
    def leaf(self, x):
        """The largest size of an entry."""
        if isinstance(x, Weight):
            return self.weight_size(x)
        if isinstance(x, Form) and x.varying:
            coefs, axes = x.table.varying.coefs, x.table.varying.axes
            told = any(
                isinstance(leaf, Told) or getattr(leaf, "data", None) is None or is_roomy(size(leaf.axes))
                for term in coefs.terms
                for leaf, _ in term.factors
            )
            return (
                self.tensor(coefs) * axes[-1].size
                if coefs.reads or told or self.tensor(coefs) >= PRIME // 2
                else int(np.max(abs(self.trace.evaluate(coefs, axes)[~min(x.coefs)]).sum(-1)))
            )
        if isinstance(x, Form):
            return max(map(abs, ends(x)))
        if isinstance(x, Implicit):
            return self.tensor(x.bound)
        if hasattr(x, "most"):
            return x.most
        if isinstance(x, Virtual):
            return self.tensor(x.definition, self.divisor(x)) // self.divisor(x)
        if isinstance(x, Public) and x.data is None:
            return self.tensor(x.origin) if x.origin else 1 if x.of_bits else PRIME
        return 1 if isinstance(x, Map) else max(abs(as_whole(v)) for v in set(map(rational, x.data.flat)))

    def divisor(self, x):
        """The least power of two that clears a whole or compared tensor's fractions. Any other fraction counts as a huge integer."""
        powers = (2**k for k in range(96 if x in self.wholes or x in self.compared else 1))
        return min(powers, key=lambda d: max(2**95, *(abs(signed(d * t.coef)) for t in x.definition.terms)))

    @cache
    def total(self, x, axes):
        """The largest total of sizes over these axes."""
        if isinstance(x, Map) and x.data is not None:
            index = dict(zip(x.axes, (*np.indices(x.data.shape), *x.indices())))
            others = np.stack([0 * x.data, *(index[a] for a in x.axes if a not in axes)]).reshape(-1, x.data.size)
            return int(np.unique(others, axis=1, return_counts=True)[1].max())
        if isinstance(x, Map):
            return size(a for a in axes if a in x.source)
        if isinstance(x, Told):
            return x.most * size(axes)
        if isinstance(x, Public) and x.data is not None and axes and self.leaf(x) * max(2**23, size(axes)) < 2**63:
            return int(abs(np.vectorize(rational, [np.int64])(x.data)).sum(tuple(map(x.axes.index, axes))).max())
        if isinstance(x, Public) and x.data is not None and axes == x.axes:
            return sum(abs(as_whole(v)) for v in x.data.flat)
        hot = self.one_hots.get(x.table.form(x.coefs, x.c0), ()) if isinstance(x, Form) else ()
        return self.leaf(x) * size(a for a in axes if a not in hot)

    def product(self, factors, summed):
        """Bounds a sum of products. Factors take their summed variables in turn, the sparsest first."""

        def take(factor):
            x, variables = factor
            axes = tuple(a for a, v in zip(x.axes, variables) if v in summed)
            return self.total(x, axes), self.leaf(x) * size(axes)

        if not factors:
            return 1
        ratio = lambda total, most: total / max(1, most) * (not total == 1 < most)  # A total of 1 costs nothing.
        i = min(range(len(factors)), key=lambda i: ratio(*take(factors[i])))
        return take(factors[i])[0] * self.product(factors[:i] + factors[i + 1 :], summed - set(factors[i][1]))

    def term(self, term, summed):
        bounds = [self.product(term.factors, summed)]
        for a, most in (fact for x, _ in term.factors for fact in self.facts.get(x, ())):
            [fact], rest, names = a.terms, list(term.factors), set()
            for x, variables in fact.factors:
                if not (found := [f for f in rest if f[0] is x]):
                    break
                rest.remove(found[0])
                names.update(zip(variables, found[0][1]))
            else:  # The fact's factors are here. It serves if they are joined alike, and nothing else has what it sums.
                inner = {new for old, new in names if old not in a.axes}
                alike = len(names) == len(fact.variables) == len({new for _, new in names})
                if alike and inner <= summed and not any(inner.intersection(vs) for _, vs in rest):
                    alone = summed - inner - {v for _, vs in rest for v in vs}
                    bounds.append(
                        most * size(alone) * self.term(term._replace(factors=tuple(rest)), summed - inner - alone)
                    )
        return min(bounds)

    def tensor(self, a, times=1):
        least = most = 0
        for t in a.terms:
            summed = set(t.variables) - set(a.axes)
            match t.factors:
                case []:
                    values = [1]
                case [(Form(varying=False) as form, _)] if not summed:
                    values = ends(form) + [0] * is_roomy(size(form.axes))
                case _:
                    values = [bound := self.term(t, summed), -bound]
            coef = times * rational(t.coef)
            values = [as_whole(coef) * value for value in values] + [-HUGE, HUGE] * (as_whole(coef) == HUGE)
            match t.factors:
                case [(Virtual() as x, _)] if not summed:  # The coefficient may clear its fractions.
                    values = [bound := min(max(values), self.tensor(x.definition, coef)), -bound]
            least, most = least + min(values), most + max(values)
        return max(-least, most)

    def sizes(self):
        """The most that the two sides of each rule can differ by, with the rule's name."""
        for a in self.rules:
            yield self.tensor(a) // abs(self.multiples.get(a, 1)), " + ".join(
                " x ".join(x.name for x, _ in t.factors if x.reads) for t in a.terms if t.factors
            )
        for x in self.wholes:
            yield self.divisor(x) * (self.whole_range(x) + self.leaf(x) + 1), f"whole {x.name}"
        for x, most in self.compared.items():
            yield self.divisor(x) * (most + self.leaf(x) + 1), f"compared {x.name}"


def wraps(F):
    """The rules that may wrap, one line for each kind."""
    worst = {}
    for most, name in Bounds(F, F.weight_size).sizes():
        name = re.sub(r"layer\d+", "layer", name)
        worst[name] = max(worst.get(name, 0), most)
    return [f"  2^{log2(most):.1f}: {name}" for name, most in worst.items() if most >= PRIME]
