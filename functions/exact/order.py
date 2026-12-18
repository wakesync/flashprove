# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The order of a tick's late sum-checks. Any order is sound. This one reads each large tensor as seldom as it can. See FUNCTION.md.

1. Entrywise products, from the blocks' squares down to the sums.
2. All matrix products, over their inner index.
3. All products with row words, over the rows. Other claims on an activation come along in 2 and 3, so that one is left.
4. Values and boundaries.
5. Their powers. A table's other claims come along, so that it is left with one point.
"""

from plan.cuts import awkward, classes, last_fold, secrets_of, weights_of, with_secrets
from plan.folds import is_vector, live, variables_of
from plan.program import log2
from plan.tensors import Map, Weight, size, union

FORMS = "D", "B1", "B2", "E1", "E2", "F2", "edge", "line", "size", "rate", "highest", "masked"


def role(leaf):
    return getattr(leaf, "role", None)


def roles(term):
    return [role(leaf) for leaf, _ in secrets_of(term.factors)]


def activations(term):
    """Such a tensor has .features, the axes of its claims' step 2, and .rows, those of their step 3."""
    return [f for f in term.factors if hasattr(f[0], "features")]


def is_drawn(term):
    return any(isinstance(leaf, Map) for leaf, _ in term.factors)


def border(term, side):
    """The variables that part these factors from the others, with one card."""
    own = variables_of(side)
    others = variables_of(
        f for f in term.factors if f not in side and (f[0].reads or not set(f[1]) <= set(own)) and not is_vector(f)
    )
    return union([v for v in own + others if v.is_card][:1], (v for v in own if v in others))


def bits(axes):
    return sum(log2(a.size) for a in axes)


class Order:
    def __init__(self, terms, tables, rules, upload):
        self.terms, self.tables, self.rules = terms, tables, rules
        self.waited, self.upload, self.done = set(), upload, 0

    def all(self):
        return [term for own in self.terms.terms.values() for term in own]

    def run(self):
        terms, point = self.terms, {}
        last = {
            rule: t
            for t in self.tables
            if hasattr(t, "sites")
            for rule in t.exact_rules
            if not any(isinstance(x, dict) for x in rule.reads)
        }
        beside = [rule for rule in self.rules if any("value" in roles(term) for term in rule.terms)]
        for rule in self.rules:
            if rule not in last and rule not in beside:
                terms.join(rule, point)
        while moves := self.to_sums():
            self.entrywise("entries", moves)
        for rule in beside:  # The softmax weights' total shares the folds of their product with v.
            terms.join(rule, terms.point_for(rule, with_secrets(self.all())) or point)
        self.inner()
        self.rows()
        self.substitute(
            lambda leaf: role(leaf) in ("value", "words") or leaf.carried and leaf.reads <= set(self.tables)
        )
        self.substitute(
            lambda leaf: isinstance(leaf, Weight) and size(leaf.axes) < 2**20, lambda term: not awkward(term)
        )
        self.entrywise("values", self.products("E", "E2", "F2"))
        self.substitute(lambda leaf: role(leaf) in ("B", "E", "mantissa"))
        riders = [
            (term, live((t.card, *t.along, *t.lanes)))
            for term in self.all()
            if roles(term) in ([x] for x in FORMS)
            for t in term.factors[0][0].reads
            if not isinstance(t, dict)
        ]
        self.entrywise("powers", self.products("B1", "E1", "rate", "size") + riders)
        self.substitute(lambda leaf: role(leaf) in FORMS)
        for rule, t in last.items():
            terms.join(rule, dict(terms.points[t]))
        self.substitute(lambda leaf: role(leaf) in FORMS)
        self.upload(99)
        return []

    def substitute(self, wanted, test=lambda term: True):
        """Claims on such tensors give way to their definitions."""

        def goes(term):
            leaf = term.factors[0][0]
            return (
                len(roles(term)) == 1
                and wanted(leaf)
                and test(term)
                and not (self.terms.hidden(term.factors) and last_fold(leaf))
            )

        while claims := list(filter(goes, self.all())):
            for claim in self.fewer(self.terms.take(claims)):
                self.terms.hand_on(claim)

    def fewer(self, terms):
        """Adds up the terms that differ only by a number, or by their weights on the scores' tiles."""
        groups = classes(terms, lambda term: secrets_of(term.factors))
        return [
            x
            for group in groups
            for x in self.terms.add_alike(group, [v for v in group[0].factors[0][1] if v == "tile"])
        ]

    def products(self, *wanted):
        return [
            (term, live(term.factors[0][1]))
            for term in self.all()
            if roles(term)[1:] and set(roles(term)) & set(wanted)
        ]

    def move(self, tag, moves, start=lambda cut, v: 0):
        def layout(cut):
            at, end = {}, 0
            for v in reversed(cut[1:] if cut and cut[0].is_card else cut):
                at[v] = max(end, start(cut, v))
                end = at[v] + log2(v.size)
            return at

        self.terms.take([term for term, _ in moves])
        self.upload(self.done)
        self.done += 1
        with self.terms.p.tag(tag):
            self.terms.sumcheck(moves, layout)

    def entrywise(self, tag, moves):
        """Tables with the same places give them the same rounds."""
        tables = union(
            leaf.site.table
            for term, _ in moves
            for leaf, _ in term.factors
            if hasattr(leaf, "site") and leaf.site.table
        )
        starts = {t.along: max(bits(u.j2 + u.slots + u.lanes) for u in tables if u.along == t.along) for t in tables}
        starts = {(t.lanes[-1], v): starts[t.along] for t in tables if t.j2 for v in t.along}
        self.move(tag, moves, lambda cut, v: starts.get((cut[-1], v), 0))

    def to_sums(self):
        self.substitute(lambda leaf: role(leaf) in ("psi", "distance", "sum"), lambda term: not is_drawn(term))
        moves = []
        for term in self.all():
            secrets, own = secrets_of(term.factors), roles(term)
            leaf, variables = secrets[0]
            if own[1:] and "B" in own and hasattr(leaf.site, "rate") and leaf not in self.waited:
                self.waited.add(leaf)  # A gate's sum then gets the point of its up sum.
            elif side := [f for f in secrets if role(f[0]) in ("distance", "sum")]:
                moves.append((term, border(term, side)))
            elif (
                not own[1:] and activations(term) and is_drawn(term) and set(border(term, secrets)) & set(leaf.features)
            ):
                moves.append((term, border(term, secrets)))
            elif "psi" in own or activations(term) and own[1:] and secrets[1][1] == variables:
                moves.append((term, live(variables)))
        return moves

    def inner(self):
        terms, moves = list(filter(activations, self.all())), []
        for term in terms:
            (leaf, variables), *others = activations(term)
            weights = [f for f in term.factors if isinstance(f[0], Weight) and not set(f[1]) <= set(variables)]
            if others:  # in attention
                moves.append(
                    (
                        term,
                        border(term, [f for f in activations(term) if set(weights[0][1][-1:]) <= set(f[1])] + weights),
                    )
                )
            elif weights:
                moves.append((term, border(term, weights)))
            elif not self.is_done(term, terms):
                moves.append((term, live((variables[0], *(v for v in term.variables if v in leaf.features)))))
        self.move("inner", moves)

    def is_done(self, term, terms):
        alone = len(roles(term)) == 1 == sum(leaf is term.factors[0][0] for other in terms for leaf, _ in other.factors)
        return alone and all(len(variables) < 2 for variables, _ in weights_of(term))

    def rows(self):
        self.terms.add(self.fewer(self.terms.take(list(filter(activations, self.all())))))
        terms, moves = self.all(), []
        for term in terms:
            first, variables = term.factors[0]
            cut = [v for leaf, vs in activations(term) for a, v in zip(leaf.axes, vs) if a in leaf.rows]
            if cut and self.is_done(term, terms):
                continue
            if len(roles(term)) == 1 and (isinstance(first, Weight) or variables[-1] == "bit") and awkward(term):
                cut = [v for v in variables if v.is_card or any(v in tied for tied in awkward(term))]
            if cut := live(union(cut, *(vs for leaf, vs in term.factors if role(leaf) == "words"))):
                moves.append((term, cut))
        start = max((bits(a for a in cut[cut.index("pos") + 1 :]) for _, cut in moves if "pos" in cut), default=0)
        self.move("rows", moves, lambda cut, v: start * (v == "pos"))
