# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the new kinds add to ../exact/sites.py and order.py."""

from functions.exact.order import is_drawn, role, roles
from functions.exact.sites import Sites
from functions.hybrid.scan_folds import ScanOrder
from plan.folds import live
from plan.tensors import union


def picked(term):
    """The scores' variables, in their product with the picks."""
    return next(
        (
            vs
            for leaf, vs in term.factors
            if role(leaf) == "value" and leaf.site.kind == "sigmoid" and roles(term)[1:]
        ),
        (),
    )


class HybridOrder(ScanOrder):
    def run(self):
        """That product comes in the first sum-check."""
        early = [rule for rule in self.rules if any(map(picked, rule.terms))]
        self.rules = [rule for rule in self.rules if rule not in early]
        for rule in early:
            self.terms.join(rule, {})
        return super().run()

    def to_sums(self):
        return super().to_sums() + [(term, live(picked(term))) for term in self.all() if picked(term)]

    def move(self, tag, moves, *more):
        """Drawn neurons also tie a row's picks."""
        more_of = lambda term: [v for v in term.variables if v == "pick" and tag == "rows" and is_drawn(term)]
        super().move(tag, [(term, union(cut, more_of(term))) for term, cut in moves], *more)


class HybridSites(Sites):
    order = HybridOrder
