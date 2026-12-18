# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Terms that hold a large constant or the layout wait, so that the verifier reads each only once (spec/PROTOCOL.md, section 10)."""

from plan.folds import live, substitute
from plan.rooms import masks_of
from plan.tensors import Tensor, Term, Virtual


class Large:
    def __init__(self, terms, least):
        self.terms, self.least, self.at_first = terms, least, least
        self.waiting, self.whole = {}, {}  # by large factor: the rest of each term, on that factor's axes; the terms

    def within(self, factors):
        return self.least and any(leaf.bulk >= self.least for leaf, _ in factors)

    def opens(self, leaf):
        """Whether a public fold gives way to its parts. What is made of the layout once for a batch stays one factor."""
        return not getattr(leaf, "origin", None) and self.terms.hidden(leaf.terms[0].factors)

    def add(self, term):
        i, (leaf, variables) = max(enumerate(term.factors), key=lambda item: item[1][0].bulk)
        rest = Term(term.coef, term.factors[:i] + term.factors[i + 1 :])
        self.whole.setdefault(leaf, []).append(term)
        self.waiting.setdefault(leaf, []).append(rest.refreshed(variables, zip(variables, leaf.axes)))

    def held(self, parts, axes):
        """Their sum, as a tensor that only the prover holds."""
        array = self.terms.array(parts, axes)
        if any(masks_of(array.axes.get(a)) - masks_of(a.size) for a in axes for x in parts if a not in x.variables):
            raise ValueError("a term would take the mask of another")
        axes = tuple(a.sized(array.axes[a]) if self.terms.p.nothing and a in array.axes else a for a in axes)
        a = Virtual("large", Tensor(axes, parts), axes, array)
        a.reads = frozenset([self])
        return a

    def close(self):
        """Each sum-check takes one large factor out of every term, and leaves one claim on that factor."""
        terms, claims, note = self.terms, {}, self.terms.p.note
        while self.waiting:
            for claim in claims.values():
                [term] = substitute(claim, 0)
                note("large_again", claim, term=term)
                self.add(term)
            pairs = {
                leaf: [self.held(parts, live(leaf.axes)) for parts in (leaf.terms, rests)]
                for leaf, rests in self.waiting.items()
            }
            terms.sumcheck(
                [
                    (note("large", Term(1, ((a, a.axes), (b, b.axes))), waiting=self.whole.pop(leaf)), a.axes)
                    for leaf, (a, b) in pairs.items()
                ]
            )
            if len(left := terms.take(sum(terms.terms.values(), []))) != 2 * len(pairs):
                raise ValueError("a term came after all that it reads had closed")
            left, self.waiting, claims = {claim.factors[0][0]: claim for claim in left}, {}, {}
            for leaf, (own, rest) in pairs.items():
                note("substitute", left[rest], terms=(parts := substitute(left[rest], 0)))
                terms.add(parts)
                if leaf.made_of:
                    terms.add(spelled(note("large_claim", left[own], leaf=leaf), Tensor(leaf.axes, leaf.made_of)))
                else:
                    claims[leaf] = left[own]
        self.least = 0
        for leaf, claim in claims.items():
            terms.add(spelled(note("large_claim", claim, leaf=leaf), leaf.one_hot or leaf))
        note("large_end")
        terms.folder.forget()


def spelled(claim, definition):
    (a, variables), *weights = claim.factors
    return [Term(claim.coef, ((Virtual(a.name, Tensor(a.axes, definition.terms), a.axes), variables), *weights))]
