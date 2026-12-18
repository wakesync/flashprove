# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Forms whose coefficients vary by chunk, and may be weights (spec/HIDING.md, section 5).

A table's row values are kept by chunk and plane, so a claim on such a form is a small product. One sum-check parts it.
"""

from math import prod

from plan.equation import Summand
from plan.tensors import Public, size, sizes


class Image:
    """An array that is affine in words of an open sheet. Each card adds up its own part first."""

    def __init__(self, engine, /, **axes):
        self.engine, self.array, self.parts = engine, engine.p.zero(engine.p.field("image", True, **axes)), []
        self.constants = engine.p.zero(engine.p.field("constants", True, **axes))

    def add(self, view, words, *factors):
        """Adds words x factors to a view of the array. The words may be None."""
        p = self.engine.p
        if words:
            p.sum(view, words, *factors, add=True)
            self.parts.append((view, words, factors))
        else:
            once = (
                []
                if any(a.per_card for a in factors)
                else [p.const([1] + [0] * (p.cards - 1), card=p.cards).by_card("card")]
            )
            p.sum(view.but(buffer=self.constants.buffer), *factors, *once, add=True)

    def total(self):
        p = self.engine.p
        return p.sum(tuple(self.array.axes), p.sum(self.array, self.constants, add=True), each=False)

    def claim(self, *weights):
        dense = self.engine.p.sum(tuple(self.array.axes), *weights)
        self.engine.constant(dense, self.constants)
        for view, words, factors in self.parts:
            self.engine.term(words, view.but(buffer=dense.buffer), *factors)


def join_secret_forms(terms, tables):
    engine, summands, ends = terms.engine, [], []
    for t in (t for t in tables if t.secret_claims):
        (form, *chunk, plane), h = t.varying.axes, t.handle
        on = {"form": (form,), **({"j1": chunk} if chunk else {}), "plane": (plane,)}
        values = Image(engine, **{name: size(axes) for name, axes in on.items()})
        for i, theta, claim in t.secret_claims:
            z = h.by_slot(claim.z.reshape(**h.chunks, row=h.R)).slice("plane", 0, plane.size - 1)
            values.add(values.array.at(form=i, plane=0), None, theta, engine.p.sum("", claim.wa), claim.wl)
            values.add(values.array.at(form=i).slice("plane", 1, plane.size - 1), z, theta)
        coefs = terms.evaluate(t.varying.coefs, t.varying.axes).reshape(**values.array.axes)
        if t.varying.coefs.reads:
            summands.append(Summand([], [coefs, values.total()]))
            ends.append((t, on, values))
        else:
            values.claim(coefs)
        engine.p.note("varying", t, s=summands[-1] if t.varying.coefs.reads else None)

    if summands:
        engine.sumcheck(summands)
    for s, (t, axes, values) in zip(summands, ends):
        values.claim(s.coefs[1], *map(s.eq, axes))
        points = [Public(tuple(on), array=s.eq(name).reshape(**sizes(on))) for name, on in axes.items()]
        engine.p.note("varied", t, weights=[coef := Public((), array=s.coefs[0]), *points])
        terms.add(prod([*points, coef], start=t.varying.coefs).sum(*axes.values()).terms)
