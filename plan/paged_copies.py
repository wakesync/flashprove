# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The copy of a table that lies in pages. It keeps the table's chunks, and its link leads from a chunk's draws to a. See spec/HIDING.md, section 6."""

from copy import copy
from math import prod
from types import SimpleNamespace

from plan.copies import Copy
from plan.draws import Draw, parted
from plan.folds import live
from plan.pages import movable
from plan.program import row_major
from plan.rooms import Size, alive, masks_of
from plan.tensors import Axis, Map, Table, Tensor, Term, size, sizes


class PagedCopy(Copy):
    def __init__(self, source, handle, program):
        assert source.abreast == size(source.slots) and not source.on_copy
        chunk, draw = source.j1 + source.j2, [Axis(f"draw{int(handle.shape[1])}", handle.shape[1], kept=True)]
        if isinstance(d := handle.region.draws[0], Draw):
            upper = parted(sizes(source.along), d.toss.g)[0]
            own = {"again": d.axes["again"], **upper, "groups": d.axes["group"] // int(size(upper))}
            draw = [
                Axis(f"drawn_{name}_{int(n)}", n, kept=True) for name, n in own.items() if n > 1 or name == "groups"
            ]
            if not upper:
                draw[-1] = draw[-1].sized(handle.switched(draw[-1].size))
        fields = {name: len(planes) for name, planes in source.fields.items()}
        Table.__init__(
            self, f"{source.name}/copy", source.card, (chunk, draw), source.slots, source.lanes, fields, chunk
        )
        self.source, self.handle, self.program, self.varying = source, handle, program, source.varying
        along = handle.along
        self.link = Map(
            (self.card,) * along.per_card + self.place, source.along, array=along.reshape(**sizes(self.place))
        )
        self.leaves, self.link.draw_of = {}, isinstance(d, Draw) and self
        self.rules = [self.restrict(rule, source.place) for rule in source.rules]
        for rule in self.rules:
            rule.holds, rule.paged = tuple(a for a in self.axes if a in rule.axes), True
        self.wholes = [(self.leaf(a, source.place), bits) for a, bits in source.wholes]
        for (own, _), (a, _) in zip(self.wholes, source.wholes):
            own.reach = a.reach

    on_slots, first = Table.on_slots, None

    def use(self, folder, term):
        variables, *more = (variables for leaf, variables in term.factors if leaf.draw_of)
        assert not more, f"a term isn't linear in the draws: {term}"
        t, given, term = self.source, term, term.refreshed(variables, zip(variables, self.link.axes))
        factors = [f for f in term.factors if not f[0].draw_of]
        factors = folder.reduce(factors, (*[self.card] * bool(self.link.card), *self.place, *t.along), term.coef)
        factors = [folder.multiply([f], live(f[1])) for f in factors]
        arrays = [folder.view(f, self.card) for f in factors]
        draw = copy(self.handle.region.draws[0])
        draw.axes = draw.axes | {"chunk": 1}
        plain = lambda axes: {a: int(a.size) for a in axes}  # All of a is live, or nothing.
        use = draw.use([*arrays, *draw.toss.e.switch(t.handle)], plain(self.along), {}, plain(t.along))
        chunk = {f"its {a}": a.size for a in self.chunk if a.size > 1}
        piece, steps = t.handle, row_major(chunk)

        def part(array):
            own = use.part(movable(array)).substitute(
                "chunk", piece.page, **{a: (n, steps[a]) for a, n in chunk.items()}
            )
            return own.repeat(alive=Size(2, int(bool(alive(piece.shape[1])))))

        upper, lower = parted({f"its {a}": int(a.size) for a in t.along}, draw.toss.g)
        paged = SimpleNamespace(
            switch=draw.toss.e.switch(piece),
            piece=piece,
            chunk=chunk,
            groups=upper | {"group": prod(lower.values()) // draw.toss.g},
            base=use.part,
            lost=draw.toss.e.switch(piece) * any((a.buffer.each or a.card) and any(lower.get(f"its {x}", 1) > 1 for x in a.axes) for a in arrays),
            masks=sorted(masks_of(piece.shape[1]), key=lambda mask: mask.name),
        )
        own = self.program.note("paged_use", use._replace(part=part, paged=paged))
        self.program.note("use_of_term", given, renamed=term, factors=factors, identity=None)
        return [own]

    def names(self, place):
        """What stands for the source's chunk, and for its a."""
        formal = dict(zip(self.source.place, place))
        return {formal[a]: a for a in self.chunk}, tuple(formal[a] for a in self.source.along)

    def linked(self, term, place):
        chunk, along = self.names(place)
        term = term.renamed(chunk)
        if any(v in along for v in term.variables):
            term = Term(term.coef, (*term.factors, (self.link, self.link.source + along)))
        return term.renamed({v: v.fresh() for v in along})

    def through_link(self, leaf, place):
        return Tensor(self.axes_of(leaf.axes, place), [self.linked(term, place) for term in leaf.terms])

    def listed(self):
        return self.handle.drawn.reshape(**sizes(self.place))
