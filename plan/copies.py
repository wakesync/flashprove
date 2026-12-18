# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The drawn places of a prescribed table, with its own rules there (PROTOCOL.md, section 7, step 2)."""

from plan.cuts import split
from plan.draws import Draw, parted
from plan.folds import expanded, live, variables_of
from plan.formulas import formula, unpack
from plan.program import row_major
from plan.rooms import common, masks_of, meet, switches
from plan.tensors import (
    Axis,
    Form,
    Map,
    Part,
    Table,
    Tensor,
    Term,
    Virtual,
    alike,
    joined_axes,
    masked_alike,
    size,
    sizes,
)

BRIDGE = "bridge"  # A short axis of this name is summed last. It is all that ties a chunk's weights to those along it.


def unmade(term, hidden):
    """The same sum, with what public folds are made of in their place, if they are hidden or mere products."""
    for i, (leaf, variables) in enumerate(term.factors):
        if leaf.made_of and (
            hidden(leaf) or not leaf.made_of[1:] and {*variables_of(leaf.made_of[0].factors)} <= {*leaf.axes}
        ):
            parts = Virtual(leaf.name, Tensor(leaf.axes, leaf.made_of), leaf.axes), variables
            return [
                t
                for plain in expanded(Term(term.coef, (*term.factors[:i], parts, *term.factors[i + 1 :])))
                for t in unmade(plain, hidden)
            ]
    alike([a for leaf, _ in term.factors if leaf.draw_of for a in leaf.axes if a.size == 1], term.variables)
    return [
        Term(
            term.coef,
            tuple(
                (leaf, tuple(a if leaf.draw_of and a.size == 1 else v for a, v in zip(leaf.axes, variables)))
                for leaf, variables in term.factors
            ),
        )
    ]


class Copy(Table):
    """Its rules are the source's, with the copy in place of the source and all else read through the
    list of drawn places. Stored tensors are gathered at once, so that their large buffers can be freed."""

    def __init__(self, source, handle, program):
        runs, draws, _ = handle.shape
        run, draw = Axis(f"run{runs}", runs, kept=True), Axis(f"draw{draws}", draws, kept=True)
        if source.on_copy and draws % 64 == 0:  # Products of parts want short weights.
            draw = Axis(f"draws{draws}", draws // 32, kept=True), Axis("draw32", 32, kept=True)
        if isinstance(d := handle.draws[0], Draw):  # Weights on these axes part as those on the source's do.
            upper = parted(sizes(source.along), d.toss.g)[0]
            own = {
                "chunk": d.axes["chunk"] // runs,
                "again": d.axes["again"],
                **upper,
                "groups": d.axes["group"] // size(upper),
            }
            draw = [Axis(f"drawn_{name}_{n}", n, kept=True) for name, n in own.items() if n > 1 or name == "groups"]
        fields = {name: len(planes) for name, planes in source.fields.items()}
        fields["zeros of a piece"] = handle.width - sum(fields.values())
        target, slots, drawn = source.place, source.slots, handle.drawn
        if (n := source.abreast) != size(slots):  # Then each slot counts as a place. Rules can only claim its forms.
            assert not (
                source.rules or source.wholes
            ), f"the places of {source} are cut anew, so it can have only exact rules"
            drawn = program.index(
                program.new("list", "drawn", drawn.per_card, slot=n, place=drawn.size),
                steps={"slot": 1},
                terms=[(drawn, 1, 0, n)],
            )
            target, slots, run = target + slots, (), (Axis(f"abreast{n}", n, kept=True), run)
        super().__init__(f"{source.name}/copy", source.card, (run, draw), slots, source.lanes, fields, run)
        self.source, self.handle, self.program, self.varying = source, handle, program, source.varying
        self.link = Map((self.card,) * drawn.per_card + self.place, target, array=drawn.reshape(**sizes(self.place)))
        self.leaves, self.link.draw_of = {}, self
        self.rules = [self.restrict(rule, source.place) for rule in source.rules]
        for a in (a for rule in self.rules for a in joined_axes(rule.axes, rule.terms, meet)):
            if masks_of(a.size) - masks_of(sizes(self.axes).get(a)):
                raise ValueError(f"a rule of {source} would hold on less of its copy")
        self.wholes = [(self.leaf(a, source.place), bits) for a, bits in source.wholes]
        for (copy, _), (a, _) in zip(self.wholes, source.wholes):
            copy.reach = a.reach

    def use(self, folder, term):
        """A term with the link and no secret, for the closing (spec/PROTOCOL.md, section 10)."""
        variables, *more = (variables for leaf, variables in term.factors if leaf.draw_of)
        assert not more, f"a term isn't linear in the draws: {term}"
        t, given, term, same = self.source, term, term.refreshed(variables, zip(variables, self.link.axes)), None
        factors, chunk, place = [f for f in term.factors if not f[0].draw_of], t.j1 + t.j2, self.j1[-1:] + self.along
        if self.j1[1:]:
            chunk = *t.j1, Axis("j2", t.shape[2], kept=True)
            factors += (
                (same := Map((chunk[-1], self.j1[0]), t.j2 + t.slots, range(size(t.j2 + t.slots)))).terms[0].factors
            )
        bridges = [v for v in variables_of(factors) if v.base == BRIDGE]
        keep = *[self.card] * bool(self.link.card), *place, *chunk, *t.along, *bridges
        first, *others = split(factors, keep) if bridges else [factors]
        factors = sum(
            (folder.reduce(list(group), keep) for group in others), folder.reduce(list(first), keep, term.coef)
        )
        factors = [folder.multiply([f], live(f[1])) for f in factors]
        given_arrays = [folder.view(f, self.card) for f in factors], *map(sizes, (place, chunk, t.along))
        uses = [self.handle.draws[0].use(*given_arrays)]
        self.program.note("use_of_term", given, renamed=term, factors=factors, identity=same)
        return uses

    def on_slots(self, weights):
        return (
            weights.reshape(slot=self.handle.slots, **self.handle.chunks) if self.j1[1:] else super().on_slots(weights)
        )

    def axes_of(self, axes, place):
        return (self.card, *self.place, *(a for a in axes if a not in place and a != self.card))

    def restrict(self, a, place):
        """The tensor a, with its axes 'place' running over the drawn places."""
        terms = []
        for term in a.terms:
            factors = []
            for leaf, variables in term.factors:
                formal = dict(zip(variables, leaf.axes))
                local = all(v in formal for v in (self.card, *place))
                if self.source in leaf.reads:
                    assert local, f"a rule of {self.source} reads {leaf} at other places"
                if local and (self.source in leaf.reads or isinstance(leaf, Virtual) and not leaf.jointly):
                    if formal[self.card] != self.card:
                        raise ValueError(f"a rule of {self.source} reads {leaf} on other cards")
                    actual = dict(zip(leaf.axes, variables))
                    leaf = self.leaf(leaf, tuple(formal[v] for v in place))
                    variables = tuple(actual.get(axis, axis) for axis in leaf.axes)
                factors.append((leaf, variables))
            terms.append(self.linked(Term(term.coef, tuple(factors)), place))
        return Tensor(self.axes_of(a.axes, place), terms)

    def linked(self, term, place):
        if any(v in place for v in term.variables):
            term = Term(term.coef, (*term.factors, (self.link, self.link.source + place)))
        return term.renamed({v: v.fresh() for v in place})

    def through_link(self, leaf, place):
        return (self.link.at({self.source.place: place}) * leaf).sum(place)

    def listed(self):
        return self.link.array

    def opens(self, leaf, place, every=False):
        """Its definition takes its place, so this or the table must have its masks."""
        whole = lambda masks: {m if m.step else m.unit or m for m in masks}
        own, off = dict(zip(place, sizes(self.source.place).values())), switches([size(self.source.place)])
        for a in (a for a in leaf.axes if a in place or every):
            has = whole(masks_of(own.get(a, sizes(self.source.axes).get(a)))) | off
            masked_alike(leaf.definition.terms, [a], lambda found, its: whole(its) - whole(found) - has)

    def rule(self, a):
        raise ValueError(f"{self} has its source's rules alone")

    def leaf(self, leaf, place):
        if (
            self.program.thrifty
            and isinstance(leaf, Virtual)
            and isinstance(form := leaf.definition, Form)
            and form.table is self.source
            and not form.varying
            and len(form.axes) == len(leaf.axes)
        ):
            self.opens(leaf, place, every=True)
            leaf = form  # Its store needn't last until the draw.
        if isinstance(leaf, Form):
            assert place == self.source.place, f"a rule of {self.source} reads {leaf} at other places"
            return self.form(leaf.coefs, leaf.c0)
        if (leaf, place) not in self.leaves:
            axes = self.axes_of(leaf.axes, place)
            if leaf.array and self.source not in leaf.reads and not leaf.brief:
                definition = self.through_link(leaf, place)
            else:
                self.opens(leaf, place)
                definition = self.restrict(leaf.definition, place)
            if isinstance(leaf, Part):  # Its residues belong to a later prime.
                return self.leaves.setdefault((leaf, place), Virtual(f"{leaf.name}/copy", definition, axes))
            if (
                leaf.array
                and self.source.copier
                and (
                    array := self.source.copier.drawn(
                        self.handle, leaf.array.rename(**dict(zip(place, self.source.place)))
                    )
                )
            ):
                return self.leaves.setdefault(
                    (leaf, place), Virtual(f"{leaf.name}/copy", definition, axes, array.reshape(**sizes(axes[1:])))
                )
            array = leaf.array and self.program.new(
                leaf.array.buffer.kind, "t", True, leaf.array.buffer.digits, **sizes(axes[1:])
            )
            copy = self.leaves[leaf, place] = Virtual(f"{leaf.name}/copy", definition, axes, array)
            if array and not leaf.array.buffer.bf16 and formula(copy):
                unpack(self.program, copy)
            elif array:
                assert self.program.toy or not leaf.lazy, f"cards never write {leaf}, so it can't be copied"
                self.gather(leaf.array, place, array, self.listed())
        return self.leaves[leaf, place]

    def gather(self, array, place, out, drawn):
        unit, steps = common(*(array.strides[a] for a in place)), row_major(sizes(place))
        offsets = self.program.index(
            self.place, terms=[(drawn, steps[a], a.size, array.strides[a] // unit) for a in place]
        )
        drawn = array.at(**dict.fromkeys(place, 0)).repeat(**sizes(self.place)).but(picks=offsets, pick_stride=unit)
        out.buffer.bf16 = array.buffer.bf16
        self.program.copy(out, drawn)
