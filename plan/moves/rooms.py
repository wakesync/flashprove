# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A model's words and the masks of axes with rooms (spec/HIDING.md, section 6). Words count as shown, since only the tape reads them."""

from functools import cache, cached_property

from plan.moves import rules
from plan.moves.algebra import Plain, Work, stand
from plan.moves.later import Later
from plan.moves.indexed import below, on_rows
from plan.moves.statement import definitions
from plan.moves.syntax import ONE, Claim, Var, define, equal, product, tie, variables
from plan.rooms import masks_of, meet, parts_of
from plan.tensors import Tensor, Told, Weight, confined, joined_axes


def in_order(masks):
    return sorted(masks, key=lambda mask: mask.name)


class Rooms:
    @cached_property
    def by_card(self):
        """The words, on (number on its card, card)."""
        w = self.weight(self.F.words.handle, 0)
        card, row, col, i = variables(
            card=self.cards, row=w.shape[1], col=w.shape[2], word_of_card=w.shape[1] * w.shape[2]
        )
        leaf = define("words", [i, card], (tie(i, (row, col)) * w(card, row, col)).sum(row, col))
        leaf.shown = True
        return leaf

    @cache
    def run_of_words(self, first, n, name="run of words"):
        (i, card), j = self.by_card.claim.free, Var("word of a run", n)
        if first // i.size == (first + n - 1) // i.size:
            return define(name, [j], self.by_card(first % i.size + j, first // i.size))
        return define(name, [j], (tie(first + j, (card, i)) * self.by_card(i, card)).sum(card, i))

    def told_words(self, name, data, limits=None):
        if (compared := self.shared("compared words", dict)).get(name) is not data:
            self.p.told.add(name, data, limits)
            compared[name] = data
        run = self.run_of_words(*self.p.told.at[name][:2])
        run.name = name
        return run

    def tidy(self, *claims):
        """Facts on words and weights alone, which the format includes."""
        for claim in claims:
            twin, work = on_rows(claim)
            self.tidied[twin] = claim
            if not self.p.once:
                self.law([rules.FORMAT], [twin])
                names = {w: v for v, w in twin.names.items()}
                gap = Claim([*claim.terms, *(-t.at(names) for t in twin.terms)])
                work = Later(Plain, gap.terms, below(claim.leaves))
                self.because(work.used, [gap], steps=work.steps)
                work = Later(Plain, claim.terms, adding=[(gap, -ONE), (twin, -ONE, names)])
                self.because(work.used, [claim], steps=work.steps)
            elif twin not in self.goals:
                self.honestly(work.used, [claim], steps=work.steps)
                work = Later(Plain, twin.terms, below(claim.leaves), [(claim, -ONE, twin.names)])
                self.goals[self.because(work.used, [twin], steps=work.steps)[0]] = None
        return claims

    @cached_property
    def tidied(self):
        return {}

    # Masks

    @cache
    def leaf_of_mask(self, mask):
        """Its leaf. The equations that drop a second factor of it hold in all further algebra."""
        i = Var("entry of a mask", mask.room)
        if mask.unit:
            leaf = define(f"mask/{mask.name}", [i], self.leaf_of_mask(mask.unit)(mask.step * i))
            facts = [self.show(equal(leaf(i) * leaf(j), leaf(i)), [leaf]) for j in (i, 0)] if mask.step else [leaf]
        else:
            leaf = self.told_words(f"mask/{mask.name}", [1] * mask.live + [0] * (mask.room - mask.live))
            facts = self.tidy(*(equal(leaf(i) * leaf(j), leaf(i)) for j in (i, 0)[: 1 + (mask.room > 1)]))
        leaf.mask = mask
        return self.as_mask(leaf, facts)

    @cache
    def is_part(self, mask):
        part, whole = (self.leaf_of_mask(x)(0) for x in (mask, self.F.part_of[mask]))
        return self.tidy(equal(part, part * whole))[0]

    def mask_rules(self, claims):
        """For the masks in these claims, what the rules beside them may use."""
        found, todo = {}, list(
            dict.fromkeys(leaf for claim in claims for leaf in claim.leaves if hasattr(leaf, "is_mask"))
        )
        for leaf in todo:
            found[self.show(equal(m := leaf(*leaf.move[2]), m * m))] = None
            if whole := self.F.part_of.get(getattr(leaf, "mask", None)):
                found |= dict.fromkeys([self.is_part(leaf.mask), *definitions([self.leaf_of_mask(whole)], [])])
                todo.append(self.leaf_of_mask(whole))
                if all_of := self.F.part_of.get(whole):
                    part, top = leaf(0), self.leaf_of_mask(all_of)(0)
                    found[
                        self.show(
                            equal(part, part * top),
                            adding=[
                                (self.is_part(leaf.mask), -ONE),
                                (self.is_part(whole), -part),
                                (self.is_part(leaf.mask), top),
                            ],
                        )
                    ] = None
        return list(found)

    def zero_outside(self, tensors):
        return [
            self.show(Claim(-t for t in claim.terms[::-1]), [claim])
            for a in tensors
            for claim in self.absorbs(a, False)
        ]

    def resting(self, claims, leaves):
        ends = [
            x.tensor
            for x in dict.fromkeys([*leaves, *(x for claim in claims for x in claim.leaves)])
            if x in self.stored or isinstance(getattr(x, "tensor", 0), Weight)
        ]
        zeros = self.zero_outside(ends * bool(self.p.nothing))
        zeros += definitions([leaf for claim in zeros for leaf in claim.leaves if hasattr(leaf, "is_mask")], [])
        return zeros + self.mask_rules(claims + zeros)

    def add_definitions(self):
        if self.p.nothing and not self.p.once:
            self.goals.update(
                dict.fromkeys(self.zero_outside([*self.integers, *(w for c in self.F.commitments for w in c.values())]))
            )
        super().add_definitions()
        if not self.p.once:
            self.goals.update(dict.fromkeys(definitions([*map(self.leaf_of_mask, self.F.stated_masks)], [])))
            self.goals.update(dict.fromkeys(self.mask_rules(x for x in self.goals if isinstance(x, Claim))))
        return self

    def as_mask(self, leaf, facts):
        leaf.is_mask = True
        self.stands(facts)
        return leaf

    def stands(self, facts):
        stand(facts)

    @cache
    def version(self, leaf, ticking):
        """A local tensor is also 0 where its source is."""
        own = super().version(leaf, ticking)
        own.tensor = leaf
        if leaf.name.endswith("/local"):
            entry, switches = own.claim.terms[0], {
                mask.unit
                for a, b in zip(leaf.definition.axes, leaf.axes)
                for mask in masks_of(a.size) - masks_of(b.size)
            }
            self.stands(
                [self.show(equal(entry * self.leaf_of_mask(unit)(0), entry), [own]) for unit in in_order(switches)]
            )
        return own

    @cache
    def mask_of_part(self, mask, rooms, at):
        """On an axis of several parts."""
        vs, (i, own) = [Var(f"part {n}", room) for n, room in enumerate(rooms)], (
            Var("entry of a mask", rules.prod(rooms)),
            self.leaf_of_mask(mask),
        )
        leaf = define(own.name, [i], (tie(i, vs) * own(vs[at])).sum(*vs))
        return self.as_mask(leaf, [self.show(equal(leaf(i) * leaf(j), leaf(i)), [leaf]) for j in (i, 0)])

    def masks_on(self, sizes, index):
        """The factors for these entries of axes of these sizes."""
        return [
            (
                self.leaf_of_mask(mask)
                if len(parts) == 1
                else self.mask_of_part(mask, tuple(room for _, room, _ in parts), at)
            )(i)
            for n, i in zip(sizes, index)
            if masks_of(n)
            for parts in [parts_of(n)]
            for at, (own, *_) in enumerate(parts)
            for mask in in_order(own)
        ]

    def under(self, term, masks):
        """Times those that it lacks."""
        return term * product(m for m in dict.fromkeys(masks) if m.fs[0] not in term.fs)

    def term(self, term, names={}, near=True, read=None):
        def under_masks(leaf, vs, names):
            return (x := read(leaf, vs, names)) and self.under(
                x, self.masks_on([a.size for a in leaf.axes], map(names.get, vs))
            )

        t = super().term(term, names, near, read and under_masks)
        seen = set()
        return t._replace(fs=tuple(f for f in t.fs if not (hasattr(f.leaf, "is_mask") and (f in seen or seen.add(f)))))

    def factor(self, leaf, index, near=True):
        masks = self.masks_on([a.size for a in leaf.axes], index)
        if isinstance(leaf, Told) and leaf.data is not None:
            return self.under(self.data_of(leaf)(self.flat_in(leaf.axes, index)), masks)
        if leaf.name == "masks alone":
            return product(masks * (leaf.data.size > 1))  # No sum runs over a single entry.
        return self.under(super().factor(leaf, index, near), masks)

    def body(self, leaf, names, near, read=None):
        masks = self.masks_on([a.size for a in leaf.axes], map(names.get, leaf.axes)) * (
            leaf not in self.all_advice
        )  # Advice fills its rooms.
        return [self.under(t, masks) for t in super().body(leaf, names, near, read)]

    def bare(self, a):
        [t] = self.tensor(a)
        return t._replace(fs=tuple(f for f in t.fs if not hasattr(f.leaf, "is_mask")))

    def absorbs(self, a, near=True):
        """That the tensor's leaf is 0 outside its masks."""
        index = list(self.naming(a.axes).values())
        x = self.leaf(a, near)
        return [
            self.show(equal(x(*index) * mask, x(*index)), [x])
            for mask in {Work([m]).run()[0]: None for m in self.masks_on([axis.size for axis in a.axes], index)}
        ]

    @cache
    def where_it_holds(self, rule):
        holds = getattr(rule, "holds", None) or joined_axes(rule.axes, rule.terms, meet)
        return (
            Tensor(rule.axes, [confined(term, holds, holds) for term in rule.terms])
            if any(masks_of(a.size) for a in holds)
            else rule
        )

    def live_operands(self, public, secret):
        """Public operands take the product's masks on their variables. A product of secrets takes a switch for each other mask."""
        masks = {
            ONE._replace(fs=(f,)): None
            for t in (*public, *secret)
            for f in t.fs
            if hasattr(f.leaf, "is_mask") and not set(t.bound) & {v for _, v in f.args[0].ms}
        }
        public = [self.under(t, [m for m in masks if m.free and set(m.free) <= set(t.free)]) for t in public]
        missing = [m.leaves[0](0) for m in masks if not any(m.fs[0] in t.fs for t in public)]
        return public + [product(dict.fromkeys(missing))] * bool(missing and secret[1:])
