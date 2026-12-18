# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Masked values, and the client's check of its own (spec/ENDS.md, sections 4 and 5)."""

from functools import cached_property

from plan.moves.syntax import ONE, Claim, Leaf, Var, aff, tie
from plan.tensors import size

CLASSES = 42  # of a score


class Clients:
    slots = classes = 1
    history = None

    @cached_property
    def told(self):
        return {}

    @cached_property
    def holders(self):
        return []

    def on_tell(self, sent, a, masks, axes):
        index = {axis: self.var(axis) for axis in axes}
        self.leaves[sent.buffer] = self.send("told", self.cards, sent.size)
        vectors = (yield "told", sent)["vectors"]
        claim = self.told[sent] = Claim([self.array(masks, index), -self.array(sent, index), *self.tensor(a)])
        self.tells(claim, masks)
        self.expect(self.join(claim, *(self.array(coins.array, index) for coins in vectors))[2:])

    def own_leaves(self, ends):
        """What a client knows, by name. "number" is 1 at its number, and so is "reveal" where it reads bits."""
        self.slots, self.classes, self.ends = (
            (1 if ends.spread else self.cards) * ends.slot.size * ends.spans,
            CLASSES,
            ends,
        )
        if not self.own[1:]:
            self.own[0].shape = ()
            rows = ["token", "next", "judged", "end"] + ["closing"] * bool(ends.safeguard)
            shapes = {
                "number": [self.slots],
                "G": [],
                "K": [],
                **dict.fromkeys(rows, [ends.length]),
                "D": [ends.length, size(ends.V)],
            }
            self.own += [
                Leaf(*item)
                for item in (shapes | ({"reveal": [self.slots], "verdict": []} if ends.safeguard else {})).items()
            ]
        return {leaf.name: leaf for leaf in self.own}

    def on_history(self, a, holder):
        self.history = a, self.var(holder)

    def on_clients(self, sent, ends, first, few, tensors, coins):
        self.own_check(
            sent,
            ends,
            "number",
            first,
            few,
            [*zip(tensors, ("G", "K", "token", "next", "judged", "end", "D", "closing"))],
            coins,
        )

    def on_reveal(self, sent, ends, verdict, ks):
        self.own_check(sent, ends, "reveal", 0, ends.slot, [(verdict, "verdict")], [(k, {}) for k in ks])

    def own_check(self, sent, ends, number, first, few, tensors, tellings):
        """The rules say that the slot has the holder's numbers. Their sum under a telling's coins is the holder's check, once the value is true."""
        own = self.own_leaves(ends)
        said, (card, slot), word = (
            self.told[sent],
            map(self.var, (self.F.card, few)),
            Var("client's word", tellings[0][0].size),
        )
        spans, start = [*map(self.var, ends.position[: bool(ends.layout)])], [Var("first span", ends.spans)] * bool(
            ends.layout
        )
        across = (self.F.card,) * ends.spread  # A spread request has rows, a value and a mask on every card.
        named_by, spans = ([], [card]) if across else ([card], spans)
        numbered = own[number](first * (1 if across else self.cards) * ends.spans + aff((slot, *named_by, *start)))
        chosen = numbered.at(dict(zip(start, spans)))
        if ends.layout and number == "number":  # A client has all spans that name its first.
            named = self.lists[ends.layout.first.buffer](
                (card * ends.slot.size + first + slot) * ends.spans + spans[0], *start
            )
            chosen = (numbered * named).sum(*start)

        def in_slot(mine, terms, summed=spans):
            return Claim(
                [
                    (numbered * mine).sum(*named_by, slot, *start),
                    *((chosen * t).sum(*named_by, slot, *summed) for t in terms),
                ]
            )

        def stated(a, leaf):
            groups, a = [(*across, *ends.position), ends.V][: len(leaf.shape)], (
                a if leaf.shape else a.sum([x for x in ends.position[len(start) :] if x in a.axes])
            )
            mine = leaf(*(aff(tuple(map(self.var, axes))) for axes in groups))
            rule, now = (
                in_slot(-mine, self.tensor(a, near=near), [] if leaf.shape else spans) for near in (False, True)
            )
            if across and number == "reveal":  # The verdict lies at a request's first row.
                rule, now = in_slot(-mine, self.tensor(a.at({across: 0}), near=False), []), in_slot(
                    -mine, self.tensor(ends.first_card * a)
                )
            by = self.to_near(a)
            if leaf.name == "token" and self.history:  # It also has the rows that it shares.
                rows, holder = self.history
                rule, now = (
                    Claim(
                        [
                            *x.terms,
                            *(
                                (chosen.at({spans[0]: holder}) * t).sum(card, slot, holder)
                                for t in self.tensor(rows, near=near)
                            ),
                        ]
                    )
                    for near, x in enumerate((rule, now))
                )
                by = [*by, *self.to_near(rows)]
            self.goals[rule if rule == now else self.show(rule, by, [(now, -ONE)])] = None
            return now, {axis: self.var(axis) for axes in groups for axis in axes}

        def under(coins, item):
            return self.weigh(item[0], *(self.array(coins[axis], item[1]) for axis in item[1])) if item[1] else item[0]

        rules, told = [stated(a, own[name]) for a, name in tensors], {own[name] for _, name in tensors}
        for n, (k, coins) in enumerate(tellings):
            weighed = [under(coins, item) for item in rules]
            listed, telling = self.in_list(weighed, word), dict.fromkeys(self.mask.free, n)
            mask, committed, value = (t.at(telling) for t in (self.mask, *said.terms[:2]))
            total = self.merge(
                masked := in_slot(-mask, [committed]), self.weigh(listed, self.array(k, word=word)), self.coin_name(k)
            )
            check = Claim(
                [
                    *in_slot(mask, [value]).terms,
                    *(
                        -self.array(k, word=i) * t
                        for i, claim in enumerate(weighed)
                        for t in claim.terms
                        if told.intersection(t.leaves)
                    ),
                ]
            )
            self.show(total, adding=[(check,), (said, -chosen.sum(*named_by, slot, *spans), telling)])
            self.own_claims(said, in_slot, masked, check)
        self.holders.append(numbered.sum(*named_by, slot, *start))

    def in_list(self, claims, v):
        listed = Claim(tie(v, i) * t for i, claim in enumerate(claims) for t in claim.terms)
        for i, claim in enumerate(claims):
            self.show(claim, adding=[(listed, -ONE, {v: i})])
        self.holds(listed, adding=[(claim, -tie(v, i)) for i, claim in enumerate(claims)])
        return listed

    @property
    def reads(self):
        """Whether verdicts are read."""
        return self.own[-1].name == "verdict"

    @property
    def mask(self):
        return self.own[0](*(Var("telling", n) for n in self.own[0].shape))

    def small_checks(self):
        """With these the checks give the mask and the verdict."""
        verdict = self.own[-1]() if self.reads else 0
        bits = [Claim([-verdict, t * verdict]) for t in self.holders if t.leaves[0].name == "reveal"]
        holders = self.holders
        if turns := self.spread_turns():
            holders = [
                turns[0].leaves[0](slot := Var("slot", self.slots)).sum(slot),
                *(t for t in holders if t not in turns),
            ]
        return [Claim([-ONE, *holders] if holders else [self.mask]), *bits]

    def spread_turns(self):
        """The sums of "number" over the turns of spread requests, if there are several. The check then has one sum."""
        turns = [t for t in self.holders if t.leaves[0].name == "number"]
        return turns if turns[1:] and self.ends.spread else []
