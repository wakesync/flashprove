# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Clients of requests that take several slots (spec/LONG.md, section 10)."""

from plan.moves.clients import CLASSES, Clients
from plan.moves.schedule import Schedule
from plan.moves.syntax import ONE, Claim, Leaf, Var, aff, tie, variables
from plan.tensors import size

BY_ROW = "token", "next", "judged", "end", "D", "closing"


class FarClients(Clients):
    far_rules = far_begin = far_step = far_check = Schedule.holds

    def far_leaves(self, ends):
        self.slots, self.classes, self.ends = ends.requests, CLASSES, ends
        if not self.own[1:]:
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

    def holding(self, ends, number, slot):
        """1 where the slot of a card is the holder's, with the variables that it sums, and the holder's bit."""
        n, (request, part) = ends.chunks.size, variables(its_request=ends.requests, its_part=ends.slot_parts)
        holder = self.far_leaves(ends)[number](request)
        chunks = self.listed("pick", (n, n), tuple(ends.chunks.ravel().tolist()))
        return chunks(self.var(self.F.card) * ends.slot.size + slot, (request, part)) * holder, (request, part), holder

    def far_rule(self, a, rule):
        """rule(terms) is the goal. Returns it as this tick has it."""
        old, now = (rule(self.tensor(a, near=near)) for near in (False, True))
        self.goals[old if old == now else self.show(old, self.to_near(a), [(now, -ONE)])] = None
        return now

    def piece_rules(self, ends, turn, tensors):
        slot, step = divmod(turn, ends.pieces // ends.slot.size)
        (chosen, vs, _), own, found = self.holding(ends, "number", slot), self.far_leaves(ends), []
        row = vs[1] * ends.slot_rows + step * ends.piece + aff(tuple(map(self.var, ends.position)))
        for a, leaf in ((a, own[name]) for a, name in zip(tensors, BY_ROW)):
            mine = leaf(row, *[tuple(map(self.var, ends.V))] * (len(leaf.shape) - 1))
            now = self.far_rule(a, lambda terms: Claim((chosen * t).sum(*vs) for t in (-mine, *terms)))
            found.append((now, (*ends.position, *ends.V * (len(leaf.shape) - 1))))
        return found, chosen, vs

    def total_rules(self, ends, number, tensors):
        card, slot, own = self.var(self.F.card), self.var(ends.slot), self.far_leaves(ends)
        chosen, vs, holder = self.holding(ends, number, slot)

        def in_request(mine, terms):
            return Claim([(holder * mine).sum(*holder.free), *((chosen * t).sum(card, slot, *vs) for t in terms)])

        found = [
            self.far_rule(a.sum([x for x in ends.T[2:] if x in a.axes]), lambda terms: in_request(-own[name](), terms))
            for a, name in tensors
        ]
        return found, chosen, (card, slot, *vs), holder.sum(*holder.free)

    # A running claim begins as "the sealed mask is the total of the committed ones". Each told value takes the place of its mask.

    def begin_running(self, ends, number, masks):
        card, slot = self.var(self.F.card), self.var(ends.slot)
        *pieces, last = masks
        steps, (chosen, vs, holder) = len(pieces) // ends.slot.size, self.holding(ends, number, slot)
        terms = [
            (self.holding(ends, number, i // steps)[0] * self.array(x, card=card)).sum(card, *vs)
            for i, x in enumerate(pieces)
        ]
        terms.append((chosen * self.array(last, {self.F.card: card, ends.slot: slot})).sum(card, slot, *vs))
        self.far_begin(running := Claim([(holder * -self.mask).sum(*holder.free), *terms]))
        return running

    def merge_rules(self, running, weighed, k):
        """Returns the running claim with these rules under the coins k, and the step that trades them for a message."""
        word = Var("client's word", k.size)
        listed = Claim(tie(word, i) * t for i, claim in enumerate(weighed) for t in claim.terms)
        for i, claim in enumerate(weighed):
            self.show(claim, adding=[(listed, -ONE, {word: i})])
        joined = self.weigh(listed, self.array(k, word=word))
        self.far_rules(listed, weighed, word)

        def replace_mask(total, sent, chosen, summed, sign=ONE):
            """The claim has the mask of this message second. The last one, a check, has the other sign."""
            said, (mask, _, *rest) = self.told[sent], total.terms
            rest = [t for t in rest if t not in joined.terms]
            after = Claim(
                sign * t
                for t in [
                    mask,
                    *rest,
                    (chosen * -said.terms[1]).sum(*summed),
                    *(self.array(k, word=i) * claim.terms[0] for i, claim in enumerate(weighed)),
                ]
            )
            self.show(total, adding=[(after, -sign), (said, -chosen.sum(*summed))])
            self.far_step(total, said, chosen, summed, after)
            return after

        return self.merge(running, joined, self.coin_name(k)), replace_mask

    def end_running(self, check, holder):
        self.far_check(check)
        self.holders.append(holder)

    def on_piece(self, sent, ends, turn, tensors, k, on_card, coins, masks):
        found, chosen, vs = self.piece_rules(ends, turn, tensors)
        card = self.var(self.F.card)
        if not turn:
            self.owed = self.begin_running(ends, "number", masks)
        weighed = [
            self.weigh(
                rule,
                self.array(on_card, card=card),
                *(self.array(coins[axis], {axis: self.var(axis)}) for axis in axes),
            )
            for rule, axes in found
        ]
        total, replace_mask = self.merge_rules(self.owed, weighed, k)
        if turn + 1 == ends.pieces:  # The same toss has the coins of G and K.
            [(_, last)] = self.notes("totals")
            found, *self.last_told = self.total_rules(ends, "number", zip(last["tensors"], "GK"))
            total, self.last_step = self.merge_rules(total, found, last["k"])
        self.owed = replace_mask(total, sent, chosen, (card, self.var(ends.few), *vs))

    def on_totals(self, sent, ends, tensors, k):
        chosen, summed, holder = self.last_told
        self.end_running(self.last_step(self.owed, sent, chosen, summed, -ONE), holder)

    def on_far_reveal(self, sent, ends, verdict, k, masks):
        found, chosen, summed, holder = self.total_rules(ends, "reveal", [(verdict, "verdict")])
        total, replace_mask = self.merge_rules(self.begin_running(ends, "reveal", [masks]), found, k)
        self.end_running(replace_mask(total, sent, chosen, summed, -ONE), holder)
