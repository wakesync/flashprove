# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's advice, counts and tie. See spec/PROTOCOL.md, section 13."""

from functools import partial

from plan.moves import rules
from plan.extra import mixins
from plan.moves.classed import HonestClassed
from plan.moves.honest_pages import HonestPages
from plan.moves.honest import placed
from plan.moves.honest_charts import HonestCharts
from plan.moves.honest_late import HonestClosing
from plan.moves.honest_roots import HonestRoots
from plan.moves.honest_sieves import HonestSieves
from plan.moves.honest_tenants import HonestTenants  # hybrid
from plan.moves.plans import How, encoded
from plan.moves.replay import Moves
from plan.moves.rules import granted
from plan.moves.syntax import ONE, Aff, Claim, Law, List, Var, aff, define, equal, numbered, props, tie, variables
from plan.moves.tape import filed
from plan.moves.tensors import LIMB, in_limbs


class HonestOnce(HonestRoots):
    def held_at_first(self):
        return super().held_at_first() + (self.copy_rows() if self.p.once else [])

    def copy_rows(self):
        _, tail, rows = self.provers_own
        (i, row), j = self.given.weights.claim.free, numbered(self.tails - 1, 0)
        return [equal(rows(self.tails + i, row), self.given.weights(i, row)), equal(rows(j, row), tail(j, row))]

    def own_entry(self, w):
        return self.leaf(w)(*self.naming(w.axes).values(), *[LIMB] * in_limbs(w))

    def flattened(self, w):
        """The same entries on (all rows, column), and the variables of each."""
        groups = [self.vars(w.rows), self.vars(w.columns), *[(LIMB,)] * in_limbs(w)]
        vs = variables(
            **{name: rules.volume(group) for name, group in zip(("all rows", "all columns", "all limbs"), groups)}
        )
        return define("flat", vs, *placed(vs, groups, self.own_entry(w))), groups

    def on_advice(self, once):
        super().on_advice(once)
        for w in self.all_advice:
            (card, row, col), (flat, _) = (leaf := self.advice(w.part)).claim.free, self.flattened(w)
            leaf.layers = [*self.makes(leaf, [card, row, col], flat((card, row), col))]
            self.holds(leaf.claim, self.fill_words(once.words[w.part], [card, row, col], leaf(card, row, col)))
            self.holds(self.leaf(w).claim, [*leaf.layers, flat])

    def member(self, w, kind, leaf, _, *values):
        (flat, groups), (card, row, *rest), own = self.flattened(w), leaf.claim.free, self.leaf(w)
        [among] = self.by_rule(
            rules.reshaped(
                flat, list(map(list, groups)), self.own_entry(w), (kind, own, List(own.tops[: len(w.axes)]), *values)
            ),
            by=[flat],
        )
        self.by_rule(
            rules.reshaped(leaf, [[v] for v in leaf.claim.free], flat((card, row), *rest), among), by=[flat, own]
        )

    def equal_products(self, sets, arrays, members, rule, same, whole):
        def counted_set(own, s, counted):
            (bound, *among), limbs = rules.from_counts(counted).gives, counted[6:]
            self.by_rule((rules.countRows if limbs else rules.count)(*counted[1:]))
            for w, debt in zip(members[own], among):
                self.member(w, *debt)
            return (
                s,
                arrays[own],
                (*(["ghost", "tally"] if limbs else ["count"]), *counted[1:5], *limbs),
                [part[0] for part in s.parts],
                bound,
            )

        self.counted_products(
            map(counted_set, sets, sets.values(), rule.gives),
            rules.Rule((rule.words[0], True, *rule.words[2:]), [*rule.needs[:-1], *rule.gives], rule.needs[-1:]),
            same,
            whole,
        )

    def counted_products(self, counted, rule, same, whole):
        """For each set: the array of its counts' bits, how they are counted, on which leaves, and their bound."""
        js, found = list(self.js), []
        for s, array, how, leaves, bound in counted:
            (k, card, v), self.hows[s.c] = s.b.claim.free, partial(How, how, [s.V, *leaves])
            counts = define("counts", [card, v], s.c(card, v))
            self.by_rule(rules.withinBy(counts, [card, v], [s.c(card, v)], [bound], 0, 2**k.size - 1))
            found.append((s, counts, array, *self.binary(counts, k.size)))
        if whole:  # All sets' bits lie in one array.
            [entry] = self.fills(
                *whole,
                *(
                    placed([whole[1]["value"]], [array.offset - whole[0].offset + s.v], bits(k, card, s.v))[0]
                    for s, _, array, bits, *_ in found
                ),
            )
            self.holds(rules.is_bit(entry.terms[0]), [entry, *(x[4] for x in found)])
        for s, counts, array, bits, are_bits, spells in found:
            made = self.makes(s.b, [k, card, v := s.v], -s.b.claim.terms[1] if whole else bits(k, card, s.v))
            if not whole:  # The sheet may hold the masks that hide it.
                [entry] = self.fills(array, dict(card=card, bit=k, value=v), bits(k, card, v))
                self.holds(rules.is_bit(entry.terms[0]), [entry, are_bits])
                self.holds(s.b.claim, [entry, *made])
            self.holds(
                s.c.claim,
                [*made, entry, counts, spells.terms[0].leaves[0]],
                [(spells, ONE, dict(zip(spells.free, (card, v))))],
            )
        [even] = self.by_rule(rule)
        for node in (tops := list(same.leaves)):
            tops[tops.index(node)] = top = define("root", js, node(*js, 0))
            for step in node.debt, *self.by_rule(rules.level(top, node, js, [], [], [], 1)):
                even, turned = self.by_rule((step := rules.regroup(step, even))._replace(gives=step.gives[:2]))
            even = turned
        self.holds(same, tops, [(*self.by_rule(rules.root(*tops, js)),)])

    def true_powers(self, array, T, R, ends, step):
        *js, n = R.claim.free
        powers = [define("power", js, ONE)]
        for k in reversed(range(n.top)):
            powers.insert(0, define("power", js, powers[0](*js) * powers[0](*js) * T(*js, k)))
        true = [tie(n, k) * x(*js) for k, x in enumerate(powers)]
        by = self.makes(R, [*js, n], *true)  # The sheet may hold the masks that hide it.
        self.holds(R.claim, [*self.fills(array, dict(zip(("point", "card", "bit"), R.claim.free)), *true), *by])
        self.holds(ends, [*by, powers[-1]])
        bit = step.free[-1]
        each = [
            self.holds(Claim(t.at({bit: k}) for t in step.terms), by, [(x.claim, -ONE)])[0]
            for k, x in enumerate(powers[:-1])
        ]
        self.holds(
            step,
            adding=[(claim, -tie(bit, k)) for k, claim in enumerate(each)]
            + [(self.in_ranges(bit, [1] * bit.size), -t) for t in step.terms],
        )

    def ties(self, words, said, blocks):
        (rows, answers, z), x, (_, tail, copied) = self.tie, self.given, self.provers_own
        (col, row), (card, place, word) = rows.claim.free, variables(
            card=self.cards, place=words.places, word=words.width
        )
        at = (k := self.code.skip) + (col := rules.past(col, k))
        made, same = self.fill_words(words, [card, place, word], tail(k + word, (place, card))), equal(
            rows(at, row), copied(at, row)
        )
        self.holds(
            same,
            [rows, *made, *self.copy_rows()],
            [(self.in_ranges(col, [word.size, col.size - word.size]), copied(at, row))],
        )
        for b in getattr(self, "all", [self]):
            own = b.F.engine.tie
            b.truths[self.words(words).claim] = b.reason(
                self.words(words).claim, lambda b=b, own=own: b.rows_of(own.tails)[1] + b.committed[own.words].laid
            )
        self.hows[answers] = lambda: encoded(answers, z, copied, k)
        self.holds(said, [same, *encoded(answers, z, copied, k).claims])
        for (claim, _), (first, j, _) in zip(blocks, x.fold.blocks):
            self.holds(claim, adding=[(said, -ONE, {row: first + j})])
        self.blocks |= dict.fromkeys([x.word.f, self.reserved[6]], [(0, self.rows, self.tails)])
        self.answers += (x.word.ans, x.word.f, x.word.z), (answers, self.reserved[6], z)


class HonestTape:
    known_to_provers = (
        "hows",
        "truths",
        "reverse",
        "twins",
        "given_acts",
        "origins",
        "tape",
        "rounds_sent",
        "slots_of",
        "joined",
    )

    def true_cells(self, whole, solved, start, gathered, is_cell, outputs):
        """The cells are the solution of the branch's own tape."""
        t, x = whole.t, self.handed
        (k, _), j, S, [a] = t.vs, t.j, t.solution, t.W.claim.free
        rest, every = Var("no cell", a.size // k.size - j.size or 1), Var("any cell", a.size // k.size)
        empty = [equal(S(Aff(j.size, ((every.size, k), (1, rest)))))] * (every.size > j.size)
        ghost, law = ("such", S, S.tops, List(claims := solved(S, x.digits) + empty)), Law(props([]), props(claims))
        self.hows[S], self.laws[filed(law, x.digits, [(S, ghost)])] = lambda: How(("ghost", *ghost), [t.x, *t.y]), None
        self.by_rule(granted(x.digits, [(S, ghost)], law, [], claims))
        fine, same = equal(t.W((k, every)), S((k, every))), equal(t.W(a), S(a))
        starts = [
            (claim, tie(j, claim.terms[0].fs[0].args[0].sub({k: aff(0)})).sum(*claim.free[1:])) for claim in x.cells
        ]
        for claim, *how in [
            (
                fine,
                [t.W, *t.filled, *empty],
                [(whole.in_ranges(every, [j.size, rest.size][: 1 + len(empty)]), S((k, every)))],
            ),
            (same, [], [(fine, -tie(a, (k, every)).sum(k, every))]),
            *((new, [same], [(old, -ONE)]) for new, old in zip(x.cells, claims)),
            (
                t.rule,
                [gathered, is_cell],
                [(whole.in_ranges(j, [claim.free[1].size for claim in x.cells]), t.cell), *starts],
            ),
            (start, [outputs, x.out], [(x.equation, -ONE)]),
        ]:
            self.truths[claim] = self.reason(claim, *how)


CHAIN = mixins(
    *(f"plan.moves.chain.honest_{x}" for x in ("third.HonestSwitch", "chain.HonestChain", "pairs.HonestPairs"))
)


class Planned(
    HonestTenants,  # hybrid
    HonestPages,
    HonestClassed,
    *CHAIN,
    HonestTape,
    HonestSieves,
    HonestClosing,
    HonestCharts,
    HonestOnce,
    Moves,
):
    plans = True
