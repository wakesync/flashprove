# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's messages and masks in G, its folded trees, the switch and G's end."""

from functools import cache, partial

from plan.moves import rules
from plan.moves.extension import ELEMENT, I as BIT, J, WORD, over, reads, view
from plan.moves.honest import Honest, fresh, part_of, placed, stripped
from plan.moves.honest_roots import word_stream
from plan.moves.plans import How, Slots
from plan.moves.roots import Roots
from plan.moves.rules import is_bit
from plan.moves.chain.switch import DIGITS, SKIP, TAIL
from plan.moves.syntax import (
    ONE,
    TWO,
    Claim,
    Leaf,
    List,
    Var,
    aff,
    bit,
    coin,
    define,
    equal,
    in_field,
    of_field,
    ones,
    tie,
    variables,
)
from plan.moves.chain.third import G, alike, alikeWords, element, in_ring, ints, spans, word_bit, bits_view
from plan.moves.chain.third_equation import Third


def half():
    return Var("half_of_pair", 2)


class HonestThird(Third):
    masked = Honest.masked

    def __init__(self, m):
        super().__init__(m)
        self.holds, self.by_rule, self.runs = m.holds, m.by_rule, {}
        self.holds(self.equation.claim)

    def random_pairs(self, x, tape):
        slots, vs = Slots(x.shape[0]), fresh(*x.shape)
        self.slots_of[x], self.tape[x.of] = slots, equal(x(*vs), *tape(*vs))
        self.hows[x.of] = lambda: How(("pairs", slots, slots.count - 1))
        return x

    @cache
    def stream(self):
        words = self.m.stream(self.planned_G.pool.buffer)
        return lambda at: words(0, at)

    def in_pool(self, first, part):
        """The claims that give the pool's entries from this one on."""
        self.runs[first], words = part.of, self.m.pool_of_G.words
        self.hows[words] = lambda: self.join_parts(words, self.runs, [half()], self.unused)
        with in_field(None):
            claim = part_of(words, first, part.of, [half()])
        return [self.m.pool_of_G.is_words, *self.by_rule(alike(G, claim, element))]

    def unused(self, first, n):
        return self.random_pairs(element(Leaf("unused masks", (n, 2))), lambda i: [self.stream()(first + i)]).of

    def start_sumcheck(self, masks, U, pads, total):
        order, n, pool = U.order, U.j.size, self.stream()
        t = Var("t", n)
        sigma = self.random_pairs(U.sigma, lambda j: [(order(j, t) * pool(masks.offset + t)).sum(t)])
        part = define("masks in order", [t], (order(U.j, t) * sigma(U.j)).sum(U.j))
        self.holds(U.sigma.claim, [*self.in_pool(masks.offset, part), part, Honest.ranks_once(self.m, order)])
        if masks.size > n:
            self.holds(
                pads.claim,
                self.in_pool(masks.offset + n, self.random_pairs(pads, lambda u: [pool(masks.offset + n + u)])),
            )
        share, mu = (stripped(x, len(U.ks)) for x in total.terms)
        self.holds(total, adding=[(self.masked(-mu, share), ones(U.ks))])

    def send(self, *what):
        x = super().send(*what)
        x.of.in_G, x.now, x.entries, x.pads = True, self.now, [], []
        self.hows[x.of] = partial(self.stacked, x)
        return x

    def stacked(self, x):
        entries = [(first.fs[0].args[0].c, [first._replace(fs=first.fs[1:])], rest) for first, *rest in x.entries]
        return How(
            ("thirdStack", x.now, x.entries[0][0].leaves[0].of, entries), reads(t for terms in x.entries for t in terms)
        )

    def entry_is(self, message, *terms):
        """The first term is a mask times coins."""
        [x], [masks] = message.leaves, terms[0].leaves
        x.entries.append(list(terms))
        self.slots_of[masks].after += (y for y in reads(terms) if y is not masks.of)
        claim, coins = equal(message, *terms), [(k[1].of, k[1].shape[0]) for k in Claim(terms[:1]).coins]
        x.pads += (c for c in coins if c not in x.pads)
        self.given_acts[claim.debt(x.now)] = [], ("know", False, ("back", "pads", x.of, x.pads))
        return self.by_rule(
            rules.Rule(of_field("shared", "assume", claim.over(), [], x.now), [claim.debt(x.now)], [claim])
        )[0]

    def says(self, claim):
        value, _, pad, message = claim.terms
        k, xi = pad.fs[0].head[1], pad._replace(fs=pad.fs[1:])
        self.holds(claim, [self.entry_is(-message, xi * bit(k, 0, 0) * coin(k), value)])

    def coefficients(self, ks, sent):
        D, k, once, now = sent[-1][0], ks[0], coin(ks[0]).fs[0], self.now
        terms = [cell.term for cell in self.cells if [f for f in cell.term.fs if f.head[1] == k] != [once]]
        self.hows[a := Leaf("coefficients", [D + 1, 2])] = lambda: How(
            ("thirdCoefs", now, k, List(ks[1:]), terms, D),
            [x for x in reads(terms) if all(x is not c.of for _, c in ks)],
        )
        sent_terms = [stripped(t, len(ks) - 1) for _, t in sent]
        self.rounds_sent[id(sent)] = a, *(
            self.masked(x, -share, element(a)(n))
            for (n, _), x, share in zip(sent[::2], sent_terms[::2], sent_terms[1::2])
        )


class HonestSwitch:
    def third_moves(self):
        return HonestThird(self)

    # Folded trees

    @cache
    def tails_of(self, trees):
        return word_stream(self.stream(trees.tails.buffer).label, self.cards, 2 * trees.tails.size // 4)

    @cache
    def trees_made(self, trees):
        return []

    def on_fold_commit(self, trees):
        super().on_fold_commit(trees)
        tree, made = self.tree, self.trees_made(trees)
        (f, ans, z, (_, length, *_)), (card, i, j), number = (
            tree.O,
            variables(
                card=self.cards, pair_of_tail=SKIP // 2 // self.cards, pair_of_pad=(TAIL - SKIP) // 2 // self.cards
            ),
            len(made),
        )
        made.append(tree)
        stream = self.tails_of(trees)
        tail = self.random(
            Leaf("tail", (TAIL // 2, 2)),
            tape=lambda row, h: [
                term
                for at, ahead, v in ((0, 0, i), (SKIP // 2, i.size, j))
                for term in placed(
                    [row], [at + aff((card, v))], stream(card, TAIL // self.cards * number + 2 * (ahead + v) + h)
                )
            ],
        )
        slots = self.slots_of[tail]
        self.hows[tail] = lambda: slots.after.append(tree.load) or How(("words", slots, tail.tops))
        self.hows[tree.words] = lambda: self.join_parts(tree.words, {0: tail, TAIL // 2: tree.load}, [half()], None)
        self.hows[f] = lambda: How(("folded", tree.words, length, trees.n), [tree.words])
        self.hows[ans] = lambda: How(("foldAt", tree.words, length + 2**32 * SKIP, z), [tree.words, z])
        self.blocks[f] = [(1, 16, TAIL // 16)]
        self.answers.append((ans, f, z))
        self.skips.append((1, f, SKIP // 16))

    def true_messages(self, root, x, rounds, group, z, tests, row, h, p):
        """Lays a group's pieces. Returns what is to be done once all are laid."""
        W, s, (q, j), card, past = group.W, group.s, (x.q, x.j), self.card, rules.past(row, SKIP // 2)
        words = [view(r.tree.words, WORD) for r in rounds]
        made = self.makes_words(W, [s, row, h], *(tie(s, k) * w(row, h) for k, w in enumerate(words)))
        for y, start, i in group.pieces:
            self.lay_pairs(y, (W, start), card, 32 * i + s, W, [s, start // 2 + aff((card, i))])
        inside, outside = [], []
        for k, (r, w) in enumerate(zip(rounds, words)):
            f, ans, own, _ = r.tree.O
            claim = equal(view(r.columns, WORD)(q, j), (w(row, h) * x.V.power((row, h), q, j)).sum(row, h))
            inside.append(
                (
                    self.back(
                        claim,
                        ("leaves", r.columns, f, x.M, x.V, row, h, q, j, x.position),
                        [r.columns.claim, over(x.V.claim)],
                    ),
                    -tie(s, k),
                )
            )
            point = self.holds_in_E(equal(z(k, p), view(own, ELEMENT)(p)), [z])
            claim = equal(
                view(ans, ELEMENT)(p), (w(SKIP // 2 + past, h) * z.power(SKIP + aff((past, h)), k, p)).sum(past, h)
            )
            outside.append(
                (self.back(claim, ("answers", ans, z, [aff(k), p.aff], row, h, p), [over(point)]), -tie(s, k))
            )
            rule = alikeWords(W, r.tree.words, [k, SKIP // 2 + past], [SKIP // 2 + past], h)
            self.holds_in_E(rule.needs[0][1][2], [made])
            assert self.by_rule(rule) == [r.is_message]
        self.holds_in_E(tests[0], [made], inside)
        self.holds_in_E(tests[1], [made], outside)

    def same_messages(self, root, group, claims):
        """The claims in E that the pieces are the root's words."""
        for (_, start, i), claim in zip(group.pieces, claims):
            words, same = self.same_element((group.W, start))
            self.holds_in_E(claim, [], [(words, ONE)])
        self.holds(group.same, adding=[(same, ONE)])

    # The switch

    def on_spelled(self, elements, bits):
        if not any(line.op == "gather" for line in self.writers[elements.buffer]):
            return super().on_spelled(elements, bits)
        Roots.on_spelled(self, elements, bits)
        self.elements[elements.buffer].array = bits

    def true_switch(self, x, bits, claim, w, b):
        E, (card, own, _), i = self.E, x.bits.claim.free, bits.claim.free[0]
        whole = E.define("M", [i], *((tie(i, (w, b)) * -t).sum(w, b) for t in claim.terms[1:]))
        true = E.define("M", [card, own], whole((card, own)))
        its = E.bits_of(true)
        [filled] = self.fills(x.array, dict(card=card, i=own, bit=J), its(card, own, J))
        self.holds(is_bit(filled.terms[0]), [filled, its.bits])
        made = self.makes(x.bits, [card, own, J], its(card, own, J))
        self.holds(x.bits.claim, [*made, filled])
        is_true = self.holds_in_E(
            equal(x.leaf(card, own), true(card, own)),
            [x.leaf, self.lifted(rules.same(x.bits, its, [card, own, J]), made), its.spells],
        )
        flat = self.holds_in_E(
            equal(E.element(bits)(i), whole(i)),
            [E.element(bits), E.lift(bits.claim), x.leaf, true],
            [(is_true, -tie(i, (card, own)).sum(card, own))],
        )
        self.holds_in_E(claim, [flat, whole])

    def true_digits(self, digits, entry, digit, equation, phi, phi_bits, spelled, spells, lowest):
        (card, j, d), (i, _), (w, b) = variables(card=self.cards, **digits.axes), digit.claim.free, lowest.free
        w, b = (w, b) if w.size == 2 else (b, w)
        flat = define("counts", [w, b], *spells.terms[: len(spelled)])
        small = [self.spans[x] for x in Claim(spells.terms[: len(spelled)]).leaves]
        self.by_rule(rules.withinBy(flat, [w, b], list(spells.terms[: len(spelled)]), small, 0, 2**DIGITS - 1))
        bits, are_bits, sums = self.binary(flat, DIGITS)
        laid = define("digits", [i, d], (tie(i, (w, b)) * bits(d, w, b)).sum(w, b))
        filled = self.fills(digits, dict(card=card, j=j, digit=d), laid((card, j), d))
        [laid_bits] = self.holds(is_bit(laid(i, d)), [laid, are_bits])
        self.holds(is_bit(entry), [*filled, laid_bits])
        [same] = self.holds(equal(digit((w, b), d), bits(d, w, b)), [digit, *filled, laid])
        powers = sums.terms[0].leaves[0]
        self.holds(spells, [same, powers], [(flat.claim, ONE), (sums, ONE, dict(zip(sums.free, (w, b))))], DIGITS)

        # The lowest digits are phi's bits.
        units, counted, last = self.units_of_G, self.lifted_to(G, spells), {w: 1, b: 63}
        gap, at_top = [ints(digit)((w, b), 0), -ints(phi_bits)(b, w)], tie((w, b), 127)
        need = in_ring(
            G, [*map(TWO.power((w, b)).sum(w, b).inside, gap), *((-TWO.power(127)).inside(t.at(last)) for t in gap)]
        )
        self.holds(
            need,
            [units, phi_bits.spelled, *(weights.spelled for *_, weights in spelled)],
            [(equation, ONE, {}), (counted, units((w, b)).sum(w, b), {})],
        )
        [low] = self.by_rule(
            rules.Rule(
                ("third", False, ("apart", gap, w, b)), [need], [in_ring(G, [*gap, *map((-at_top).inside, gap)])]
            )
        )
        tops = []
        for x, its in (phi, phi_bits), *((weights.of_G, weights) for *_, weights in spelled):
            vs = list(x.claim.free)
            claim = in_ring(G, [bits_view(x.of)(63, *vs, 1)])
            self.by_rule(
                rules.Rule(("third", False, ("topBit", x.of, x.of.move[1][2:], list(map(aff, vs)))), [], [claim])
            )
            tops += self.holds(
                in_ring(G, [ints(its)(63, *vs, 1)]),
                adding=[(claim, ONE, {}), (word_bit(its, x.of, [*vs, half()], BIT), ONE, {half(): 1, BIT: 63})],
            )
        [top] = self.holds(in_ring(G, [t.at(last) for t in gap]), tops, [(counted, ONE, last)])
        both = self.holds(in_ring(G, gap), adding=[(low, ONE, {}), (top, at_top, {})])
        bounds = [self.spans[digit], self.spans[phi_bits]]
        self.by_rule(
            rules.Rule(("third", False, ("small", list(lowest.terms), spans(bounds))), [*both, *bounds], [lowest])
        )
