# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's late messages, masks, numbers and carries. See spec/PROTOCOL.md, section 8."""

from functools import partial

from plan.exact import MASK_BITS, WORD_BYTES, WORDS
from plan.moves import advice, fields, rules
from plan.moves.closing import J, ONLY, carried
from plan.moves.extension import reads
from plan.moves.fields import Long, digits, ints, most, ranged, reached, two
from plan.moves.honest import Honest, fresh, part_of, placed, stripped
from plan.moves.late import UNIT, WORD, Late
from plan.moves.plans import How, Slots, body
from plan.moves.rules import is_bit
from plan.moves.syntax import (
    EXACT,
    ONE,
    Claim,
    Leaf,
    List,
    Var,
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

BIT, PIECE = variables(bit_of_mask=MASK_BITS, piece_of_mask=MASK_BITS // 64 + 1)
WIDTH = 8 * WORD_BYTES
HALF_RANGE = WIDTH * WORDS - 1


def number(bits, *at):
    return (ints(bits)(*at, BIT) * two(BIT)).sum(BIT)


class HonestLate(Late):
    masked = Honest.masked

    def __init__(self, m, late, q):
        super().__init__(m, late, q)
        self.holds, self.by_rule, self.runs = m.holds, m.by_rule, {}
        self.holds(self.equation.claim)
        t, i = late.mask_table, Var("i", late.pool.size)
        with in_field(None):
            v, T, self.bits = self.axes(t), self.reference(t), Leaf("bits of masks", (i.size, BIT.size))
            index, entry = (v.digits, v.c, (v.slot, v.plane), v.lane), self.bits(
                (v.side, v.c, v.j1, v.slot), (v.plane, v.lane)
            )
            made = m.makes(T, vs := fresh(*T.shape), *placed(vs, index, entry))
            T.at_first = True
            self.holds(is_bit(T(*v.all)), [*made, is_bit(self.bits(i, BIT))])
            [laid] = self.holds(equal(self.near(t)(*index), entry), [(self.same(t), 1), *made])
        [self.in_bits] = self.holds(
            equal(self.pool(i), number(self.bits, i)),
            [self.pool, *self.readings.values(), *self.by_rule(fields.alike(laid))],
        )

    # Masks

    def random_bits(self, numbers, masks=None):
        """Those of the pool's random numbers in this list, whose residues are the masks. Returns them, and the claim that says so."""
        assert self.taken.isdisjoint(own := {(self.planned, i) for i in numbers}), "a mask serves twice"
        self.taken.update(own)
        n = len(own)
        j, words, slots = Var("its mask", n), Leaf("long masks", (n, PIECE.size)), Slots(n)
        self.hows[words], self.tape[words] = lambda: How(("longs", slots, j.top, MASK_BITS)), None
        words.drawn_as = (
            self.stream(self.planned.mask_table.planes.buffer),
            numbers,
        )  # Each takes 11 words, card after card.
        whole = (ints(words)(j, PIECE) * two(64 * PIECE)).sum(PIECE)
        self.given_acts[small := ranged([whole], 0, 2**MASK_BITS - 1)] = [], (
            "know",
            False,
            ("back", "long", words, j, PIECE),
        )
        bits, rule = digits("bits of masks", [j], small, 0, 1, BIT)
        spells, _ = self.by_rule(rule)
        with in_field(EXACT):  # The bits are needed before the prime.
            self.by_rule(rule._replace(words=of_field(*rule.words[2]), gives=[fields.here(spells), rule.gives[1]]))
        with in_field(None):
            [bits.are_bits] = self.by_rule(rules.withinBits(bits, [j, BIT]))
        if not masks:
            return bits
        masks.flag, self.slots_of[masks], words_of = Leaf("fair", ()), slots, (self.field, slots, j.top, MASK_BITS)
        self.hows.update(
            {
                masks.of: lambda: How(("lateMasks", *words_of), [words]),
                masks.flag: lambda: How(("fairFlag", *words_of), [words]),
            }
        )
        self.given_acts[residues := equal(masks(j), whole)] = [], (
            "know",
            False,
            ("back", "masks", masks.of, words, j, PIECE),
        )
        self.hopes.append(("fair", masks.flag, *words_of))
        masks.hope = rules.within(masks.flag, 1, 1)
        self.given_acts[masks.hope] = [], ("hope", masks.hope)
        return bits, *self.holds(equal(number(bits, j), masks(j)), [], [(spells, -ONE), (residues,)])

    def in_run(self, first, part):
        self.runs[first] = part
        with in_field(None):
            claim = part_of(self.bits, first, part, [BIT])
        return [self.in_bits, *self.by_rule(fields.alike(claim))]

    def start_sumcheck(self, masks, U, pads, total):
        order, n, (*_, last) = U.order, U.j.size, U.order.runs
        (t, i, m, y), D = variables(t=n, i=last, m=last, y=max(1, U.more)), U.D
        by_rank = (
            [*range(n - U.more, n)]
            + [D * i + e for e in range(D - 1, 0, -1) for i in range(last)]
            + [D * i for i in reversed(range(last))]
        )
        bits, spelled = self.random_bits([masks.offset + x for x in by_rank], U.sigma)
        with in_field(None):
            turned = define("turned bits", [i, BIT], term := (tie(i.top, i + m.aff) * bits(n - last + m, BIT)).sum(m))
            small = [
                rules.within(bits, 0, 1),
                *self.by_rule(rules.withinBy(turned, [i, BIT], [term], [rules.within(bits, 0, 1)], 0, 1)),
            ]
            part = define(
                "bits in order",
                [t, BIT],
                (tie(t, D * i) * turned(i, BIT)).sum(i),
                *((tie(t, D * i + e) * bits(U.first[e] + i, BIT)).sum(i) for e in range(1, D)),
                *[(tie(t, n - U.more + y) * bits(y, BIT)).sum(y)] * (U.more > 0),
            )
            [part.are_bits] = self.holds(
                is_bit(part(t, BIT)), [part, bits.are_bits, *self.by_rule(rules.withinBits(turned, [i, BIT]))]
            )
            small += self.by_rule(rules.bitWithin(part, [t, BIT]))
        by = [
            *self.in_run(masks.offset, part),
            *(self.by_rule(fields.lift(x.claim, small))[0] for x in (part, turned)),
            spelled,
            order,
            *order.reads,
        ]
        in_order = self.holds(equal(self.pool(masks.offset + t), (order(U.j, t) * U.sigma(U.j)).sum(U.j)), by)
        self.holds(U.sigma.claim, [*in_order, Honest.ranks_once(self.m, order)])
        if masks.size > n:
            bits, spelled = self.random_bits(range(masks.offset + n, masks.offset + masks.size), pads)
            self.holds(pads.claim, [*self.in_run(masks.offset + n, bits), spelled])
        share, mu = (stripped(x, len(U.ks)) for x in total.terms)
        self.holds(total, adding=[(self.masked(-mu, share), ones(U.ks))])

    def on_late_end(self, late):
        super().on_late_end(late)
        if rest := range(late.used, late.pool.size):
            self.runs[late.used] = self.random_bits(rest)
        with in_field(None):
            how, i = self.join_parts(self.bits, self.runs, [BIT], None), Var("i", late.pool.size)
            self.hows[self.bits], claim = lambda: how, is_bit(self.bits(i, BIT))
            cover = self.in_ranges(i, [x.shape[0] for x in how.reads])
            self.holds(claim, [*how.claims, *(x.are_bits for x in how.reads)], [(cover, -t) for t in claim.terms])

    # Messages

    def send(self, *what):
        x = super().send(*what)
        x.of.prime, x.now, x.entries = self.field, self.now, []
        self.hows[x.of] = partial(self.stacked_message, x)
        return x

    def stacked_message(self, x):
        masks, every = x.entries[0][0].leaves[0], reads(t for terms in x.entries for t in terms)
        x.of.real = "lateStack", self.field, x.now, x.entries
        entries = [(first.fs[0].args[0].c, [first._replace(fs=first.fs[1:])], rest) for first, *rest in x.entries]
        return How(("fairStack", self.field, x.now, masks.of, self.slots_of[masks], MASK_BITS, entries), every)

    def entry_is(self, message, *terms):
        """The first term is a mask times coins."""
        [x], [masks], coins = message.leaves, terms[0].leaves, [k[1].of for k in Claim(terms[:1]).coins]
        x.entries.append(list(terms))
        self.slots_of[masks].after += (y for y in reads(terms) if y is not masks.of)
        claim, why = equal(message, *terms), ("fair", x.of, masks.flag, [(y, 0) for y in coins])
        self.given_acts[claim.debt(x.now)] = [masks.hope], ("know", False, ("back", *why))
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
        self.hows[a := Leaf("coefficients", [D + 1])] = lambda: How(
            ("lateCoefs", self.field, now, k, List(ks[1:]), terms, D),
            [x for x in reads(terms) if all(x is not c.of for _, c in ks)],
        )
        sent_terms = [stripped(t, len(ks) - 1) for _, t in sent]
        self.rounds_sent[id(sent)] = a, *(
            self.masked(x, -share, ints(a)(n)) for (n, _), x, share in zip(sent[::2], sent_terms[::2], sent_terms[1::2])
        )


class HonestClosing:
    def late_moves(self, late, q, claims):
        for claim in claims:
            self.by_rule(fields.down(claim))
        return HonestLate(self, late, q)

    def advises(self, x, t, told, V):
        v, T, B, P, vs, [S, *_] = self.axes(t), self.reference(t), x.B, x.planes, x.vs, told.leaves
        place = Var("place of residues", vs[1].size // 32)
        U, at, j = Leaf("second form", (advice.BITS, *x.X.shape)), ((v.side, v.c), (place, v.lane)), advice.BIT
        self.ghost(U, ("is", U, "below", x.q, x.X.of, x.X.of.tops), [x.q, x.X.of])
        gives = [is_bit(U(j, *vs)), equal(x.X.of(*vs), *advice.under(U, x.q, vs))]
        with in_field(x.q):
            self.by_rule(rules.Rule(of_field("underIs", U, x.X.of, *x.X.of.move[1][4:], j, List(vs)), x.q.debts, gives))
        made = x.made = self.makes(
            T,
            own := fresh(*T.shape),
            *(
                placed(own, [t.places * v.side + v.j2.size * place + row // t.R, v.c, row % t.R + j, v.lane], bit)[0]
                for row, bit in ((0, B(*at, j)), (advice.SECOND, U(j, *at)))
            ),
        )
        for claim in is_bit(T(*v.all)), *self.entry_claims(t, T).zeros:
            self.holds(claim, [*made, B.are_bits, gives[0]])
        self.holds(x.are_planes, [P, *made])
        self.holds(x.range, [*x.by[:2], P, *made], [(self.spelled_advice(x), -ONE), (gives[1], -ONE)])
        words = self.in_digits("true words", partial(B, *vs), B.are_bits, vs, 16)
        S.told = true, spare = define("true test", told.free, rules.renamed(-told.terms[1], {V: words})), self.random(
            Leaf("spare", ())
        )
        self.add("define_all", true)
        [sent] = self.makes(S, told.free, true(*told.free))
        self.hows[S] = lambda: body(sent)._replace(reads=S.told)
        self.holds(
            told,
            [
                sent,
                true,
                *self.holds(rules.same(words, V, V.claim.free), [words, V, words.padded, V.padded, x.are_planes]),
            ],
        )

    def way_forward(self, rule):
        _, kind, _, o, _, steps = rule.words[2]
        if kind != "steps" or steps[0][0] != "round":
            return super().way_forward(rule)
        a, *rests = self.rounds_sent[id(steps[0][1])]
        return [rule.needs[0], *(x.debt(o[1]) for x in rests)], ("back", "round", o, steps[0][1], a)

    def commits(self, words, i, small, *terms):
        """The words are these terms in i, which read one leaf with this bound. Returns the claim."""
        leaf, (card, left) = self.committed_number(words), variables(card=self.cards, left=words.size)
        [made], leaf.small = self.makes(leaf, [ONLY, i], *terms), small
        self.holds(
            leaf.claim,
            [
                made,
                *self.fills(
                    words,
                    dict.fromkeys(words.axes, left) | {"card": card},
                    *(t.at({i: (card, left) if card.top else left}) for t in terms),
                ),
            ],
        )
        leaf.made = made
        return made

    def within(self, leaf, bound):
        return self.by_rule(
            rules.withinBy(leaf, leaf.made.free, [-t for t in leaf.made.terms[1:]], [leaf.small], *bound[-2:])
        )

    def commits_number(self, words, term, point, bounds, sizes):
        """Returns the exact claims that unfold the words to digits, and that those spell the term times 2^point, plus half of their range."""
        with in_field(EXACT):
            [small] = self.by_rule(
                reached(
                    [term, 2 ** (HALF_RANGE - point) * ONE], 0, 2 ** (HALF_RANGE + 1 - point) - 1, bounds, sizes, []
                )
            )
            leaf, rule = digits("digits", term.free, small, point, WIDTH, WORD)
            spells, bound = self.by_rule(rule)
        vs, i = (*term.free, WORD), Var("any word", self.cards * words.size)
        flat = define(
            "words",
            [i],
            *map(tie(i, vs).sum(*vs).inside, terms := [leaf(*vs), -(2 ** (WIDTH - 1)) * tie(WORD, WORD.top)]),
        )
        made = self.commits(
            words,
            i,
            *self.by_rule(rules.withinFlat(flat, [vs], terms, [bound], -(2 ** (WIDTH - 1)), 2**WIDTH - 1), by=[flat]),
            flat(i),
        )
        small = self.within(own := made.terms[0].leaves[0], rules.within(own, -(2**WIDTH), 2**WIDTH))
        made = self.holds(equal(own(ONLY, vs), *terms), [made, flat])
        with in_field(EXACT):
            return *self.by_rule(fields.lift(*made, [bound, *small])), spells

    def closes(self, late, equation, phi, is_phi, modulus, bounds, equations, D, i, test):
        for x in (x for x in late.moves.matrices if x.leaf.carried):
            a, b, value = x.term.leaves
            self.promised[ranged([value(*value.let.params)], -(2**128), 2**128)] = None
            in_digits, spells = self.commits_number(
                x.taken, x.term, UNIT, [a.bound, b.bound], [(value, value.let.params, -(2**128), 2**128)]
            )
            self.holds(x.said, [in_digits], [(spells, fields.half(UNIT))])
        # The quotient by the prime
        body = List([-phi, *equation.terms[1:]])
        given = [bounds.get(x.of) or x.bound for x in Claim(body).leaves if x.kind == 0]
        R = most(body, 0, {ints(x): max(-lo, hi).bit_length() for _, x, _, lo, hi in given})
        K = Long(
            self.ghost(leaf := Leaf("quotient", [10]), ("is", leaf, "quotient", modulus.of, body, 10), reads(body)), 0
        )
        with in_field(modulus.of):
            needs = [
                *(self.holds(Claim(body), is_phi, [(equation, -ONE)]) if is_phi else [equation]),
                *self.by_rule(reached(body, -R, R, given, [], [])),
            ]
            divided, _ = self.by_rule(
                rules.Rule(
                    of_field("quotientIs", leaf, body, 10, R),
                    needs,
                    [fields.exactly(Claim([-modulus(0) * K(), *body])), ranged([K()], -R, R)],
                )
            )
        in_digits, spells = self.commits_number(late.k, K(), 0, [], [(K, [], -R, R)])
        # The carries
        [left], C = D.claim.terms[1].leaves, Leaf("carries", [i.size])
        self.ghost(C, ("is", C, "carries", left, i.top), [left])
        R, claim = bounds[left][-1], carried(left(J), C, i)
        with in_field(EXACT):
            zero = self.holds(
                Claim([(ints(left)(J) * two(8 * J)).sum(J)]), [*equations(), in_digits, (spells, 1)], [(divided, -ONE)]
            )
            _, small = self.by_rule(
                rules.Rule(
                    of_field("carried", C, left, J, i, R),
                    [bounds[left], *zero],
                    [claim, rules.within(C, -(R // 255), R // 255)],
                )
            )
        made = self.commits(late.carries, i, small, C(i))
        self.holds(test, self.holds(equal(D(ONLY, J)), [D, made], [(claim, -ONE)]))

    def number_fits(self, number, Z, array, powers, spelled, squares):
        (card, left, b), half, (_, i) = (
            variables(card=self.cards, left=Z.words.size, b=Z.width),
            2 ** (Z.width - 1),
            number.made.free,
        )
        raised = define("raised words", [i], *(terms := [*(-t for t in number.made.terms[1:]), half * ONE]))
        self.by_rule(rules.withinBy(raised, [i], terms, [number.small], 0, 2 * half - 1))
        bits, are_bits, spells = self.binary(raised, b.size)
        entry = self.fills(
            array, dict(card=card, left=left, k=ONLY, bit=b), bits(b, (card, left) if card.top else left)
        )
        self.holds(
            spelled, [*entry, spells, raised, number.made], [(number.claim, ONE, {number.claim.free[1]: (card, left)})]
        )
        self.holds(squares, [*entry, are_bits])
