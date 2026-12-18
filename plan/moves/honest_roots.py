# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's binary roots, fingerprints and messages in E. See spec/PROTOCOL.md, section 5."""

from functools import cache, cached_property
from itertools import product as choices

from plan.binary import is_binary
from plan.moves import rules
from plan.moves.algebra import Work, chain
from plan.moves.extension import (
    BASIS,
    BASIS_AT_POINTS,
    ELEMENT,
    Even,
    H,
    I,
    J,
    WORD,
    X,
    Y,
    apart,
    assume,
    claims,
    extWords,
    lift,
    over,
    parities,
    reads,
    steps,
    sumIs,
    two,
    view,
)
from plan.moves.fingerprints import HALF, LANE, words_a_place
from plan.moves.honest_tables import HonestTables
from plan.moves.plans import How
from plan.moves.roots import IN_TOTAL, ROW, RUN, placed
from plan.moves.rules import is_bit
from plan.moves.syntax import (
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    aff,
    coin,
    define,
    equal,
    numbered,
    ones,
    product,
    tie,
    variables,
)
from plan.moves.tables import own_variables


def rank(blocks, a, n):
    """Of mask n of round a. A message has one mask with the weight 1, and its others rank lower."""
    return 27 * (blocks - 1 - a) + (26 if n == 13 else n - (n > 13))


def ranked(n):
    """Runs of masks, and of their ranks."""
    runs = [(27 * a + first, rank(n // 27, a, first)) for a in range(n // 27) for first in (0, 14)]
    return (
        [(first + RUN, own + RUN) for first, own in runs]
        + [(27 * a + 13, rank(n // 27, a, 13)) for a in range(n // 27)]
        + [(k, k) for k in range(n - n % 27, n)]
    )


def word_stream(label, *shape):
    leaf = Leaf("random words", shape)
    leaf.label, leaf.narrow = label, True
    return leaf


class HonestRoots(HonestTables):
    # Reasons and leaves in E

    def holds_in_E(self, claim, *how):
        self.afterwards(lambda found: [*map(self.by_rule, found())], self.E.proof(claim, *how))
        return claim

    def lifted(self, claim, by):
        return claims(self.by_rule(lift(claim, self.E.bounds_in(claim.terms)), by=by))[0]

    def back(self, claim, why, needs=(), now=None):
        """By one of the rules that only a plan has."""
        self.given_acts[over(claim, now)] = needs, ("know", False, ("back", *why))
        return claim

    def makes_words(self, leaf, vs, *terms):
        self.hows[leaf] = lambda: How(("low", List(vs), List(terms)), reads(terms))
        return self.back(equal(view(leaf, WORD)(*vs), *terms), ("made", leaf))

    def random_tail(self, root, load):
        card, i = variables(card=self.cards, i=root.code.tails)
        stream = word_stream(root.message["label"], card.size, 64 * i.size)
        tail = self.random(
            Leaf("tail", (card.size * i.size, 64)),
            [load],
            lambda col, row: [placed([col, row], [(i, card)], stream(card, (i, row)))],
        )
        self.hows[tail] = lambda: How(("words", self.slots_of[tail], tail.tops))
        return tail

    def random_sigma(self, stream, first, n):
        sigma = self.random(
            Leaf("sigma", (n, H.size)),
            tape=lambda j, h: [
                placed([j, h], [own], stream(0, first + mask + stream.shape[1] // H.size * h))
                for mask, own in ranked(n)
            ],
        )
        self.hows[sigma], self.slots_of[sigma].count = lambda: How(("elems", self.slots_of[sigma], n - 1)), n
        return view(sigma, ELEMENT)

    @cached_property
    def power_zero(self):
        """No rewrite drops y^0, but every element is a sum of powers of y."""
        one = self.E.define("one", [], ONE)
        return self.holds_in_E(
            equal(Y.power(0), ONE), self.E.infer(extWords(one.of, H, [])), [(one.claim, Y.power(0)), (one.claim, -ONE)]
        )

    # Roots

    def on_bitcommit(self, root, folded):
        super().on_bitcommit(root, folded)
        (f, ans, z, _, code, _), m, x, T = (
            self.roots[root].word,
            root.code.points,
            self.roots[root],
            self.cards * root.code.tails,
        )
        (col, position, s, n), rows, load = (
            variables(column=code.len, position=code.n, point=m, answer=64 * m),
            Leaf("rows", (code.len, 64)),
            Leaf("load", (code.len - T, 64)),
        )
        tail, entry = self.random_tail(root, load), view(rows, WORD)(col, ROW)
        past = equal(rows(T + (a := numbered(load.shape[0] - 1, 0)), r := numbered(63, 1)), load(a, r))
        self.hows[rows] = lambda: How(("rows", code.len, [(64, T, tail, load)]), [tail, load], [past])
        x.encodings = [
            self.makes_sum(x.W, [col, ROW], entry),
            self.makes_sum(ans, [n], (tie(n, (s, ROW)) * entry * view(z, BASIS)(col, s)).sum(s, ROW, col)),
            self.makes_words(f, [position, ROW], (entry * BASIS_AT_POINTS(col, position)).sum(col)),
        ]
        self.blocks[f] = [(0, 64, T - 2)]
        self.answers.append((ans, f, z))

        # Past the tails, its words are those of the stream and the islands.
        card, i = variables(card=self.cards, i=load.shape[0] // self.cards)
        x.flat, x.folded = Leaf("contents", (card.size, i.size, 64)), [self.roots[other] for other in folded]
        self.hows[x.flat] = lambda: self.contents(root) and self.hows[x.flat]()
        by = [
            x.in_columns,
            x.encodings[0],
            self.makes_words(load, [a, ROW], placed([a, ROW], [(i, card)], view(x.flat, WORD)(card, i, ROW))),
            self.back(
                rules.renamed(past, {y: view(y, WORD) for y in past.leaves}),
                ("alike", *(t.fs[0] for t in past.terms), WORD),
                [past],
            ),
        ]
        x.past = self.holds_in_E(equal(x.words(card, root.code.tails + i, ROW), view(x.flat, WORD)(card, i, ROW)), by)

    def makes_sum(self, leaf, vs, *terms):
        self.hows[leaf] = lambda: How(("ghost", "sum", List(vs), List(terms)), reads(terms))
        return claims(self.by_rule(sumIs(leaf, List(vs), List(terms), 0)))[0]

    def laid_rows(self, t):
        return self.printed_rows(t, self.reference(t)) if t.coded else self.reference(t)

    def true_layer(self, x, by, *terms):
        """Makes a leaf of these words. Returns it, the claim that says so, and a way to the claim that the layer has them."""
        true = view(Leaf("true words", x.words.shape), WORD)
        cover, around = [], [true(*x.vs)]
        for v, *at in zip(x.vs, *(own for own, _ in x.parts)):
            if len(runs := sorted({(a.c, a.most + 1 - a.c) for a in map(aff, at)})) > 1:
                cover += [(claim := self.E.lift(self.in_ranges(v, [n for _, n in runs])), t) for t in around]
                around = [-part * t for t in around for part in claim.terms[1:]]
        return (
            true,
            self.makes_words(true.of, x.vs, *terms),
            cache(lambda: self.holds_in_E(equal(x.words(*x.vs), true(*x.vs)), [x.laid, *by()], cover)),
        )

    def other_pieces(self, root, tables):
        return ()

    @cache
    def contents(self, root):
        """The claim that lays them out, and by table the equations that give its words."""
        x, own, terms, tables = (
            self.roots[root],
            {},
            [],
            [t for t in self.tick_of if is_binary(t) and t.words.root is root],
        )
        for t, piece in zip(tables, map(self.piece, tables)):
            v, pair = self.axes(t), Var("pair", words_a_place(t))
            value = X.power((HALF, LANE)) * view(self.laid_rows(t))(v.digits, v.c, (pair, HALF), LANE)
            at = v.j2.size * pair.size * aff((v.j1, v.a)) + piece.vs[3]  # A last slice goes on with the next words.
            row, vs = Leaf("words in a row", (self.cards, at.most + 1)), [self.card, Var("word", at.most + 1)]
            own[t] = *self.true_layer(piece, lambda: [has(), made], view(row, WORD)(self.card, at)), self.makes_words(
                row, vs, placed(vs, [(v.side, v.c), (*v.digits[1:], pair)], value)
            )
        for key, piece, value, row in self.other_pieces(root, tables):
            own[key] = *self.true_layer(piece, lambda: [has(), made], value), row
        if own:
            true, made, has = self.true_layer(
                x.stream, lambda: [x.past, laid], *(y for t in own for y in x.pieces[t].below(own[t][0]))
            )
            terms = [(at + u, true(self.card, first + aff((u, ROW)))) for first, at, u in x.runs]
        for y in x.folded:
            terms.append(
                ((row := self.elements[y.root.folded.buffer]).at, view(y.fold.of, WORD)(self.card, (row.u, ROW), H))
            )
        vs = x.past.free
        laid = self.makes_words(
            x.flat, vs, *(placed(vs, [self.card, at._replace(c=at.c - root.code.tails)], term) for at, term in terms)
        )
        return laid, {t: [is_true(), *by] for t, (by, is_true) in ((t, (x[1::2], x[2])) for t, x in own.items())}

    def on_spelled(self, elements, bits):
        super().on_spelled(elements, bits)
        x, n = self.elements[elements.buffer], elements.buffer.n
        card, i, _ = x.bits.claim.free
        if not (true := next((y.fold for root, y in self.roots.items() if root.folded is elements), None)):
            stream, size = word_stream(self.stream(elements.buffer).label, 1, H.size * n), n if n % 54 else 54
            (t, mask), x.sigmas = variables(t=n, mask=size), {
                first: self.random_sigma(stream, first, size) for first in range(0, n, size)
            }
            x.in_order = {
                first: self.E.define("masks", [mask], *(placed([mask], [at], sigma(own)) for at, own in ranked(size)))
                for first, sigma in x.sigmas.items()
            }
            x.row = self.E.define(
                "masks", [t], *(placed([t], [first + mask], own(mask)) for first, own in x.in_order.items())
            )
            true = self.E.define("masks", [card, i], x.row((card, i)))
        x.true, own = true, self.E.bits_of(true)
        [filled] = self.fills(bits, dict(card=card, i=i, bit=J), own(card, i, J))
        self.holds(is_bit(filled.terms[0]), [filled, own.bits])
        self.holds(
            x.bits.claim, [filled, *(made := self.makes(x.bits, [card, i, J], own(card, i, J)))]
        )  # The sheet may hold the masks that hide it.
        x.is_true = self.holds_in_E(equal(x.leaf(card, i), true(card, i)), [x.leaf, self.lifted(*made, []), own.spells])

    def binary_opening(self, root, is_fold, g, tests, query):
        x, row, (columns, M, f, q, position, _) = self.roots[root], self.elements[root.folded.buffer], query
        self.holds_in_E(
            is_fold,
            (
                [
                    row.leaf,
                    self.roots[row.root].past,
                    self.contents(row.root)[0],
                    *self.E.infer(extWords(x.fold.of, H, is_fold.free)),
                ]
                if row.root
                else [row.is_true]
            ),
        )
        picked = self.back(
            equal(view(columns, WORD)(q, ROW), (view(M)(q, position) * view(f, WORD)(position, ROW)).sum(position)),
            ("pick", *query),
            [columns.claim],
        )
        for claim in tests:
            self.holds_in_E(claim, [g, (is_fold, 1), x.fold, x.in_columns, picked, *x.encodings])

    # Sum-checks

    def masked_elements(self, message, entries):
        """An entry is (the ranks of its masks, its other terms). Returns the claims that say so."""
        entries = [[*map(self.sigma, sorted(ranks, reverse=True)), *rest] for ranks, rest in entries]
        now, read, found = self.E.now, reads(sum(entries, [])), []
        self.hows[message.of] = lambda: How(("extStack", now, entries), read)
        self.slots_of[self.sigma.of].after += read
        for n, entry in enumerate(entries):
            found.append(made := self.back(equal(message(n), *entry), ("made", message.of), now=now))
            self.by_rule(assume(made, 0, now))
        return found

    def binary_total(self, total, masks, totals):
        pool = self.elements[masks.buffer]
        self.sigma, own, [t] = pool.sigmas[masks.offset], pool.in_order[masks.offset], pool.flat.claim.free
        whole = self.holds_in_E(equal(pool.flat(t), pool.row(t)), [pool.flat, pool.is_true, pool.true])
        self.to_sigma = [
            *totals,
            self.holds_in_E(
                equal(pool.flat(masks.offset + (mask := Var("mask", *own.shape))), own(mask)), [whole, pool.row]
            ),
            own,
        ]
        self.blocks_of_masks = n = len(totals)
        made = self.masked_elements(total.terms[1].leaves[0], [([rank(n, 0, k) for k in IN_TOTAL], [])])
        self.by_rule(
            steps(
                False,
                self.E.now,
                total,
                [chain((work := Work(total.terms, made + self.to_sigma).finish()).steps)],
                work.used,
                None,
            )
        )

    def binary_round(self, claim, rounds, result, plain, a):
        now, ks, rest, blocks, coefs = (
            self.E.now,
            claim.pending[:3],
            claim.pending[3:],
            self.blocks_of_masks,
            view(Leaf("coefficients", (27, H.size)), ELEMENT),
        )
        riding, terms = ([t for t in claim.terms if (coin(ks[0]).fs[0] in t.fs) == alone] for alone in (True, False))
        self.hows[coefs.of] = lambda: How(
            ("extCube", now, List(ks), List(rest), terms, 2),
            [x for x in reads(terms) if all(x is not c.of for _, c in claim.pending)],
        )
        monomials = [
            -coefs(n) * product(coin(k, e) for k, e in zip(ks, es[::-1])) * ones(rest)
            for n, es in enumerate(choices(range(3), repeat=3))
        ]
        cube = self.back(Claim(terms + monomials, rest), ("made", coefs.of), now=now)
        later = [rank(blocks, a + 1, k) for k in IN_TOTAL if a + 1 < blocks]
        made = self.masked_elements(
            plain.body[0].leaves[0],
            [([rank(blocks, a, n), *later * (not n)], [coefs(n)]) for n in range(27) if n != 13],
        )
        true = [
            self.holds_in_E(equal(plain(m), x.terms[-1].leaves[0](m + (m > 12))), [plain, x, *self.to_sigma])
            for m, x in enumerate(made)
        ]
        g = [Term(-t.coef, t.bound, tuple(f for f in t.fs if f.head[1] not in ks)) for t in riding] + [
            -coefs(n) * ones(rest) for n in IN_TOTAL
        ]
        left = Claim([*map(ones(ks).inside, g), *result.terms], rest)
        self.E.infer(two())
        self.by_rule(
            steps(
                False,
                now,
                left,
                [chain((work := Even(left.terms, true).finish([(cube, -ONE)])).steps)],
                work.used,
                None,
            )
        )
        needs = [over(x, now) for x in (claim, left)]
        self.back(result, ("rounds", needs[0][1], rounds, g), needs, now)

    # Fingerprints and the end

    def true_words(self, f):
        for t, x in zip(f.tables, map(self.printed, f.tables)):
            (side, c), q, sources = x.card, Var("q", t.places), [d.table for d in t.draws] if x.draws else [t]
            Ts, by = list(map(self.laid_rows, sources)), [y for s in sources for y in self.contents(s.words.root)[1][s]]
            for T in Ts:
                self.by_rule(rules.bitWithin(T, own_variables(T)))
            codes = [y for rows in (*x.entry.leaves, *Ts) for y in rows.layers] if sources[0].coded else []
            if x.draws:
                entry = self.entry(self.printed_rows(t), side, c, q.aff, (x.pair, HALF), LANE)
                terms = [
                    placed(
                        [q, x.pair, side, c, HALF, LANE], [at, own], pick * T(self.axes(s).digits, c, (own, HALF), LANE)
                    )
                    for (at, own, pick, *_), s, T in zip(x.draws, sources, Ts)
                ]
                by += x.drawn, self.lifted(
                    equal(entry, *terms), [*codes, *self.is_gathered(t), *map(self.within_sides, sources)]
                )
                spelled = self.holds_in_E(
                    equal(x.drawn.terms[0], (X.power((HALF, LANE)) * parities(entry)).sum(HALF, LANE)), by
                )
                self.holds_in_E(x.pairs, [self.power_zero], [(spelled, ONE, {q: x.place})])
            else:
                self.holds_in_E(
                    x.pairs,
                    [
                        self.power_zero,
                        *by,
                        self.lifted(
                            equal(x.entry, Ts[0]((side, *x.place), c, (x.pair, HALF), LANE)), [*codes, self.same(t)]
                        ),
                    ],
                )
            self.holds_in_E(x.padded, [], [(x.pairs, -around, place) for around, place in x.spread])
        if f.c1:
            self.holds_in_E(f.whole, [], [(claim, -around) for claim, around, _ in f.parts])

    def parities_of(self, f, R, split, array, powers, spelled, squares):
        (card, n, b), low = variables(card=self.cards, left=f.halves.size, b=f.unbounded.width), Var(
            "low", f.unbounded.width - 1
        )
        self.by_rule(rules.withinBy(R, [J], [R(J)], [self.E.bounds[R]], 0, 2**b.size - 1), by=[])
        bits, are_bits, spells = self.binary(R, b.size)
        odd = self.fills(f.digits, dict(card=card, i=n, bit=0), bits(0, (card, n)))
        half = self.fills(f.halves, dict(card=card, i=n), (powers(low) * bits(1 + low, (card, n))).sum(low))
        entry = self.fills(
            array,
            dict(card=card, left=n, k=0, bit=b),
            placed([b, card, n], [low], bits(1 + low, (card, n))),
            tie(b, b.top),
        )
        self.holds(is_bit(odd[0].terms[0].at({n: Var("i", n.size)})), [*odd, are_bits])
        _, F, halves = split.leaves
        self.holds(F.claim, [*odd, *self.makes(F, [J], bits(0, J))])
        self.holds(split, [F, halves, *odd, *half, powers], [(spells, -ONE, {spells.free[0]: J})])
        bounds = self.by_rule(rules.bitWithin(bits, list(are_bits.free)))
        self.by_rule(
            rules.withinBy(
                halves, [J], [2**k * bits(1 + k, J) for k in range(low.size)], bounds, *self.E.bounds[halves][-2:]
            ),
            by=[halves, *half, powers],
        )
        self.holds(spelled, [*half, *entry, powers])
        self.holds(squares, [*entry, are_bits])

    def test_polynomial(self, N, *args):
        (is_sum, terms), vs, k = super().test_polynomial(N, *args), tuple(N.claim.free), Var("k", N.array.size)
        true = define("true polynomial", vs, *(-t for t in is_sum.terms[1:]))
        true.array = N.array
        flat = define("coefficients", [k], placed([k], [vs], true(*vs)))
        self.holds(N.test, [N.gap, *self.holds(is_sum, [N, self.in_pool(N.array, flat), flat, true])])
        return is_sum, terms

    def binary_digits(self, V, array, entry, digit, spelled, lowest, by, even):
        E, (card, n, k) = self.E, variables(card=self.cards, **array.axes)
        self.by_rule(rules.withinBy(V, [J], [V(J)], [E.bounds[V]], 0, 2**k.size - 1), by=[])
        bits, are_bits, spells = self.binary(V, k.size)
        filled = self.fills(array, dict(card=card, i=n, bit=k), bits(k, (card, n)))
        self.holds(is_bit(entry), [*filled, are_bits])
        self.holds(spelled, [digit, *filled, spells])
        [fine] = self.by_rule(
            rule := apart(Claim(t.at({J: (H, I)}) for t in lowest.terms), E.bounds_in(lowest.terms), [H], [I])
        )
        self.holds_in_E(
            *claims(rule.needs[:1]), [*by, E.units], [(E.equation, -ONE), *((claim, -t) for claim, t in even)]
        )
        self.holds(lowest, adding=[(fine, -tie(J, (H, I)).sum(H, I))])
