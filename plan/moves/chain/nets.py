# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Nets, their tables of sums and the power rule (spec/LONG.md, section 4)."""

from functools import cache, cached_property, partial
from itertools import pairwise
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.extension import H, I, WORD, Plain, Y, apart, claims, extWords, parities, view, wordBits
from plan.moves.roots import ROW, Layer, placed, total
from plan.moves.syntax import ONE, TWO, Claim, Leaf, Var, aff, constants, define, equal, product, tie, variables
from plan.moves.chain.third import (
    G,
    Z,
    Reasoning,
    alive,
    bits_view,
    cut_up,
    element,
    exp,
    inK,
    in_ring,
    ints,
    level,
    log,
    pair_bits,
    pick,
    relog,
    wires,
    word_bit,
    words_alike,
)
from plan.program import log2, round_up


def even(n):
    return round_up(n, 2) if n > 1 else 1


def points_of(weight):
    return [f for f in weight.fs if f.kind == "power" and f.args[1:]]


class RootPairs(SimpleNamespace):
    __hash__ = object.__hash__


class Nets(Reasoning):
    # Pairs of a binary root

    @cache
    def root_words(self, root):
        """A leaf of its words, and the claim in E that says so."""
        E, x = self.E, self.roots[root]
        z, (c, r) = define("words of a root", x.vs, x.W(x.vs[1::-1], ROW, 0)), variables(
            column=x.W.shape[0], row_of_root=64
        )
        [in_K] = E.infer(inK(x.W, x.word, c, r))
        return z, E.show(equal(x.words(*x.vs), view(z, WORD)(*x.vs)), [x.in_columns, in_K, self.word_alike(z.claim)])

    @cache
    def layer_words(self, x, root):
        """The same for a layer."""
        (lower, is_lower), E = (
            self.root_words(root) if x is self.roots[root].stream else self.layer_words(x.lower, root)
        ), self.E
        z = define("words of a layer", x.vs, *(placed(x.vs, own, lower(*at)) for own, at in x.parts))
        fine = [
            E.show(
                equal(x.words(*own), view(z, WORD)(*own)),
                [x.laid, is_lower, self.word_alike(self.show(equal(z(*own), lower(*at)), [z]))],
            )
            for own, at in x.parts
        ]
        adding = [(claim, -placed(x.vs, own, ONE)) for claim, (own, _) in zip(fine, x.parts)]
        around = [x.words(*x.vs), -view(z, WORD)(*x.vs)]
        for v, *at in zip(x.vs, *(own for own, _ in x.parts)):
            if len(runs := sorted({aff(a) for a in at}, key=lambda a: a.c)) > 1:
                digits = self.show(
                    equal(ONE, *(placed([v], [a], ONE) for a in runs)),
                    adding=[(self.in_ranges(v, [a.most + 1 - a.c for a in runs]), -ONE)],
                )
                adding += [(E.lift(digits), -t) for t in around]
                around = [t * placed([v], [a], ONE) for t in around for a in runs]
        return z, E.show(equal(x.words(*x.vs), view(z, WORD)(*x.vs)), adding=adding)

    @cache
    def pairs_of(self, root, buffer, t=None):
        """A piece's .words on (card, pair, half), their .bits, and claims that tie these to .flat, the layer of its words in a row. Terms on that wait in .terms."""
        E, [[_, S, A, *_], *_] = self.E, [cut for cut in root.message["cuts"] if root.pieces[cut[0]] is buffer]
        piece = (
            self.piece(t)
            if t
            else self.cut_piece(
                root, buffer, buffer, SimpleNamespace(j1=Var("no j1", 1), a=Var("column of a piece", A))
            )
        )
        (card, j1, a, _), (s, h, n, w) = piece.vs, variables(
            pair=S // 2,
            half_of_pair=2,
            pair_of_piece=piece.vs[1].size * A * S // 2,
            word_of_piece=piece.vs[1].size * A * S,
        )
        k = Var("word of a place", S)
        x = Layer(E, "words in a row", (card, w), piece, [((card, (j1, a, k)), (card, j1, a, k))])
        y, (z, is_z) = RootPairs(
            vs=(card, n, h), flat=x, piece=piece, root=root, buffer=buffer, terms=[]
        ), self.layer_words(piece, root)
        y.words = define("pairs", y.vs, (tie(n, (j1, a, s)) * z(card, j1, a, (s, h))).sum(j1, a, s))
        y.bits = self.bits_of_words(y.words)
        same = self.word_alike(self.show(equal(y.words(card, (j1, a, s), h), z(card, j1, a, (s, h))), [y.words]))
        fine = y.fine = E.show(
            equal(x.words(card, (j1, a, s, h)), view(y.words, WORD)(card, (j1, a, s), h)), [x.laid, is_z, same]
        )
        y.is_word = E.show(
            equal(x.words(card, (n, h)), view(y.words, WORD)(*y.vs)), adding=[(fine, -tie(n, (j1, a, s)).sum(j1, a, s))]
        )
        self.paired.append(y)

        # The root's own bits are the same.
        claim = equal(x.bits(card, (n, h), (H, I)), tie(H, 0) * y.bits(I, *y.vs))
        self.infer(rule := apart(claim, E.bounds_in(claim.terms), [H], [I]))
        E.show(*claims(rule.needs[:1]), [self.no_power, x.words, E.units, y.bits.word], [(y.is_word, -ONE)])
        y.same_bits = self.show(equal(x.bits(card, (n, h), I), y.bits(I, *y.vs)), adding=[(claim, -ONE, {H: 0})])
        y.piece_bits = self.show(
            equal(piece.bits(card, j1, a, (s, h), I), y.bits(I, card, (j1, a, s), h)),
            [x.bits],
            [(y.same_bits, -ONE, {n: (j1, a, s)})],
        )
        y.element = element(y.words)
        y.spelled = self.in_bits(y.words, y.vs[:2])
        y.bit_is = word_bit(y.bits, y.words, y.vs, I)
        return y

    @cached_property
    def paired(self):
        return []

    def weigh_pairs(self, y, word, weight):
        y.terms.append((word, weight))
        return total(weight * y.flat.words(y.vs[0], word))

    def on_bitfold(self, roots, masks, work):
        E = self.E
        for y in (y for y in self.paired if y.root in roots and y.terms):
            x, piece, both = (
                y.flat,
                y.piece,
                [[term for term in y.terms if bool(points_of(term[1])) == kind] for kind in (False, True)],
            )
            Ws = [
                (
                    E.define(
                        "weights in a row", x.vs, *(placed(x.vs, [x.vs[0], word], weight) for word, weight in terms)
                    ),
                    terms,
                    under,
                )
                for terms, under in zip(both, (self.under_eq, self.under_powers))
                if terms
            ]
            olds = E.trade(E.held(x.words), [total(W(*x.vs) * x.words(*x.vs)) for W, *_ in Ws], by=[W for W, *_ in Ws])
            for old, (W, terms, under) in zip(olds, Ws):
                W.terms, plain = terms, E.define("weights on columns", piece.vs, *x.below(W))
                E.trade([old], [total(plain(*piece.vs) * piece.words(*piece.vs))], by=[x.laid, plain])
                piece.terms.append(
                    SimpleNamespace(
                        at=piece.vs, weight=plain(*piece.vs), plain=plain, under=partial(under, y, W, plain)
                    )
                )
        return super().on_bitfold(roots, masks, work)

    @cache
    def folded_weights(self, y, W, *eqs):
        """The weights under eq on their lowest digits of 64. The verifier computes only these. Returns the leaf, and the claim with W."""
        (card, w), vs = y.flat.vs, [Var(f"digit {n}", 64) for n in range(len(eqs))]
        u, on = Var("column", w.size // 64 ** len(vs)), product(a(v) for a, v in zip(eqs, vs))
        terms = [tie((u, *vs), word) * on * weight for word, weight in W.terms]
        leaf = self.E.define(
            "folded weights", [card, u], *(t.sum(*(v for v in t.free if v not in (card, u))) for t in terms)
        )
        return leaf, self.E.show(equal(leaf(card, u), (on * W(card, (u, *vs))).sum(*vs)), [leaf, W], kind=Plain)

    def under_eq(self, y, W, plain, factor, place, lo, number, on_lo, on_k, r):
        """The claim that a term on folded weights is the sum of a block's weights under eq."""
        (card, j1, a, word), E = y.piece.vs, self.E
        m, k = (v for _, v in aff(number).ms) if len(aff(number).ms) > 1 else (0, number.alone)
        assert k.size == 64 and not aff(number).c
        whole = total(factor * on_lo(lo) * on_k(k) * plain(card, j1, place, number))
        if word.size == 64 and j1.size == 1 and lo.size >= 64 and a.size % 64 == 0:
            apart, high, low = self.parted(r[6 : 6 + log2(lo.size)], 6)
            (leaf, is_so), (i, j) = self.folded_weights(y, W, low, on_k), variables(
                high_digit=lo.size // 64, low_digit=64
            )
            at = place.sub({lo: aff((i, j))})
            column = at._replace(c=at.c // 64, ms=tuple((n // 64, v) for n, v in at.ms if v is not j))
            fine = total(factor * on_lo((i, j)) * on_k(k) * plain(card, j1, at, number))
            claim = E.show(
                equal(new := total(factor * high(i) * leaf(card, column)), fine), [is_so, plain, apart], kind=Plain
            )
            return E.show(equal(new, whole), adding=[(claim, -ONE)])
        leaf, is_so = self.folded_weights(y, W, on_k)
        column = word.size // 64 * (a.size * aff(j1) + place) + aff(m)
        return E.show(equal(total(factor * on_lo(lo) * leaf(card, column)), whole), [is_so, plain], kind=Plain)

    def under_powers(self, y, W, plain, factor, place, lo, number, on_lo, on_k, r):
        """The same for powers of points, which split by the place's digits. Returns one claim for each term."""
        (card, j1, a, _), E, news, by = y.piece.vs, self.E, [], [plain, W]
        for word, weight in W.terms:
            [f] = points_of(weight)
            i, s, h = (v for _, v in sorted(word.ms, key=lambda m: -m[0]))
            at, (exponent, *args), step = [x.alone for x in f.args[1:]], f.args, {v: n for n, v in f.args[0].ms}[i]
            high = exponent.sub({i: place.sub({lo: aff(0)}), h: aff(0)})
            parts = (
                factor * f.leaf.power(high, *args),
                on_lo(lo) * f.leaf.power(step * aff(lo), *args),
                on_k((s, h)) * weight._replace(fs=tuple(g for g in weight.fs if g is not f)) * f.leaf.power(h, *args),
            )
            by += (
                leaves := [E.define("powers under eq", at, x.sum(*(v for v in x.free if v not in at))) for x in parts]
            )
            news.append(total(product(x(*at) for x in leaves)))
        value = E.define("value of powers", [], *news)
        return E.show(
            equal(
                value(),
                total(factor * on_lo(lo) * on_k(number.alone or number.ms[-1][1]) * plain(card, j1, place, number)),
            ),
            [value, *by],
        )

    @cached_property
    def no_power(self):
        """No rewrite drops y^0, but every element is a sum of powers of y."""
        one = self.E.define("one", [], ONE)
        return self.E.show(
            equal(Y.power(0), ONE), self.E.infer(extWords(one.of, H, [])), [(one.claim, Y.power(0)), (one.claim, -ONE)]
        )

    def word_alike(self, claim):
        return self.E.infer(words_alike(claim))[0]

    @cache
    def bits_of_words(self, a):
        """On (bit, the leaf's indices). Its .word is a claim in E."""
        vs = [Var(f"index {n}", size) for n, size in enumerate(a.shape)]
        b = self.ghost(Leaf(f"bits of {a}", (64, *a.shape), a.shown), None, [a])
        b.move = "ghost", ("is", b, "bits", a, a.tops)
        b.bits, b.word = self.E.infer(wordBits(b, a, I, vs))
        [self.spans[b]] = self.infer(rules.bitWithin(b, [I, *vs]))
        return b

    @cached_property
    def units_of_G(self):
        b = Var("bit_of_pair", 128)
        return self.in_G("units", [b], TWO.power(b), -tie(b, 127) * TWO.power(127))

    def in_bits(self, a, vs):
        h = Var("half_of_pair", 2)
        claim = in_ring(G, [element(a)(*vs), -(self.units_of_G((h, I)) * bits_view(a)(I, *vs, h)).sum(h, I)])
        return self.show(claim, [self.units_of_G], [(pair_bits(a, vs, h, I), -ONE)])

    def spelled_in_G(self, x, vs):
        """The bits of a leaf of G. Their .spelled is the claim that they spell it."""
        b, h = self.bits_of_words(x.of), Var("half_of_pair", 2)
        claim = in_ring(G, [x(*vs), -(self.units_of_G((h, I)) * ints(b)(I, *vs, h)).sum(h, I)])
        b.of_G = x
        b.spelled = self.show(claim, [self.in_bits(x.of, vs), word_bit(b, x.of, [*vs, h], I)])
        return b

    # Nets

    def on_net(self, net, shifts):
        assert not net.slots, "the kernel's schedule has no lines"
        x = net.moves = SimpleNamespace(place=self.S.vs[3], rows=net.rows, lines=net.rows * (net.q - 1))
        x.t, x.i, x.b, x.row, x.j, x.line = variables(
            trial=net.trials, item_of_trial=net.items, bucket=net.q, row_of_net=net.rows, j=net.q - 1, line=x.lines
        )
        t, i, b, p, (d, other, r, k) = (
            x.t,
            x.i,
            x.b,
            x.place,
            variables(
                any_line=t.size * x.lines if (t := x.t) else 0,
                other_bucket=net.q,
                any_row=t.size * net.rows,
                other_j=net.q - 1,
            ),
        )
        W = x.W = self.made("wires", (d.size, b.size), self.strings(shifts), ("wires", r.size, b.size))
        flips = x.flips = self.made(
            "picks", (b.size, t.size, i.size), self.strings(net.picks), ("bits", [b.top, t.top, i.top])
        )
        once, _, self.spans[W] = self.infer(rules.hot(W, d, b, other))
        self.spans[flips] = rules.within(flips, 0, 1)
        [flips.bits] = self.infer(rules.withinBits(flips, [b, t, i]))
        x.sig = define("sig", [t, i, p], (W(x.lines * t + p, b) * flips(b, t, i)).sum(b), self.unseen)
        self.bits_by(x.sig, [x.sig, once, flips.bits])
        x.other_j, [x.once] = k, self.infer(wires(W, r.size, r, x.j, k, b))
        x.col = Var("column of a tree", t.size * b.size)
        x.picked = define("picked", [x.col, i], (tie(x.col, (t, b)) * flips(b, t, i)).sum(t, b))
        self.bits_by(x.picked, [x.picked, flips.bits])

    def place_weights(self, sums, on_item):
        """The weights of the places in the sum of on_item x sig, with the leaves to unfold."""
        x = sums.net.moves
        on_bucket = define("on buckets", [x.t, x.b], (on_item * x.flips(x.b, x.t, x.i)).sum(x.i))
        if self.taped:
            on_line = self.feeds(
                sums.on_place.buffer,
                define("on lines", [x.line], (on_bucket(x.t, x.b) * x.W(x.lines * x.t + x.line, x.b)).sum(x.t, x.b)),
            )
            return define("on places", [x.place], on_line(x.place)), on_line, on_bucket
        return (
            define("on places", [x.place], (on_bucket(x.t, x.b) * x.W(x.lines * x.t + x.place, x.b)).sum(x.t, x.b)),
            on_bucket,
        )

    # Tables of sums

    def sums_table(self, S):
        """Its .bits and .numbers on (card, unit, k, page, item), over all lots."""
        t, (card, unit, page, *_), lots = S.table.handle, self.S.vs, self.chain.lots
        x = S.moves = SimpleNamespace(pairs=self.pairs_of(t.words.root, t.words.planes.buffer, t))
        k, item, b, h, r = variables(
            k=S.shapes[0]["k"],
            item=S.net.trials * S.net.items,
            bit_of_pair=128,
            half_of_pair=2,
            row_of_sums=t.shape[0] * t.shape[1],
        )
        x.k, x.item, x.b, x.r, x.vs, PB = k, item, b, r, (card, unit, k, page, item), x.pairs.bits
        x.row = lambda lot, pg: S.firsts[lot.number] + aff((unit, k, pg))
        x.pair = lambda row, i: item.size * aff(row) + aff(i)
        x.in_lots = [(lot, pg := Var("page of a lot", lot.pages), tie(page, lot.first + pg)) for lot in lots]
        x.bits = define(
            "bits of sums",
            [*x.vs, b],
            *(
                (at * tie(b, (h, I)) * PB(I, card, x.pair(x.row(lot, pg), item), h)).sum(h, I, pg)
                for lot, pg, at in x.in_lots
            ),
        )
        self.bits_by(x.bits, [x.bits, PB.bits])
        x.numbers = define("sums", x.vs, *(terms := [2**n * x.bits(*x.vs, n) for n in range(S.bits)]))
        [self.spans[x.numbers]] = self.infer(
            rules.withinBy(x.numbers, x.vs, terms, [self.spans[x.bits]], 0, 2**S.bits - 1)
        )
        x.laid = define(
            "sums as laid", [card, r, item], *(2**n * PB(n % 64, card, x.pair(r, item), n // 64) for n in range(S.bits))
        )
        x.is_laid = self.show(
            equal(x.numbers(*x.vs), *((at * x.laid(card, x.row(lot, pg), item)).sum(pg) for lot, pg, at in x.in_lots)),
            [x.numbers, x.bits, x.laid],
        )
        return x

    def join_net_sums(self, S, s, claim, on_items, coins, on_rows, taken):
        """The claim's last term is on the sums. Returns its first in the equation."""
        x, t, net = S.moves, S.table.handle, S.net.moves
        (card, unit, k, page, item), v = x.vs, self.axes(t)
        first, old = self.join(claim, self.array(on_items[0]), self.array(on_items[1], item=(net.t, net.i)), *coins)
        on_item = self.array(on_items[0]) * self.array(on_items[1], item=item)
        weights = define(
            "weights on rows",
            [card, x.r],
            *(
                (-tie(x.r, x.row(lot, pg)) * on_rows.at({page: lot.first + pg})).sum(unit, k, pg)
                for lot, pg, _ in x.in_lots
            ),
        )
        part = self.summand(
            s,
            {"card": card, "j1": v.j1, "a": v.a},
            [weights(card, (v.j1, v.a))],
            [(on_item * x.laid(card, (v.j1, v.a), item)).sum(item)],
            old=[old],
            by=[x.is_laid, weights],
        )
        yield s
        i, quarter, half = variables(number_of_place=S.wide, quarter=4, half=2)
        T, news, by = self.reference(t), [], [x.laid]
        for first_quarter, quarters, lanes in (0, S.bits // 32, 32), (S.bits // 32, 1, S.bits % 32):
            if lanes:
                on_quarter, on_lane = constants(
                    *(2 ** (32 * n) * (first_quarter <= n < first_quarter + quarters) for n in range(4))
                ), constants(*(2**n * (n < lanes) for n in range(32)))
                on_row = define(
                    "on rows",
                    [v.j2, v.row],
                    (
                        tie(v.row, (i, quarter)) * part.coefs[0] * on_item.at({item: (v.j2, i)}) * on_quarter(quarter)
                    ).sum(i, quarter),
                )
                theta = part.eq(card).at({card: (v.side, v.c)}) * part.eq(v.j1) * on_row(v.j2, v.row)
                news.append((theta, part.eq(v.a), on_lane(v.lane)))
                by += on_row, on_quarter, on_lane
        h = Var("half_of_pair", 2)
        laid = self.show(
            equal(
                T(v.digits, v.c, (i, h, half), v.lane),
                x.pairs.bits((half, v.lane), (v.side, v.c), x.pair((v.j1, v.a), (v.j2, i)), h),
            ),
            [T, self.hashed_bits(t), x.pairs.piece_bits],
        )
        x.in_table = laid
        terms = [(product(w) * T(v.digits, v.c, v.row, v.lane)).sum(*v.digits, v.c, v.row, v.lane) for w in news]
        self.trade(
            part.terms,
            terms,
            by=[
                *by,
                *(
                    self.show(Claim(u.at({h: a, half: b}) for u in laid.terms), adding=[(laid, -ONE, {h: a, half: b})])
                    for a in range(2)
                    for b in range(2)
                ),
            ],
        )
        for own, weights, term in zip(taken, news, terms, strict=True):
            self.claim(t, own, *weights, [term], [])
        return first

    # Trees

    def is_one(self, claim, Y, args):
        """Returns that its logarithm is 0, and that it isn't 0."""
        return self.infer(relog(True, [], Y, args, [], [], []), by=[claim])

    def grow(self, pre, col, leaves):
        """All levels over these leaves, which lie on (pre, row, col)."""
        from plan.chain.net import levels_of

        sizes = levels_of(leaves.shape[len(pre)])
        levels = [SimpleNamespace(N=leaves, rows=sizes[0], row=Var("row", sizes[0]), col=col)]
        for n in sizes[1:]:
            low, j = levels[-1], Var("row", n)
            u = Var("row below", low.rows // 2)
            both = low.N(*pre, 2 * u, col) * low.N(*pre, 1 + 2 * u, col)
            N = self.in_G(
                "node",
                [*pre, j, col],
                *([(tie(j, u) * both).sum(u), tie(j, u.size)] if n > u.size else [both.at({u: j})]),
            )
            levels.append(high := SimpleNamespace(N=N, rows=n, row=j, col=col, u=u))
            high.product = self.show(in_ring(G, [N(*pre, u, col), -both]), [N])
            if n > u.size:
                high.pad = self.show(in_ring(G, [N(*pre, u.size, col), -ONE]), [N])
        return levels

    def go_down(self, levels, pre, under, lives):
        """From the claim that the roots aren't 0 under these bits. Returns the same for the leaves, and that the logarithms add up."""
        top, col, front, bounds, sums = (
            levels[-1],
            levels[0].col,
            parities(product(under)),
            [self.spans[t.leaves[0]] for t in under],
            [],
        )
        for low, high in reversed(list(pairwise(levels))):
            rule = level(False, under, high.N, low.N, pre, high.u, low.row, [col], bounds)
            self.show(rule.needs[1], adding=[(lives, -ONE, {high.row: high.u})])
            lives, step = self.infer(rule)
            if high.rows > high.u.size:
                whole, (nothing, _) = (front * log(high.N)(*pre, high.row, col)).sum(high.row), self.is_one(
                    high.pad, high.N, [*pre, high.u.size, col]
                )
                step = self.shown_by(
                    in_ring(Z, [whole, step.terms[1]]),
                    lambda work: cut_up(work, work.cells[0], high.row, [high.u.size, 1]),
                    [nothing],
                    [(step, -ONE)],
                )
            sums.append(step)
        return lives, self.show(
            in_ring(Z, [front * log(top.N)(*pre, 0, col), sums[-1].terms[1]]), adding=[(step, -ONE) for step in sums]
        )

    def trees(self, S, W, base):
        """For values W on (card, unit, page, place), and bases with the logarithms base(k), a term in Z. Leaves .padded, which is W or 1.
        It isn't 0 under the bits .under, by .lives, and .logs is a claim in Z on its logarithms."""
        x, net, q = S.moves, S.net.moves, S.net.q
        (card, unit, k, page, item), (t, i, b, p, row, j, col, s), pre = (
            x.vs,
            (net.t, net.i, net.b, net.place, net.row, net.j, net.col, net.line),
            (x.vs[0], x.vs[1], x.vs[3]),
        )
        x.W, P = W, self.in_G("values", [*pre, s], ONE, (tie(s, p) * W(*pre, p)).sum(p), -tie(s, p).sum(p))
        x.padded, r, wire = P, Var("row", even(row.size)), net.W((t, row, j), b)
        at = tie(col, (t, b)) * tie(r, row) * parities(wire)
        leaves = self.in_G(
            "leaves", [*pre, r, col], ONE, (at * P(*pre, (row, j))).sum(t, b, row, j), -at.sum(t, b, row, j)
        )
        x.first = first = self.grow(pre, col, leaves)
        x.leaves = [leaves, P]

        top, n, last_row = first[-1].N, Var("bit of a sum", S.bits), Var("row", even(q + k.size * S.bits))
        x.n, x.at_bit, chosen, bit = n, q + aff((k, n)), net.picked((t, b), i), x.bits(*x.vs, n)
        x.inverses = exp("inverses", [k, n], -TWO.power(n) * base)
        on_bucket, on_bit = tie(item, (t, i)) * tie(last_row, b) * parities(chosen), tie(last_row, x.at_bit) * parities(
            bit
        )
        N = self.in_G(
            "leaves",
            [*pre, last_row, item],
            ONE,
            (on_bucket * top(*pre, 0, (t, b))).sum(t, i, b),
            -on_bucket.sum(t, i, b),
            (on_bit * x.inverses(k, n)).sum(k, n),
            -on_bit.sum(k, n),
        )
        x.last = last = self.grow(pre, item, N)

        # Every root is 1.
        root = last[-1]
        x.roots = {lot: in_ring(G, [root.N(card, unit, lot.first + pg, 0, item), -ONE]) for lot, pg, _ in x.in_lots}
        whole = self.by_cases(
            in_ring(G, [root.N(*pre, 0, item), -ONE]), page, [(pg, x.roots[lot], {}) for lot, pg, _ in x.in_lots]
        )
        no_log, lives = self.is_one(whole, root.N, [*pre, root.row, item])
        lives, below = self.go_down(last, pre, [], lives)
        by_bucket = pick(False, [], N, [*pre, b, (t, i)], [], chosen, top, [*pre, 0, (t, b)], [self.spans[net.picked]])
        by_bit = pick(False, [], N, [*pre, x.at_bit, item], [], bit, x.inverses, [k, n], [self.spans[x.bits]])
        (x.picked, _), (x.spelled, _) = (
            [self.show(rule.needs[0], [N]), self.show(rule.needs[1], adding=[(lives, -ONE, values)])]
            for rule, values in ((by_bucket, {last_row: b, item: (t, i)}), (by_bit, {last_row: x.at_bit}))
        )
        (lives, of_buckets), (_, of_bits) = self.infer(by_bucket), self.infer(by_bit)
        sizes, pads = [q, k.size * n.size, 1][: 2 + (last_row.size > q + k.size * n.size)], []
        if sizes[2:]:
            x.pad = self.show(in_ring(G, [N(*pre, last_row.top, item), -ONE]), [N])
            pads = self.is_one(x.pad, N, [*pre, last_row.top, item])[:1]
        spelled = self.show(
            in_ring(Z, [(TWO.power(n) * ints(x.bits)(*x.vs, n)).sum(n), -ints(x.numbers)(*x.vs)]),
            [self.lifted_to(Z, x.numbers.claim)],
            expand=n.size,
        )
        numbers = -(base * ints(x.numbers)(card, unit, k, page, (t, i))).sum(k)
        all_rows = log(N)(*pre, last_row, (t, i)).sum(last_row)
        rows = self.shown_by(
            in_ring(Z, [all_rows, -(parities(chosen) * log(top)(*pre, 0, (t, b))).sum(b), -numbers]),
            lambda work: cut_up(work, work.cells[0], last_row, sizes),
            [of_buckets, of_bits, *pads, log(x.inverses)],
            [(spelled, base.sum(k), {item: (t, i)})],
        )

        under = net.picked(col, i)
        lives = self.show(
            alive([under], top, [*pre, first[-1].row, col]), adding=[(lives, -tie(col, (t, b)).sum(t, b))]
        )
        lives, in_buckets = self.go_down(first, pre, [under], lives)
        rule = pick(
            False,
            [chosen],
            leaves,
            [*pre, row, (t, b)],
            [j, net.other_j],
            wire,
            P,
            [*pre, (row, j)],
            [self.spans[net.picked], self.spans[net.W]],
        )
        self.show(rule.needs[0], adding=[(net.once, -ONE, {net.once.free[0]: (t, row)})])
        x.leaf = self.show(rule.needs[1], [leaves])
        self.show(rule.needs[2], adding=[(lives, -ONE, {r: row, col: (t, b)})])
        (lives, of_wires), wire = self.infer(rule), net.W(net.lines * t + s, b)
        x.under = [chosen, wire.at({s: p})]
        lives = self.show(alive([chosen, wire], P, [*pre, s]), adding=[(lives, -tie(s, (row, j)).sum(row, j))])
        x.lives = self.show(alive(x.under, P, [*pre, p]), adding=[(lives, -ONE, {s: p})])
        on_rows, on_lines = (parities(chosen) * log(leaves)(*pre, r, (t, b))).sum(r), (
            parities(chosen * wire) * log(P)(*pre, s)
        ).sum(s)
        by = [of_wires]
        if r.size > row.size:
            x.pad_row = self.show(in_ring(G, [leaves(*pre, row.size, col), -ONE]), [leaves])
            by += self.is_one(x.pad_row, leaves, [*pre, row.size, col])[:1]
        wired = self.shown_by(
            in_ring(Z, [on_rows, -on_lines]), lambda work: cut_up(work, work.cells[0], r, [row.size, 1][: len(by)]), by
        )
        if s.size > p.size:
            beyond = p.size + Var("line beyond", s.size - p.size)
            nothing, _ = self.is_one(self.show(in_ring(G, [P(*pre, beyond), -ONE]), [P]), P, [*pre, beyond])
            on_places = (parities(product(x.under)) * log(P)(*pre, p)).sum(p)
            short = self.shown_by(
                in_ring(Z, [on_lines, -on_places]),
                lambda work: cut_up(work, work.cells[0], s, [p.size, s.size - p.size]),
                [nothing],
            )
            wired = self.show(in_ring(Z, [on_rows, -on_places]), adding=[(wired, -ONE), (short, -ONE)])
        x.is_W = self.show(in_ring(G, [P(*pre, p), -W(*pre, p)]), [P])
        x.down = SimpleNamespace(
            whole=whole, below=below, rows=rows, in_buckets=in_buckets, wired=wired, sizes=sizes, base=base, pre=pre
        )
        logs = in_ring(Z, [(ints(net.sig)(t, i, p) * log(P)(*pre, p)).sum(p), numbers])
        x.logs = self.show(
            logs,
            [self.lifted_to(Z, net.sig.claim), self.lifted_to(Z, net.picked.claim)],
            [
                (no_log, -ONE, {item: (t, i), root.row: 0}),
                (below, ONE, {item: (t, i)}),
                (rows, ONE),
                (in_buckets, ONE.sum(b), {col: (t, b)}),
                (wired, ONE.sum(b)),
            ],
        )

    def descend(self, levels, pre, vs, on_page, on_col, old):
        """Moves a term from the roots to the leaves. Returns it, its weights, and the last sum-check's part."""
        G_, (card, unit, page), col, on_row = self.G, vs, levels[0].col, lambda row: ONE
        for low, high in reversed(list(pairwise(levels))):
            s, j = (yield "tree_level", self.planned_G)["s"], high.u
            if j.size < high.rows:
                old, pad = G_.cut(old, high.row, [j.size, 1])
                G_.leaving([pad], [], by=[high.pad])
            part = G_.summand(
                s,
                {"row": j, "col": col, "page": page, "unit": unit, "card": card},
                [*on_page, on_row(j), on_col],
                [low.N(*pre, 2 * j + k, col) for k in range(2)],
                old=[old],
                by=[high.product],
            )
            yield s
            on_row = self.in_G(
                "on rows", [low.row], *((tie(low.row, 2 * j + k) * part.eq(j) * part.coefs[k]).sum(j) for k in range(2))
            )
            on_page, on_col = [part.eq(v) for v in vs], part.eq(col)
            [old] = G_.trade(
                part.terms,
                [(product(on_page) * on_row(low.row) * on_col * low.N(*pre, low.row, col)).sum(*vs, low.row, col)],
                by=[on_row],
            )
        return old, on_page, on_row, on_col, part

    def on_power_rule(self, S, lot, coins):
        """Leaves a term on bits, and one on values for each part."""
        G_, x, net = self.G, S.moves, S.net.moves
        (card, unit, k, _, item), (_, pg, _), (t, i, b, p) = (
            x.vs,
            x.in_lots[lot.number],
            (net.t, net.i, net.b, net.place),
        )
        vs, pre = (card, unit, pg), (card, unit, lot.first + pg)
        *on_page, on_col = weights = [G_.coins(a, v) for a, v in zip(coins, (*vs, item))]
        old, on_page, on_row, on_col, part = yield from self.descend(
            x.last, pre, vs, on_page, on_col, G_.join(x.roots[lot], *weights)[0]
        )

        col, used = x.first[0].col, b.size + k.size * x.n.size
        old = G_.cut(old, row := x.last[0].row, [b.size, k.size * x.n.size, 1][: 2 + (row.size > used)])
        on_bit = self.in_G(
            "on bits", [k, x.b], *((tie(x.b, x.n) * on_row(x.at_bit) * u).sum(x.n) for u in (x.inverses(k, x.n), -ONE))
        )
        on_bucket = self.in_G(
            "on buckets",
            [col],
            (tie(col, (t, b)) * on_col.at({item: (t, i)}) * ints(net.flips)(b, t, i) * on_row(b)).sum(t, b, i),
        )
        picked = self.lifted_to(G, net.picked.claim)
        fold = (product(on_page) * on_col * ints(x.bits)(card, unit, k, lot.first + pg, item, x.b)).sum(*vs, item)
        values = product(on_page) * on_bucket(col)
        on_bits, old, _ = G_.leaving(
            old,
            [
                (on_bit(k, x.b) * fold).sum(k, x.b),
                (values * x.first[-1].N(*pre, 0, col)).sum(*vs, col),
                -values.sum(*vs, col),
            ],
            by=[on_bit, on_bucket, picked, x.picked, x.spelled, *[getattr(x, "pad", None)] * (row.size > used)],
        )
        self.bit_terms.append(
            SimpleNamespace(
                S=S,
                lot=lot,
                term=on_bits,
                weights=on_bit(k, x.b),
                fold=fold,
                on_page=on_page,
                on_col=on_col,
                point=part.coins(item),
                vs=vs,
            )
        )

        for (first, count), old in zip(
            lot.parts, G_.cut(old, unit, [n for _, n in lot.parts]) if lot.parts[1:] else [old]
        ):
            u = Var("unit of a part", count)
            vs, pre = (card, u, pg), (card, first + u, lot.first + pg)
            old, own, on_row, on_col, _ = yield from self.descend(
                x.first, pre, vs, [w.at({unit: first + u}) for w in on_page], on_bucket(col), old
            )
            s, r, on_row = net.line, x.first[0].row, on_row
            by_row = self.in_G("by row", [s], (tie(s, (net.row, net.j)) * on_row(net.row)).sum(net.row, net.j))
            on_line = self.in_G(
                "on lines", [s], (by_row(s) * on_col.at({col: (t, b)}) * ints(net.W)(net.lines * t + s, b)).sum(t, b)
            )
            on_place = self.in_G("on places", [p], on_line(p))
            old, *pad = G_.cut(old, r, [net.rows, 1]) if r.size > net.rows else [old]
            if pad:
                G_.leaving(pad, [], by=[x.pad_row])
            lines = product(own) * on_line(s)
            [term, other] = G_.leaving(
                [old], [(lines * x.padded(*pre, s)).sum(*vs, s), -lines.sum(*vs, s)], by=[x.leaf, on_line, by_row]
            )
            values = product(own) * on_place(p)
            [term, _] = G_.trade(
                [term, other], [(values * x.W(*pre, p)).sum(*vs, p), -values.sum(*vs, p)], by=[x.padded, on_place]
            )
            self.value_terms.append(
                SimpleNamespace(
                    S=S, lot=lot, part=(first, count), vs=vs, pre=pre, on_page=own, on_place=on_place, term=term
                )
            )
