# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The honest prover's tables of sums, trees, states and ends."""

from functools import cache, cached_property
from itertools import pairwise

from plan.moves import rules
from plan.moves.algebra import Work
from plan.moves.extension import I, WORD, X, Y, apart, claims, over, reads, view
from plan.moves.honest import fresh, part_of, placed
from plan.moves.plans import How
from plan.moves.roots import ROW, placed as placed_on
from plan.moves.rules import is_bit
from plan.moves.chain.switch import GROUP, RUN, TAIL
from plan.moves.syntax import ONE, Leaf, List, Reason, Var, aff, define, equal, in_field, product, tie, variables
from plan.moves.chain.third import (
    G,
    Z,
    alike,
    alikeWords,
    alive,
    cut_up,
    element,
    in_ring,
    ints,
    level,
    lift,
    log,
    pick,
    relog,
    unlog,
    words_alike,
)


class HonestChain:
    def held_by(self, claim, prepare, by=(), adding=()):
        """Like holds, after steps of one's own."""

        @cache
        def find():
            with in_field(claim.field):
                prepare(work := Work(claim.terms, by))
                work.finish(adding)
            return Reason(list(work.used), [claim], None, work.steps, self.where)

        self.truths.setdefault(claim, find)
        return claim

    def makes_in_G(self, x, vs, *terms):
        self.hows[x.of] = lambda: How(("ghost", "sumG", List(vs), List(terms)), reads(terms))
        return self.by_rule(
            rules.Rule(
                ("third", False, ("sumIs", x.of, List(vs), List(terms), 0)),
                [],
                [in_ring(G, [x(*vs), *(-t for t in terms)])],
            )
        )[0]

    def truly_lifted(self, ring, claim):
        return self.by_rule(lift(ring, claim, [self.spans[x] for x in claim.leaves]))[0]

    # Pairs of roots

    @cache
    def root_words(self, root):
        (z, is_z), x = super().root_words(root), self.roots[root]
        made = self.makes(z, x.vs, x.encodings[0].terms[1].leaves[0].of(x.vs[1::-1], ROW))
        self.holds_in_E(is_z, [x.in_columns, x.encodings[0], *claims(self.by_rule(words_alike(*made)))])
        return z, is_z

    def other_pieces(self, root, tables):
        taken = {t.words.planes.buffer for t in tables}
        for buffer in dict.fromkeys(
            root.pieces[cut[0]]
            for cut in root.message["cuts"]
            if root.pieces[cut[0]] not in taken and hasattr(self.F, "chain")
        ):
            y = self.pairs_of(root, buffer)
            row = self.row_of(y)
            yield buffer, y.piece, view(row, WORD)(y.vs[0], y.piece.vs[1:]), row.made

    def row_of(self, y):
        """A piece may get its entries later."""
        if not hasattr(y, "row"):
            y.row, y.more = Leaf("words in a row", y.flat.words.shape), {}
            y.row.made = cache(
                lambda: self.makes_words(
                    y.row,
                    y.flat.vs,
                    *(placed_on(y.flat.vs, [card, word], value) for card, word, value in y.more.values()),
                )
            )
            self.hows[y.row] = lambda: y.row.made() and self.hows[y.row]()
        return y.row

    def lay_pairs(self, y, key, card, pair, a, args):
        """The pair with this number is the entry of a."""
        self.row_of(y)
        y.more[key] = card, 2 * aff(pair) + y.vs[2], view(a, WORD)(*args, y.vs[2])
        self.laid_in[key] = y

    @cached_property
    def laid_in(self):
        return {}

    @cache
    def same_element(self, key):
        """Returns the claims on the words, in E, and on the element."""
        y = self.laid_in[key]
        (card, word, value), (_, n, h) = y.more[key], y.vs
        claim, [f] = equal(y.flat.words(card, word), value), value.fs

        @cache
        def find():
            *by, made = self.contents(y.root)[1][y.buffer]
            [rule] = self.E.proof(claim, [y.flat.laid, *by, made()])()
            return Reason(rule.needs, rule.gives, rule.words, None, self.where)

        self.truths[over(claim)] = find
        pair = word._replace(c=word.c // 2, ms=tuple((m // 2, v) for m, v in word.ms if v is not h))
        rule = alikeWords(y.words, f.leaf.of, [card, pair], f.args[:-1], h)
        words = self.holds_in_E(*claims(rule.needs), [], [(y.is_word, ONE, {y.vs[0]: card, n: pair}), (claim, -ONE)])
        return words, *self.by_rule(rule)

    def true_pool(self, card, j):
        """Its .words lie under the root, and .is_words is the claim in G that it is their elements."""
        pool, [i] = self.pool_of_G, self.pool_of_G.claim.free
        pool.words = Leaf("pool", (i.size, 2))
        self.lay_pairs(pool.pairs, pool, card, j, pool.words, [(card, j)])
        [pool.is_words] = self.holds(in_ring(G, [pool(i), -element(pool.words)(i)]), [pool, self.same_element(pool)[1]])

    # Labels

    def tails_on_tables(self):
        super().tails_on_tables()
        vs, cell, later = self.S.vs, self.cell, []
        for x in reversed(self.pushes):
            self.truths[x.is_on] = self.reverse[x.is_on]
            later = self.holds(equal(x.onward(*vs), ONE), [x.onward, x.is_on, *later])
            own = x.N(*vs, *x.cy)
            terms = [
                (product(map(tie, x.cy, at := x.at(n, label))) * x.N(*vs, *at)).sum(*v) for n, v, label in x.tables
            ]
            x.only_on = self.truly_lifted(G, *self.holds(equal(own, *terms), [x.on, x.never, x.once], [(x.is_on, own)]))
        row, later = later, []
        for ok in reversed(self.ok[:-1]):
            later = self.holds(equal(ok(*cell), ONE), [ok, *row, *later])

    # Tables of sums

    def true_sums_of(self, S, cells, claim, joined=None):
        x, net, t = S.moves, S.net.moves, S.table.handle
        (card, unit, k, page, item), n, v, T = x.vs, Var("bit of a sum", S.bits), self.axes(t), self.reference(t)
        vs = card, unit, k, page, net.t, net.i
        true = define(
            "true sums",
            vs,
            term := (net.sig(net.t, net.i, net.place) * cells(card, unit, k, page, net.place)).sum(net.place),
        )
        self.by_rule(rules.withinBy(true, vs, [term], [self.spans[net.sig], self.spans[cells]], 0, 2**S.bits - 1))
        bits, are_bits, _ = self.binary(true, S.bits)
        made = self.makes(
            x.bits, [*x.vs, x.b], (tie(item, (net.t, net.i)) * tie(x.b, n) * bits(n, *vs)).sum(net.t, net.i, n)
        )
        self.holds(x.bits.bits, [*made, are_bits])
        [spelled] = rules.spell(bits, true, own := fresh(*true.shape), S.bits).gives
        self.holds(claim, [x.numbers, *made], [(true.claim, ONE, {}), (spelled, -ONE, dict(zip(own, vs)))])
        if joined:
            self.holds(
                joined,
                adding=[
                    (self.S.U_is, -net.sig(net.t, net.i, net.place).sum(net.place), {}),
                    (claim, -self.S.on_rows(card, unit, k, page).sum(card, unit, k, page), {}),
                ],
            )

        i, quarter = variables(number_of_place=S.wide, quarter=4)
        ws = fresh(*T.shape)
        laid = self.makes(
            T,
            ws,
            *(
                term
                for lot, pg, _ in x.in_lots
                for term in placed(
                    ws,
                    [v.digits, v.c, (i, quarter), v.lane],
                    (
                        tie((v.j1, v.a), x.row(lot, pg))
                        * x.bits((v.side, v.c), unit, k, lot.first + pg, (v.j2, i), (quarter, v.lane))
                    ).sum(unit, k, pg),
                )
            ),
        )
        self.holds(is_bit(T(*v.all)), [*laid, x.bits.bits])
        y, root, half = x.pairs, t.words.root, x.in_table.free[-2]
        rule = apart(x.in_table, self.E.bounds_in(x.in_table.terms), [], [half, v.lane])
        self.by_rule(rules.bitWithin(T, v.all))
        (f,), (g,) = (term.fs for term in x.in_table.terms)
        word = {y.vs[0]: g.args[1], y.vs[1]: g.args[2], y.vs[2]: g.args[3]}
        h = g.args[3].alone
        value = (X.power((half, v.lane)) * view(T)(*f.args)).sum(half, v.lane)
        piece = self.holds_in_E(
            equal(y.flat.words(g.args[1], 2 * g.args[2] + h), value), [y.flat.laid, *self.contents(root)[1][t]]
        )
        self.holds_in_E(*claims(rule.needs[:1]), [y.bits.word], [(piece, Y.power(0)), (y.is_word, -Y.power(0), word)])
        self.by_rule(rule)
        cover = self.in_ranges(page, [lot.pages for lot in self.chain.lots])
        to_bits = self.holds(
            equal(
                y.bits((half, v.lane), (v.side, v.c), x.pair((v.j1, v.a), (v.j2, i)), h),
                *(-term.at(dict(zip(ws, f.args))) for term in laid[0].terms[1:]),
            ),
            laid,
            [(x.in_table, ONE)],
        )
        c2, r2, i2, l2 = card, x.r, item, I
        flat = equal(
            y.bits(l2, c2, x.pair(r2, i2), h),
            *(
                (tie(r2, x.row(lot, pg)) * x.bits(c2, unit, k, lot.first + pg, i2, (h, l2))).sum(unit, k, pg)
                for lot, pg, _ in x.in_lots
            ),
        )
        parts = {c2: (v.side, v.c), r2: (v.j1, v.a), i2: (v.j2, i), l2: (half, v.lane)}
        self.holds(
            flat, adding=[(*to_bits, -product(tie(*pair) for pair in parts.items()).sum(*sum(parts.values(), ())), {})]
        )
        self.holds(x.bits.claim, [flat], [(cover, -x.bits(*x.vs, x.b), {})])

    # Trees

    def all_rows(self, low, pre, cases):
        return self.by_cases(alive([], low.N, [*pre, low.row, low.col]), low.row, cases, how=self.held_by)

    def go_up(self, levels, pre, lives):
        """Returns that the roots aren't 0, and that the logarithms add up."""
        sums = []
        for low, high in pairwise(levels):
            rule = level(True, [], high.N, low.N, pre, high.u, low.row, [low.col], [])
            assert rule.needs[1] == lives
            lives, step = self.by_rule(rule)
            if high.rows > high.u.size:
                nothing, one = self.is_one(high.pad, high.N, [*pre, high.u.size, low.col])
                whole = log(high.N)(*pre, high.row, low.col).sum(high.row)
                step = self.held_by(
                    in_ring(Z, [whole, step.terms[1]]),
                    lambda work, high=high: cut_up(work, work.cells[0], high.row, [high.u.size, 1]),
                    [nothing],
                    [(step, -ONE)],
                )
                lives = self.all_rows(high, pre, [(high.u, lives, {}), (None, one, {})])
            else:
                [lives] = self.holds(
                    alive([], high.N, [*pre, high.row, low.col]), adding=[(lives, -ONE, {high.u: high.row})]
                )
            sums.append(step)
        return lives, *self.holds(
            in_ring(Z, [log(levels[-1].N)(*pre, 0, low.col), sums[0].terms[1]]),
            adding=[(step, -ONE, {}) for step in sums],
        )

    def true_roots(self, S, bits, X, claim, by, sums):
        """The values are these bits, which are 1, times X."""
        x, net, cell = S.moves, S.net.moves, self.cell
        d, (t, i, b, p, row, j, col, s), (card, unit, k, page, item) = (
            x.down,
            (net.t, net.i, net.b, net.place, net.row, net.j, net.col, net.line),
            x.vs,
        )
        pre, P, W, other = d.pre, x.padded, x.W, Var("other place", p.size)
        rule = relog(True, [], W, cell, bits, [X(*cell)], [self.spans[a.leaves[0]] for a in bits])
        self.holds(rule.needs[0], adding=[(self.all_on, -ONE, {})] if bits else [])
        if not bits:
            self.holds(claim, adding=[(self.true_ends, ONE, {})])
        of_W, lives = self.by_rule(rule)
        rule = pick(True, [], P, [*pre, s], [p, other], tie(s, p), W, cell, [])
        self.holds(rule.needs[0])
        self.holds(rule.needs[2], adding=[(lives, -tie(s, p), {})])
        lives, of_P = self.by_rule(rule)
        self.holds(x.logs, [of_P, of_W, *by], [(sums, -d.base.sum(k), {})], expand=2)

        first, last, wire, chosen, bit = (
            x.first,
            x.last,
            net.W((t, row, j), b),
            net.picked((t, b), i),
            x.bits(*x.vs, x.n),
        )
        rule = pick(
            True, [], first[0].N, [*pre, row, (t, b)], [j, net.other_j], wire, P, [*pre, (row, j)], [self.spans[net.W]]
        )
        self.holds(rule.needs[2], adding=[(lives, -ints(net.W)((t, row, j), b), {s: (row, j)})])
        lives, _ = self.by_rule(rule)
        [lives] = self.holds(alive([], first[0].N, [*pre, row, col]), adding=[(lives, -tie(col, (t, b)).sum(t, b), {})])
        pads = (
            [(None, self.is_one(x.pad_row, first[0].N, [*pre, row.size, col])[1], {})]
            if first[0].rows > row.size
            else []
        )
        lives, sums = self.go_up(first, pre, self.all_rows(first[0], pre, [(row, lives, {}), *pads]))
        self.holds(d.in_buckets, adding=[(sums, -ints(net.picked)(col, i), {})])

        top, N = first[-1].N, last[0].N
        rule = pick(True, [], N, [*pre, b, (t, i)], [], chosen, top, [*pre, 0, (t, b)], [self.spans[net.picked]])
        self.holds(rule.needs[1], adding=[(lives, -ints(net.picked)((t, b), i), {first[-1].row: 0, col: (t, b)})])
        [of_buckets] = self.holds(
            alive([], N, [*pre, b, item]), adding=[(self.by_rule(rule)[0], -tie(item, (t, i)).sum(t, i), {})]
        )
        rule = pick(True, [], N, [*pre, x.at_bit, item], [], bit, x.inverses, [k, x.n], [self.spans[x.bits]])
        self.holds(rule.needs[1], adding=[(x.inverses.alive, -ints(x.bits)(*x.vs, x.n), {})])
        both = Var("bit of any sum", k.size * x.n.size)
        [of_bits] = self.holds(
            alive([], N, [*pre, b.size + both, item]),
            adding=[(self.by_rule(rule)[0], -tie(both, (k, x.n)).sum(k, x.n), {})],
        )
        pads = [(None, self.is_one(x.pad, N, [*pre, last[0].row.top, item])[1], {})] if d.sizes[2:] else []
        lives, below = self.go_up(
            last, pre, self.all_rows(last[0], pre, [(b, of_buckets, {}), (both, of_bits, {}), *pads])
        )
        root = last[-1]
        fine = self.holds(
            in_ring(Z, [log(root.N)(*pre, 0, (t, i))]),
            [self.lifted_to(Z, net.sig.claim), self.lifted_to(Z, net.picked.claim)],
            [
                (x.logs, -ONE, {}),
                (below, -ONE, {item: (t, i)}),
                (d.rows, -ONE, {}),
                (d.in_buckets, -ONE.sum(b), {col: (t, b)}),
                (d.wired, -ONE.sum(b), {}),
            ],
        )
        rule = unlog([], [root.N(*pre, 0, item)], [], [], [(root.N, (*pre, root.row, item))])
        self.holds(rule.needs[0], adding=[(*fine, -tie(item, (t, i)).sum(t, i), {})])
        assert self.by_rule(rule) == [d.whole]
        for lot, pg, _ in x.in_lots:
            self.holds(x.roots[lot], adding=[(d.whole, -ONE, {page: lot.first + pg})])

    # Rounds

    def true_round(self, x, m, r, y):
        cell, e, h = self.cell, Var("entry of a tree", self.cards * x.share), Var("half_of_pair", 2)
        k = Var("card of an entry", self.cards)  # x.k is the cell's own variable.
        terms = [
            (
                tie(e, x.share * k + RUN * run + x.word)
                * y.later
                * ints(x.N)(*cell, m, *x.at(n, label.sub({x.k: k.aff})))
            ).sum(*v, k, x.word, *cell)
            for n, v, run, label in x.entries
        ]
        true = self.in_G("true h", [e], *terms)
        r.tree.load = true.of
        is_true = self.by_rule(alike(G, part_of(r.tree.words, TAIL // 2, true.of, [h]), element))
        self.holds(y.no_B, [y.B, *is_true, true], [(x.only_on, y.later.sum(*cell), {self.S.vs[4]: m})])
        self.holds(y.need, adding=[(y.no_C, -ONE, {}), (y.no_B, -y.F(x.c, x.y).sum(x.c, x.y), {})])
        self.truths[y.no_C], self.truths[y.new] = self.reverse[y.no_C], self.reverse[y.new]

    def rest_after_rounds(self, run):
        super().rest_after_rounds(run)
        for x in self.pushes:
            m, k, e = x.h.claim.free
            made = self.makes_in_G(
                x.h,
                [m, k, e],
                *(
                    (tie(m, GROUP * n + group.s) * element(group.W)(group.s, TAIL // 2 + aff((k, e)))).sum(group.s)
                    for n, group in enumerate(x.groups)
                ),
            )
            for group in x.groups:
                self.holds(group.is_h, [made])
            self.holds(x.h.claim, [made, *(group.same for group in x.groups)])

    def on_ends(self, run, Y):
        super().on_ends(run, Y)
        card, p = self.cell[0], self.cell[3]
        made = self.makes_in_G(self.Y, self.cell, self.X(*self.cell))
        self.holds(self.true_ends, [made])
        for v in self.value_terms:
            end = self.value_ends[v.lot, v.part]
            self.lay_pairs(end.pairs, (v.lot, v.part), card, end.entry.fs[0].args[1], self.X.of, [*v.pre, p])
        for key, end in self.value_ends.items():
            self.holds(end.claim, [made, self.same_element(key)[1]])

    # Clients

    def far_rules(self, listed, weighed, word):
        self.holds(listed, adding=[(claim, -tie(word, n)) for n, claim in enumerate(weighed)])

    def far_begin(self, running):
        self.far_told = told = []
        self.holds(running, lambda: [self.seal(), *self.one_holder(), *(x for said in told for x in said.by)])

    def far_step(self, total, said, chosen, summed, after):
        self.mask_body.append((chosen * said.mask).sum(*summed))
        self.far_told.append(said)
        self.truths[after] = self.reverse[after]

    def far_check(self, check):
        self.own_checks.append(check)
