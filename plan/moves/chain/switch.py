# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Folded trees, the last sum-checks in G, its switch and its end (spec/LONG.md, sections 3 and 5)."""

from itertools import batched
from types import SimpleNamespace

import numpy as np

from plan.moves import rules
from plan.moves.extension import BASIS_AT_POINTS, ELEMENT, H, I, J, WORD, X, Y, assume, monomial, over, view
from plan.moves.chain.foldcode import fold_code
from plan.moves.chain.nets import Nets
from plan.moves.roots import narrow, total
from plan.moves.schedule import Schedule
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    ONE,
    Claim,
    Leaf,
    List,
    Var,
    aff,
    constants,
    define,
    equal,
    in_field,
    product,
    tie,
    variables,
    vec,
)
from plan.moves.chain.third import (
    G,
    Z,
    alike,
    caseIn,
    element,
    exp,
    in_ring,
    index,
    index_is,
    ints,
    log,
    number,
    switch,
    unlog,
)

RUN, GROUP, SKIP, TAIL, DIGITS, POINTS = 64, 32, 352, 384, 32, 7  # as in plan/chain


def eq_in_G(ks, v):
    with in_field(G):
        return eq_leaf(tuple(ks), v.size)(v) if v.top else ONE


class Switch(Nets):
    true_messages = same_messages = true_switch = true_digits = Schedule.holds

    # Folded trees

    def on_fold_commit(self, trees):
        length = TAIL + 2 * self.cards * trees.size
        f = narrow(self.oracle("folded tree", trees.n, 16))
        f.in_twos, z = True, self.binary_draw("outside points", POINTS)[0][1].of
        O = f, self.send_elements("answers", POINTS).of, z, fold_code(trees.n, length, SKIP)
        self.watch(z.round, "luck", "foldOutside", O)
        h = Leaf("h", (length // 2, 2))
        self.tree = SimpleNamespace(O=O, words=self.ghost(h, ("is", h, "folded", O), O[:3]), h=element(h))

    def on_fold_open(self, trees, i):
        E, x, (q, j, position) = self.E, self.pushes[i], variables(opened=trees.t, row_of_leaf=16, position=trees.n)
        M = self.made(
            "positions",
            (q.size, position.size),
            self.toss_label(q.size),
            ("cells", trees.n, q.size, self.toss_line.fields["cell"]),
        )
        x.M, x.q, x.j, x.trees = M, q, j, trees
        x.V = E.define(
            "points", [q, j], (view(M)(q, position) * X.power(j) * BASIS_AT_POINTS(1, 2**31 + position)).sum(position)
        )
        for r in x.rounds:
            r.columns = self.query(r.tree.O[0], M, q, position, j)
        x.position, x.cell = position, self.toss_line.fields["cell"]

    def on_fold_weigh(self, run, root):
        """All trees' tests join the binary equation."""
        E, card, h = self.E, self.card, Var("half_of_pair", 2)
        watched, needs, gives, old, joined, p = [], [], [], [], [], Var("outside point", POINTS)
        for x in self.pushes:
            line, q, j, row = x.trees.weigh_line, x.q, x.j, Var("row of a tree", x.rounds[0].tree.words.shape[0])
            past, labels = rules.past(row, SKIP // 2), iter(range(2 + len(x.rounds)))
            coins = lambda count: E.coins(
                "coins of folds", count, self.label(count, self.now - 1, (line.fields["first"], next(labels)))
            )
            inner, outer, x.groups, sums = coins(16 * q.size), coins(POINTS), [], [None, None]
            for rounds, laid in zip(batched(x.rounds, GROUP), batched(x.trees.laid, 3)):
                s, alpha = Var("tree", len(rounds)), coins(len(rounds))
                pieces = [
                    (self.pairs_of(root, piece.buffer), start, Var("column of a piece", piece.axes["i"]))
                    for piece, start, _ in laid
                ]
                W = define(
                    "messages",
                    [s, row, h],
                    *(
                        (tie(row, start // 2 + aff((card, i))) * y.words(card, 32 * i + s, h)).sum(card, i)
                        for y, start, i in pieces
                    ),
                )
                z = E.define(
                    "outside points", [s, p], *(tie(s, k) * view(r.tree.O[2], ELEMENT)(p) for k, r in enumerate(rounds))
                )
                tests = [
                    Claim(
                        [
                            -(view(W, WORD)(s, first // 2 + c, h) * points.power(first + aff((c, h)), *at)).sum(c, h),
                            *(tie(s, k) * said(r) for k, r in enumerate(rounds)),
                        ]
                    )
                    for points, at, first, c, said in (
                        (x.V, (q, j), 0, row, lambda r: view(r.columns, WORD)(q, j)),
                        (z, (s, p), SKIP, past, lambda r: view(r.tree.O[1], ELEMENT)(p)),
                    )
                ]
                shelf = List(r.tree.O[:3] for r in rounds), rounds[0].tree.O[3], W, x.M, q.size, x.cell
                watched.append(
                    (
                        shelf,
                        [r.tree.words for r in rounds],
                        [r.columns for r in rounds],
                        x.V,
                        z,
                        s,
                        row,
                        h,
                        q,
                        j,
                        x.position,
                        p,
                    )
                )
                needs += (*(r.columns.claim for r in rounds), *map(over, (x.V.claim, z.claim, *tests)))
                gives.append(
                    stacked := in_ring(
                        G,
                        [
                            element(W)(s, SKIP // 2 + past),
                            *(-tie(s, k) * r.tree.h(SKIP // 2 + past) for k, r in enumerate(rounds)),
                        ],
                    )
                )
                for k, r in enumerate(rounds):
                    [r.is_message] = self.infer(caseIn(stacked, s, k))
                y, _, i = pieces[-1]
                x.groups.append(
                    group := SimpleNamespace(
                        W=W,
                        s=s,
                        pairs=y,
                        pieces=pieces,
                        same=self.infer(
                            alike(
                                G,
                                self.show(
                                    equal(W(s, TAIL // 2 + aff((card, i)), h), y.words(card, 32 * i + s, h)), [W]
                                ),
                                element,
                            )
                        )[0],
                    )
                )
                self.true_messages(root, x, rounds, group, z, tests, row, h, p)
                by = [
                    self.word_alike(
                        self.show(equal(W(s, start // 2 + aff((card, i)), h), y.words(card, 32 * i + s, h)), [W])
                    )
                    for y, start, i in pieces
                ]
                self.same_messages(root, group, by)
                for n, (test, eta, points, vs, where) in enumerate(
                    zip(tests, (inner, outer), (x.V, z), ((q, j), (p,)), ((q, j), (s, p)))
                ):
                    if E.now:
                        self.infer(assume(test, 0, E.now))
                        self.by_rule(assume(test, E.now, 0))
                    said, (cut, whole) = E.define("said", [s, *vs], *test.terms[1:]), self.merged(
                        test.terms[0], (row, past)[n], [self.cards * i.size for *_, i in pieces[n:]], None, E
                    )
                    terms = [
                        (y, 64 * i + 2 * s + h, -points.power(start + 2 * aff((card, i)) + h, *where), i)
                        for y, start, i in pieces[n:]
                    ]
                    plain = [(weight * y.flat.words(card, word)).sum(card, i, h) for y, word, weight, i in terms]
                    claim = E.restate(
                        E.restate(test, list(test.terms), [said(s, *vs), *cut], by=[said, whole]),
                        cut,
                        plain,
                        by=[*(y.is_word for y, *_ in pieces[n:]), *by[n:]],
                    )
                    claim = E.weigh(claim, (eta, vs), (alpha, (s,)))
                    old += (t for t in claim.terms if not t.shown)
                    joined += (
                        self.weigh_pairs(y, word, vec(alpha, s) * vec(eta, vs) * weight) for y, word, weight, _ in terms
                    )
                    sums[n] = E.merge(sums[n], claim, alpha) if sums[n] else claim
            for claim, k in zip(sums, (inner, outer)):
                E.equation = E.merge(E.equation, claim, k)
        self.watch(self.pushes[0].M.round, "luck", "foldCells", List(x[0] for x in watched))
        self.infer(rules.Rule(("third", False, ("unfolded", watched, [], 0)), needs, gives))
        self.unfolded = gives[0]
        E.settle(E.equation, k)
        E.trade(old, joined)
        E.absorb()
        self.rest_after_rounds(run)

    def rest_after_rounds(self, run):
        """What the rounds have added to the equation, on the root's pairs."""
        m, g, terms = self.S.vs[4], run.g, []
        for x in self.pushes:
            e = Var("entry of a card", x.share)
            x.h = self.in_G(
                "all h",
                [m, x.k, e],
                *(
                    (tie(m, GROUP * n + group.s) * group.pairs.element(x.k, 32 * e + group.s)).sum(group.s)
                    for n, group in enumerate(x.groups)
                ),
            )
            for n, group in enumerate(x.groups):
                group.is_h = self.show(
                    in_ring(
                        G, [x.h(GROUP * n + group.s, x.k, e), -element(group.W)(group.s, TAIL // 2 + aff((x.k, e)))]
                    ),
                    [x.h, group.same],
                )
            x.terms = [
                [(x.h(m, x.k, RUN * run_ + x.word) * u).sum(*v, x.k, x.word) for u in (ONE, x.F(m, n, y_))]
                for n, v, run_, y_ in x.entries
            ]
            terms += sum(x.terms, [])
        added, steps, order = self.in_G("added", [m], *terms), [], []
        for j in range(g):
            (_, R), (_, after) = self.starts[j : j + 2]
            own = [x.rounds[j] for x in self.pushes]
            steps.append(
                self.show(
                    in_ring(G, [after(), -R(), -added(j)]),
                    [
                        added,
                        *(
                            a
                            for x, r in zip(self.pushes, own)
                            for a in (r.R, r.stacked, (r.is_message, 1), x.groups[j // GROUP].is_h)
                        ),
                    ],
                )
            )
            order.append([steps[-1], *(r.is_message for r in own)])
        whole, runs = self.added_up(G, [R() for _, R in self.starts], added(m), steps)
        order = [x for j, own in enumerate(order) for x in (*([runs[j]] if j in runs else []), *own)]
        self.G.trade([self.rest()], [self.first_rest(), added(m).sum(m)], by=[whole])
        self.add("pay_for", whole, *order, self.unfolded)
        self.G.trade([added(m).sum(m)], [t.sum(m) for t in terms], by=[added])
        self.G.spread(self.first_rest)

    def on_table_sums(self, run, i, summands):
        G_, x, m, cards = self.G, self.pushes[i], self.S.vs[4], self.cards
        k, word, lift, first, runs = x.k, x.word, x.planned.lift, summands[0].sizes["run"], x.firsts[-1]
        at, low, rho = variables(entry=RUN * cards * first, run=first, any_run=runs * cards)
        own = [Var("run of a class", cards * n) for n in x.runs]
        by_word = exp("by word", [m, word], x.t * index(word))
        by_run = exp(
            "by run",
            [m, rho],
            *(
                (tie(rho, cards * start + r) * u).sum(r)
                for n, (start, r) in enumerate(zip(x.firsts, own))
                for u in (x.t * index(lift + RUN * r), *[n * x.other] * bool(n))
            ),
        )

        def factor(n, v, skip, more, bits=()):
            """The claim in G that class n's factors at these runs are the product."""
            whole = Var("run", x.runs[n])
            by = [
                log(x.F),
                log(by_run),
                log(by_word),
                *(log(a.leaves[0]) for a in more),
                index_is(lift + RUN * aff((whole, k))),
                index_is(lift + aff((whole, k, word))),
                *map(index_is, range(x.c.size)),
            ]
            y = lift - 1 + RUN * cards * skip + aff((v, k, word))
            rule = unlog(
                list(bits),
                [x.F(m, n, y)],
                [by_run(m, cards * (x.firsts[n] + skip) + aff((v, k))), by_word(m, word), *more],
                [self.spans[b.leaves[0]] for b in bits],
            )
            return rule, by

        here = low, k, word
        if i:
            values, numbers = np.unique(x.planned.phi, return_inverse=True)
            n, phi, listed = Var("value of phi", len(values)), self.S.phi[i], self.numbers(values)
            [self.spans[listed]] = self.law([], [rules.within(listed, 0, int(values[-1]))])
            pick = self.listed("pick", (at.size, n.size), tuple(map(int, numbers)))
            self.spans[pick] = self.are_bits(pick)
            powers = exp("powers", [m, n], number(self.t)(m, i - x.planned.back) * ints(listed)(n))
            rule, by = factor(0, low, 0, [powers(m, n)], [pick(here, n)])
            [picked] = self.infer(
                rule,
                by=[*by, self.lifted_to(Z, *self.law([], [equal(pick(at, n) * phi(at), pick(at, n) * listed(n))]))],
            )
            undo, F = (ints(pick)(here, n) * powers(m, n)).sum(n), x.F(m, 0, lift - 1 + aff(here))
            is_product = self.show(
                in_ring(G, [F, -by_run(m, (low, k)) * by_word(m, word) * undo]),
                adding=[
                    (picked, -ONE.sum(n)),
                    (self.lifted_to(G, *self.law([], [equal(pick(at, n).sum(n), ONE)])), F, {at: here}),
                ],
            )
        else:
            j, w, term, limb = x.undo
            powers = exp("undo", [m, at], (tie(at, (j, w)) * term).sum(limb, j, w))
            rule, by = factor(0, low, 0, [undo := powers(m, here)])
            [is_product] = self.infer(rule, by=by)
        public = self.in_G("factors", [m, k, low, word], by_run(m, (low, k)) * by_word(m, word) * undo)
        (plain, with_F), dims = zip(*([t.sum(m) for t in both] for both in x.terms)), {
            "m": m,
            "card": k,
            "run": low,
            "word": word,
        }
        near, *far = (
            (*G_.cut(with_F[0], x.entries[0][1][0], [first, x.runs[0] - first]), *with_F[1:])
            if first < x.runs[0]
            else with_F
        )
        r, high = Var("run of a card", runs), Var("later run", runs - first or 1)

        def part(s, v, start, public, old, sizes, by):
            whole = (product(public) * (h := x.h(m, k, RUN * start + aff((v, word))))).sum(m, k, v, word)
            if sizes[1:]:
                pieces, claim = self.merged(whole, v, sizes, G)
                G_.trade(G_.trade(list(old), pieces, by=by), [whole], by=[claim])
                old = [whole]
            return G_.summand(s, dims | {"run": v}, public, [h], old=list(old), by=by)

        parts = [
            part(summands[0], low, 0, [public(m, k, low, word)], [near], [first], [public, is_product]),
            part(summands[1], r, 0, [], plain, x.runs, []),
        ]
        if first < runs:
            classes = [
                (n, Var("run", count - first * (not n)), first * (not n))
                for n, count in enumerate(x.runs)
                if count > first * (not n)
            ]
            by = [self.infer(rule, by=by)[0] for rule, by in (factor(n, v, skip, []) for n, v, skip in classes)]
            parts.append(
                part(
                    summands[2],
                    high,
                    first,
                    [by_word(m, word), by_run(m, cards * first + aff((high, k)))],
                    far,
                    [n for n in (x.runs[0] - first, *x.runs[1:]) if n],
                    by,
                )
            )
        yield summands[-1]
        self.to_groups(x, parts, low, high, first, r)

    def to_groups(self, x, parts, low, high, first, whole):
        G_, m, k, word, runs = self.G, self.S.vs[4], x.k, x.word, x.firsts[-1]
        r, point = Var("run of a card", runs), parts[0].coins(m)
        on_run = self.in_G(
            "on runs",
            [r],
            (tie(r, low) * parts[0].coefs[0] * parts[0].eq(low)).sum(low),
            parts[1].coefs[0] * parts[1].eq(whole).at({whole: r}),
            *((tie(r, first + high) * part.coefs[0] * part.eq(high)).sum(high) for part in parts[2:]),
        )
        eqs = parts[0].eq(m, k, word)
        old = G_.trade(
            [part.terms[0] for part in parts],
            [(on_run(r) * eqs * x.h(m, k, (r, word))).sum(m, k, r, word)],
            by=[on_run],
        )
        new, by = [], [x.h, *parts[0].eq(m).leaves]
        for n, group in enumerate(x.groups):
            high, left = eq_in_G(point[5:], v := Var("group", len(x.groups))), eq_in_G(point[:5], group.s)
            on_group = self.in_G("on a group", [k], parts[0].eq(k) * high.at({v: n}))
            new.append(
                self.switched_term(
                    0,
                    group.pairs,
                    [k, group.s, r, word],
                    on_group(k) * left * on_run(r) * parts[0].eq(word),
                    aff((r, word)),
                    group.s,
                )
            )
            by += (new[-1].W, on_group, *high.leaves, *left.leaves)
        G_.trade(old, [y.term for y in new], by=by)

    # Step 7

    def switched_term(self, group, y, vs, weight, column, s, on_bit=None):
        """The card comes first among the variables."""
        W, h = self.in_G("switched weights", vs, weight), Var("half_of_pair", 2)
        pair = 32 * column + s
        secret = (on_bit((h, I)) * ints(y.bits)(I, vs[0], pair, h)).sum(h, I) if on_bit else y.element(vs[0], pair)
        x = SimpleNamespace(group=group, pairs=y, vs=vs, W=W, pair=pair, term=(W(*vs) * secret).sum(*vs))
        self.switched.append(x)
        return x

    def on_places_sum(self, run, summands):
        G_, p, values = self.G, self.cell[3], sorted(self.value_terms, key=lambda v: v.lot.number)
        for v, s in zip(values, summands, strict=True):
            v.summand = G_.summand(
                s, {"place": p}, [v.on_place(p)], [(product(v.on_page) * self.Y(*v.pre, p)).sum(*v.vs)], old=[v.term]
            )
        yield s
        point, wide = v.summand.coins(p), p.size >= 2048
        s, *columns = variables(
            pair=32, **(dict(low_column=64, high_column=p.size // 2048) if wide else dict(high_column=p.size // 32))
        )
        eqs = [
            eq_in_G(point[:5], s),
            *(
                [eq_in_G(point[5:11], columns[0]), eq_in_G(point[11:], columns[1])]
                if wide
                else [eq_in_G(point[5:], columns[0])]
            ),
        ]
        for key, end in self.value_ends.items():
            own = [v for v in values if (v.lot, v.part) == key]
            vs = own[0].vs
            pages = self.in_G("on pages", vs, *(v.summand.coefs[0] * product(v.on_page) for v in own))
            x = self.switched_term(
                0, end.pairs, [*vs, *columns[::-1], s], pages(*vs) * product(eqs), aff((*vs[1:], *columns[::-1])), s
            )
            G_.trade(
                [v.summand.terms[0] for v in own],
                [x.term],
                by=[x.W, pages, end.claim, *v.summand.eq(p).leaves, *product(eqs).leaves],
            )

    def on_bits_sum(self, run, summands):
        G_ = self.G
        for v, s in zip(self.bit_terms, summands, strict=True):
            v.part = G_.summand(s, {"bit": v.S.moves.b, "k": v.S.moves.k}, [v.weights], [v.fold], old=[v.term])
        yield s
        h = Var("half_of_pair", 2)
        for v in self.bit_terms:
            x, (card, unit, pg) = v.S.moves, v.vs
            s, column, vs = *variables(pair=32, high_column=x.item.size // 32), (card, unit, x.k, pg)
            left, right, [self.bit_point] = eq_in_G(v.point[:5], s), eq_in_G(v.point[5:], column), v.part.eq(x.b).leaves
            pages = self.in_G("on pages", vs, v.part.coefs[0] * v.part.eq(x.k) * product(v.on_page))
            laid = self.show(
                equal(
                    x.bits(card, unit, x.k, v.lot.first + pg, x.item, (h, I)),
                    x.pairs.bits(I, card, x.pair(x.row(v.lot, pg), x.item), h),
                ),
                [x.bits],
            )
            y = self.switched_term(
                1,
                x.pairs,
                [*vs, column, s],
                pages(*vs) * right * left,
                column.size * x.row(v.lot, pg) + column,
                s,
                self.bit_point,
            )
            G_.trade(
                v.part.terms,
                [y.term],
                by=[y.W, pages, self.lifted_to(G, laid), *v.on_col.leaves, *left.leaves, *right.leaves],
            )

    def on_switch(self, planned, made, etas):
        G_, E, pool = self.G, self.E, self.pool_of_G
        (card, n, h), (w, s, column, bit, i) = pool.pairs.vs, variables(
            word_of_weight=2,
            pair=32,
            column_of_pool=pool.shape[0] // 32 // self.cards,
            bit_of_weight=64,
            number_of_M=128,
        )
        weights, old = G_.dense(pool, pool.claim.free)
        x = self.switched_term(0, pool.pairs, [card, column, s], weights((card, column, s)), column, s)
        G_.trade(old, [x.term], by=[x.W, pool])
        half, place = variables(half_of_M=2, bit_of_M=64)
        units, b, own, self.spelled_M, joined = (
            self.units_of_G,
            Var("bit_of_pair", 128),
            Var("i", 128 // self.cards),
            [],
            [],
        )
        for group, (M, eta, c) in enumerate(zip(made, etas, (units, self.bit_point))):
            terms, spelled = [x for x in self.switched if x.group == group], self.elements[M.buffer]
            bits = define("bits of M", [i, J], (tie(i, (card, own)) * spelled.bits(card, own, J)).sum(card, own))
            self.spans[E.has_bits(bits, [bits, spelled.bits.bits])] = rules.within(bits, 0, 1)
            for x in terms:
                x.bits = self.spelled_in_G(x.W, x.vs)
                x.bit = view(x.bits)(bit, *x.vs, w)
            in_E = Claim(
                [
                    (monomial(H, I) * view(bits)((w, bit), (H, I))).sum(H, I),
                    *(
                        -(Y.power(h) * view(x.pairs.words, WORD)(x.vs[0], x.pair, h) * x.bit).sum(*x.vs, h)
                        for x in terms
                    ),
                ]
            )
            claim = equal(
                E.element(bits)((w, bit)),
                *((x.bit * Y.power(h) * x.pairs.flat.words(x.vs[0], 2 * x.pair + h)).sum(*x.vs, h) for x in terms),
            )
            roots = {id(x.pairs): x.pairs for x in terms}.values()
            E.show(in_E, [E.element(bits), E.units, *(y.is_word for y in roots)], [(claim, -ONE)])
            self.true_switch(spelled, bits, claim, w, bit)
            [by_bits] = self.infer(switch(False, in_E, half, place))
            on_bits = self.in_G("on bits", [i, b], units(i) * c(b))
            G_.trade(
                [x.term for x in terms],
                [(on_bits(i, b) * ints(bits)(i, b)).sum(i, b)],
                by=[on_bits, *(x.bits.spelled for x in terms), *(y.bit_is if group else y.spelled for y in roots)],
                adding=[(by_bits, (units((w, bit)) * c((half, place))).sum(w, bit, half, place))],
            )
            self.spelled_M.append((bits, spelled.bits, self.spelled_in_G(on_bits, [i, b])))
            joined.append((claim, (k := E.coins("eta", 128, self.strings(eta)), (w, bit))))
            spelled.onto = total(vec(k, vs := spelled.bits.claim.free[:2]) * spelled.leaf(*vs)), [
                E.element(bits),
                E.lift(bits.claim),
                spelled.leaf,
            ]
        for group, ((first, *others), (_, (k, _)), M) in enumerate(zip(E.join(*joined), joined, made)):
            term, by = self.elements[M.buffer].onto
            E.trade([first], [term], by=by)
            new = []
            for x in (x for x in self.switched if x.group == group):
                new.append(
                    self.weigh_pairs(
                        x.pairs, 2 * x.pair + h, -Y.power(h) * vec(k, (w, bit)) * x.bit.at({x.vs[0]: self.card})
                    )
                )
            E.trade(others, new)
        self.phi_of_G = G_.absorb()
        equation = G_.state()
        G_.add("late_end", G_.equation)
        self.open_G = equation, self.phi_of_G, self.spelled_M
        self.ending_G = getattr(self, "ending_G", []) + [self.open_G]

    def on_third_end(self, planned, digits, on_number, on_lowest, coins, weighed):
        equation, phi, spelled = self.ending_G.pop()
        (card, j, d), (w, bit, i, b) = variables(card=self.cards, **digits.axes), variables(
            word_of_weight=2, bit_of_weight=64, number_of_M=128, bit_of_pair=128
        )
        entry, phi_bits = self.array(digits, card=card, j=j, digit=d), self.spelled_in_G(phi, [])
        digit = define("digits", [i, d], (tie(i, (card, j)) * entry).sum(card, j))
        self.bits_by(digit, [digit, rules.is_bit(entry)])
        counts = [(weights(bit, i, b, w) * bits(i, b)).sum(i, b) for bits, _, weights in spelled]
        spells = Claim([*counts, *(-(2**n) * digit((w, bit), n) for n in range(DIGITS))])
        lowest = equal(digit((w, bit), 0), phi_bits(bit, w))
        around = self.units_of_G((w, bit)).sum(w, bit)
        self.show(
            equation,
            [phi_bits.spelled, *(weights.spelled for *_, weights in spelled)],
            [(self.lifted_to(G, spells), around), (self.lifted_to(G, lowest), around)],
        )
        self.true_digits(digits, entry, digit, equation, phi, phi_bits, spelled, spells, lowest)
        coin = self.array(on_number, j=(w, bit))
        terms = self.join(spells, coin)
        for (bits, laid, weights), term, array in zip(spelled, terms, weighed):
            on_bits = self.feeds(
                array.buffer, define("weights on bits", [i, b], (coin * weights(bit, i, b, w)).sum(w, bit))
            )
            self.unfold(self.trade([term], [(on_bits(i, b) * bits(i, b)).sum(i, b)], by=[on_bits]), bits, laid)
        powers = constants(*(2**n for n in range(DIGITS)))
        old = self.trade(terms[len(spelled) :], [-(coin * powers(d) * digit((w, bit), d)).sum(w, bit, d)], by=[powers])
        on_digit, of_phi = self.join(lowest, self.array(on_lowest, j=(w, bit)))
        if self.taped:
            self.trade(
                [of_phi],
                [-(fed := self.feeds(weighed[-1].buffer, define("phi under coins", [Var("n", 1)], -of_phi)))(0)],
                by=[fed],
            )
        self.unfold([*old, on_digit], digit)
        self.join(rules.is_bit(entry), *(self.array(a, card=card, j=j, digit=d) for a in coins))
