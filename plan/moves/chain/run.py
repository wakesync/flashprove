# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The chain's run from the term on u to the term on e (spec/LONG.md, section 5; plan/chain/__init__.py)."""

from itertools import accumulate, batched
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.chain.pairs import hotSum
from plan.moves.chain.switch import RUN, Switch
from plan.moves.syntax import ONE, TWO, Claim, List, Var, aff, define, equal, in_field, product, tie, variables
from plan.moves.chain.third import (
    G,
    Z,
    alike,
    alive,
    byNet,
    byRound,
    caseAt,
    coin_is,
    cut_up,
    exp,
    hotOnce,
    in_ring,
    index,
    index_is,
    ints,
    log,
    netted,
    number,
    number_is,
    relog,
    small,
    unlog,
    withinCases,
)
from plan.program import PRIME

WORD_MOST, STACK = 2**64 - 1, 1024


class Chain(Switch):
    def on_toss_line(self, line):
        self.lines[line], self.toss_line = (line, self.now - 1), line

    def toss_label(self, count, part=0):
        return self.label(count, self.now - 1, (self.toss_line.fields["first"], part))

    def exponents(self, n):
        leaf = self.made("exponents", (n, 2), self.toss_label(n), ("expo", n))
        self.spans[leaf] = rules.within(leaf, 0, WORD_MOST)
        self.learns(self.spans[leaf])
        return leaf

    def on_sumcheck(self, summands, masks, degree, line):
        if not ((own := getattr(self, "G", None)) and summands[0] in own.parts):
            return super().on_sumcheck(summands, masks, degree, line)
        own.sumcheck([own.parts.pop(s) for s in summands], masks, summands[0].r.size, degree, line.fields["work"])
        for s in summands:
            self.signal(s)

    def on_third(self, E, run):
        S = self.S = self.stacked(run)
        self.chain, self.planned_G, self.G, self.bit_terms, self.value_terms, self.switched = (
            run,
            E,
            self.third_moves(),
            [],
            [],
            [],
        )
        self.spans |= S.bounds
        self.cell, self.unseen = S.vs[:4], 0 * S.gate(0, 0, 0, 0, 0)
        self.idle = define("no pair", S.vs, ONE, -S.gate(*S.vs))
        S.gate.bits = S.are_bits[0]
        self.bits_by(self.idle, [self.idle, S.gate.bits])
        self.pushes = [self.push(i, x) for i, x in enumerate(run.pushes)]
        self.tails_on_tables()

    def true_sums_of(self, *_):
        pass

    true_round = true_roots = true_pool = true_sums_of

    def third_moves(self):
        from plan.moves.chain.third_equation import Third

        return Third(self)

    # Labels

    def push(self, i, planned):
        """Its .N is 1 where a pair has this class and label plus lift less 1."""
        S, vs, cards = self.S, self.S.vs, self.cards
        c, y, other_c, other_y = variables(
            class_of_pair=planned.classes, label=planned.D, other_class=planned.classes, other_label=planned.D
        )
        x, H = (
            SimpleNamespace(
                i=i,
                planned=planned,
                c=c,
                y=y,
                cy=(c, y)[planned.classes == 1 :],
                share=planned.entries // cards,
                rounds=[],
            ),
            S.H[i],
        )
        x.at, x.F_at = lambda c, y: (c, y)[planned.classes == 1 :], (c if c.top else 0, y)
        x.runs = [n // RUN // cards for n in planned.lengths]
        x.firsts = list(accumulate(x.runs, initial=0))
        x.k, x.word = variables(card=cards, word_of_run=RUN)
        x.entries = [
            (n, (run := Var("run", count),), first + run, planned.lift - 1 + aff((run, x.k, x.word)))
            for n, (count, first) in enumerate(zip(x.runs, x.firsts))
        ]
        if planned.classes > 1:
            kind = x.kind = define("class", [c, *vs], *(tie(c, n) * g(*vs) for n, g in enumerate(S.G)))
            inside = self.show(
                equal(S.cls(*vs) * S.gate(*vs), S.cls(*vs)),
                [S.G[0], *S.are_bits[::2]],
                [(S.are_bits[1], (PRIME + 1) // 2 * ONE)],
            )
            facts = [kind, S.G[0], *S.are_bits[::2], inside]
            once = self.show(equal(kind(c, *vs) * kind(other_c, *vs), tie(c, other_c) * kind(c, *vs)), facts)
            self.bits_by(kind, [once])
            some, front = self.show(equal(kind(c, *vs).sum(c), S.gate(*vs)), facts), kind(c, *vs)
            by = [once, some, self.show(equal(self.idle(*vs) * front), [self.idle, *facts])]
        else:
            front, by = S.gate(*vs), [S.gate.bits, self.idle]
        (H.once, _, H.index), [H.total] = self.infer(hotOnce(H, H.label, vs, y, other_y)), self.infer(
            hotSum(H, H.label, vs, y)
        )
        N = x.N = define("pairs by label", [*vs, *x.cy], front * H(*vs, y))
        own, other = N(*vs, *x.cy), N(*vs, *x.at(other_c, other_y))
        x.once = self.show(equal(own * other, product(map(tie, x.cy, x.at(other_c, other_y))) * own), [N, H.once, *by])
        self.bits_by(N, [x.once])
        x.total = self.show(equal(own.sum(*x.cy), S.gate(*vs)), [N, H.total, *by])
        x.never = self.show(equal(self.idle(*vs) * own), [N, *by])
        labels = [Var("label of a table", n) for n in planned.lengths]
        x.tables = [(n, (*own[:-1], v), planned.lift - 1 + v) for (n, own, *_), v in zip(x.entries, labels)]
        x.in_table = [N(*vs, *x.at(n, label)).sum(*own) for n, own, label in x.tables]
        x.on = define("on its table", vs, self.idle(*vs), *x.in_table)
        self.bits_by(x.on, [x.on, self.idle.bits, x.never, x.once])
        x.labels, x.in_Z, x.in_G = labels, [self.lifted_to(Z, a) for a in (x.once, x.never)], self.lifted_to(G, x.total)
        return x

    def tails_on_tables(self):
        """ok[m] is 1 if all labels of a cell from row m on lie in their tables. If ok[0] is 1, all do."""
        S, vs, cell, m, g = self.S, self.S.vs, self.cell, self.S.vs[4], self.chain.g
        after = None
        for x in reversed(self.pushes):
            x.onward = (
                define("on from here", vs, x.on(*vs), *[])
                if after is None
                else define("on from here", vs, x.on(*vs) * after(*vs))
            )
            after = self.bits_by(x.onward, [x.onward, x.on.bits, *[after.bits for after in [after] if after]])
            x.lifted = [self.lifted_to(G, a.claim) for a in (x.onward, x.on)]
        row, self.ok = after, [None] * (g + 1)
        for n in reversed(range(g)):
            later = self.ok[n + 1]
            self.ok[n] = define("ok", cell, term := row(*cell, n) * (later(*cell) if later else ONE))
            [self.spans[self.ok[n]]] = self.infer(
                rules.withinBy(self.ok[n], cell, [term], [self.spans[a] for a in term.leaves], 0, 1)
            )
        whole = self.ok[0]
        [whole.bits] = self.infer(rules.withinBits(whole, cell))
        self.all_on, before, split, cases = equal(whole(*cell), ONE), None, None, []
        for n in range(g):
            rest = self.ok[n](*cell)
            split = (
                self.show(equal(whole(*cell), before(*cell) * rest), [before, self.ok[n - 1], *[split] * (n > 1)])
                if n
                else None
            )
            cases.append(
                (
                    None,
                    self.show(
                        equal(row(*cell, n), ONE),
                        [*[split] * bool(n), self.ok[n], row.bits],
                        [(self.all_on, row(*cell, n)), (self.all_on, -ONE)],
                    ),
                    {},
                )
            )
            before = define("on so far", cell, (before(*cell) if n else ONE) * row(*cell, n))
        if g > STACK:
            low = Var("low_row", 128)
            cases = [
                (low, self.by_cases(equal(row(*cell, first + low), ONE), low, own), {})
                for first, own in zip(range(0, g, low.size), batched(cases, low.size))
            ]
        one = self.by_cases(equal(row(*vs), ONE), m, cases)
        for x, later in zip(self.pushes, [*self.pushes[1:], None]):
            x.is_on = is_on = self.show(equal(x.on(*vs), ONE), [x.onward, x.on.bits], [(one, x.on(*vs)), (one, -ONE)])
            self.show(
                S.on_table[x.i], [x.on, x.N, self.idle, *[x.kind for x in [x] if hasattr(x, "kind")]], [(is_on, ONE)]
            )
            if later:
                one = self.show(
                    equal(after := later.onward(*vs), ONE), [x.onward, later.onward.bits], [(one, after), (one, -ONE)]
                )

    # Steps 2 and 3

    def on_sums(self, sums, s, coins, taken):
        S, net, x = self.S, sums.net.moves, self.sums_table(sums)
        (card, unit, k, page, item), (t, i, p), on_items = x.vs, (net.t, net.i, net.place), coins[:2]
        numbers, sig = x.numbers(card, unit, k, page, (t, i)), net.sig(t, i, p)
        on_place, *by = self.place_weights(sums, self.array(coins[0]) * self.array(coins[1], item=(t, i)))
        by = [on_place, *by, net.sig]
        if coins[2:]:
            weights = [
                self.array(a, index)
                for a, index in zip(coins[2:], (dict(card=card), dict(unit=unit), dict(k=k), dict(page=page)))
            ]
            x.joined = Claim([(sig * S.e(card, unit, k, page, p)).sum(p), -numbers])
            old = yield from self.join_net_sums(sums, s, x.joined, on_items, weights, product(weights), taken)
            four = weights[0] * weights[1], weights[2], weights[3], on_place(p)
            self.true_sums_of(sums, S.e, x.joined)
            [term] = self.trade(
                [old], [(product(four) * S.e(card, unit, k, page, p)).sum(card, unit, k, page, p)], by=by
            )
            S.on_e = term, four
            return self.second_trees(sums)
        on_rows, u = S.on_rows(card, unit, k, page), S.u(card, unit, k, page, p)
        joined = Claim([(sig * S.U(p)).sum(p), -(on_rows * numbers).sum(card, unit, k, page)])
        x.true = Claim([(sig * u).sum(p), -numbers])
        self.first_net = rule = self.by_net(net, [S.U_is, self.all_on])
        self.show(rule.needs[0], [net.sig], [(joined, -ONE), (x.true, on_rows.sum(card, unit, k, page))])
        old = yield from self.join_net_sums(sums, s, joined, on_items, [], on_rows, taken)
        pool = self.planned_G.pool
        root, j, n = sums.table.handle.words.root, *variables(mask_of_card=pool.size // self.cards, i=pool.size)
        y = self.pairs_of(root, self.planned_G.own_pool.buffer)
        self.pool_of_G = self.G.leaves[pool.buffer] = self.in_G(
            "pool", [n], (tie(n, (card, j)) * y.element(card, j)).sum(card, j)
        )
        self.pool_of_G.pairs, self.pool_of_G.root = y, root
        self.true_pool(card, j)
        self.true_sums_of(sums, S.u, x.true, joined)
        self.unfold(self.trade([old], [(on_place(p) * S.U(p)).sum(p)], by=by), S.U)

    def by_net(self, net, claims):
        self.watch(
            net.W.round, "luck", "net", net.W, net.flips, net.rows, net.t, net.b, net.i, List(netted(net, claims))
        )
        self.infer(rule := byNet(net, claims))
        return rule

    def on_bases(self, run, sums):
        S, x, net, cell = self.S, sums.moves, sums.net.moves, self.cell
        (card, unit, k, page, item), (t, i, p) = x.vs, (net.t, net.i, net.place)
        self.logs = self.exponents(k.size)
        base, coin = number(self.logs)(k), (self.logs.round, number(self.logs))
        rule = small(x.true, [self.spans[a] for a in x.true.leaves])
        self.infer(rule)
        with in_field(Z):
            weighed = self.weigh(rule.needs[0], rules.vec(coin, k), keep=[card, unit, page, t, i])
        self.start = exp("start", cell, (base * ints(S.u)(card, unit, k, page, p)).sum(k))
        W = self.in_G("start or 0", cell, ints(self.ok[0])(*cell) * self.start(*cell))
        self.trees(sums, W, base)
        rule = relog(
            False,
            x.under,
            x.padded,
            cell,
            [self.ok[0](*cell)],
            [self.start(*cell)],
            [self.spans[a] for a in (net.picked, net.W, self.ok[0])],
        )
        self.show(rule.needs[0], [x.is_W, W])
        self.true_roots(sums, [self.ok[0](*cell)], self.start, W.claim, [log(self.start)], self.lifted_to(Z, x.true))
        (ok, logs), over_net = self.infer(rule), ONE.sum(p, net.b)
        self.show(self.first_net.needs[1], [net.picked], [(ok, -over_net)])
        self.show(
            weighed,
            [
                coin_is(Z, coin, k),
                log(self.start),
                self.lifted_to(Z, net.sig.claim),
                self.lifted_to(Z, net.picked.claim),
            ],
            [(x.logs, -ONE), (logs, over_net)],
        )

    def state(self, m, i, X):
        """The weight of a cell's state X before push i of row m, as factors."""
        cell, ok = self.cell, self.ok
        if i in (0, len(self.pushes)):
            row = ok[m + bool(i)]
            return self.beta(*cell) * (ints(row)(*cell) if row else ONE) * X(*cell)
        return (
            self.beta(*cell)
            * ints(self.pushes[i].onward)(*cell, m)
            * (ints(ok[m + 1])(*cell) if ok[m + 1] else ONE)
            * X(*cell)
        )

    def on_states(self, run):
        G_, cell, (card, unit, page, p) = self.G, self.cell, self.cell
        pieces = [
            (tie(unit, v.pre[1]) * tie(page, v.pre[2]) * product(v.on_page) * v.on_place(p)).sum(*v.vs[1:])
            for v in self.value_terms
        ]
        self.beta = self.in_G("beta", cell, *pieces, rules.renamed(self.unseen, {self.S.gate: ints(self.S.gate)}))
        W, self.X = self.value_terms[0].S.moves.W, self.start
        [term] = G_.trade([v.term for v in self.value_terms], [self.state(0, 0, self.X).sum(*cell)], by=[self.beta, W])
        self.first_rest = self.rest = G_.pack("rest", [c for c in G_.cells if c.term != term])
        self.starts = [(self.X, self.rest)]

    # Step 4

    def own_part(self, x, m):
        """The logarithm of a factor, without its round's coins. m is a row or a variable."""
        S, planned = self.S, x.planned
        if x.i:
            served = (
                number(self.pushes[x.i - planned.back].rounds[m].t)(0)
                if isinstance(m, int)
                else number(self.t)(m, x.i - planned.back)
            )
            return [
                (tie(x.y, planned.lift - 1 + x.labels[0]) * served * ints(S.phi[x.i])(x.labels[0])).sum(x.labels[0])
            ]
        (j, w), k, [limbs] = S.piece, Var("k", self.logs.shape[0]), S.limbs(0, 0, 0).leaves
        front = tie(x.c, 0) if planned.classes > 1 else ONE
        x.undo = j, w, -number(self.logs)(k) * ints(limbs)(S.vs[4], j, k) * ints(S.lo)(j, w), k
        return [(front * tie(x.y, planned.lift - 1 + aff((j, w))) * x.undo[2].at({S.vs[4]: m})).sum(k, j, w)]

    def factors(self, x, params, m, t, other):
        own = self.own_part(x, m)
        return (
            exp("factors", [*params, x.c, x.y], t * index(1 + x.y), *[other * index(x.c)] * bool(other.fs), *own),
            own,
        )

    def on_round(self, run, m, i):
        G_, x, cell = self.G, self.pushes[i], self.cell
        h, X, R = self.tree.h, self.X, self.rest
        t = self.exponents(1 + (x.planned.classes > 1))
        x.rounds.append(r := SimpleNamespace(tree=self.tree, t=t))
        words = [h(192 + x.share * x.k + RUN * run + x.word) for _, _, run, _ in x.entries]
        sums = [(lambda a, v=v: a.sum(*v, x.k, x.word)) for _, v, *_ in x.entries]
        all_h, later = [total(a) for total, a in zip(sums, words)], self.state(m, i + 1, X)
        N, idle = ints(x.N)(*cell, m, *x.cy), ints(self.idle)(*cell, m)
        laid = [
            total(product(map(tie, x.cy, x.at(n, y))) * a) for total, a, (n, _, _, y) in zip(sums, words, x.entries)
        ]
        B, C = self.in_G("B", [x.c, x.y], (later * N).sum(*cell), *laid), self.in_G(
            "C", [], R(), *all_h, (later * idle).sum(*cell)
        )
        F, own = self.factors(x, [], m, number(t)(0), number(t)(1))
        r.F, r.X = F, exp("state", cell, log(X)(*cell), (N * log(F)(*x.F_at)).sum(*x.cy))
        r.R = self.in_G(
            "rest", [], R(), *all_h, *(total(a * F(n, y)) for total, a, (n, _, _, y) in zip(sums, words, x.entries))
        )
        self.watch(t.round, "luck", "round", C.of, B.of, t, x.c, x.y, List(own))

        old, new = G_.state(), in_ring(G, [r.R(), self.state(m, i + 1, r.X).sum(*cell)])
        rule = byRound(C, B, t, F, x.c, x.y, own)
        no_C, no_B = self.infer(rule)
        row = [self.lifted_to(G, self.ok[m].claim)] * (i == 0)
        self.show(
            old,
            [C, B, *row, *x.lifted],
            [(no_C, ONE), *((no_B, ONE.sum(*own), {x.c: n, x.y: label}) for n, own, label in x.tables)],
        )
        moved = unlog([x.N(*cell, m, *x.cy)], [r.X(*cell)], [X(*cell), F(*x.F_at)], [self.spans[x.N]])
        kept = unlog([self.idle(*cell, m)], [r.X(*cell)], [X(*cell)], [self.spans[self.idle]])
        (a,), (b,) = (self.infer(u, by=[log(r.X), z]) for u, z in zip((moved, kept), x.in_Z))
        weight = later._replace(fs=later.fs[:-1])
        self.show(
            *rule.needs,
            [C, B, r.R, self.idle_in_G],
            [
                (new, ONE),
                (a, weight.sum(*cell, *x.cy)),
                (b, weight.sum(*cell)),
                (x.in_G, (weight * r.X(*cell)).sum(*cell), {self.S.vs[4]: m}),
            ],
        )
        self.true_round(
            x, m, r, SimpleNamespace(B=B, F=F, later=later, no_B=no_B, no_C=no_C, need=rule.needs[0], new=new)
        )
        G_.turn(
            new.terms,
            [no_C, *rule.needs, a, moved.needs[0], b, kept.needs[0], *row, *[self.spans[self.ok[m]]] * (i == 0)],
        )
        self.X, self.rest = r.X, r.R
        if i + 1 == len(self.pushes):
            self.starts.append((self.X, self.rest))

    @property
    def idle_in_G(self):
        return self.lifted_to(G, self.idle.claim)

    def on_rounds(self, run):
        """The exponents as arrays, and what the last states are."""
        S, cell, g, pushes = self.S, self.cell, run.g, self.pushes
        (card, unit, page, p, m), (push, which, h, n) = S.vs, variables(
            push=len(pushes), which=2, half_of_pair=2, entry_of_t=run.t.size
        )

        def stack(name, vs, terms):
            if len(terms) > STACK:
                (high, low), rest = variables(high_row=len(terms) // 128, low_row=128), vs[1:]
                parts = [stack(name, [low, *rest], own) for own in batched(terms, low.size)]
                whole = stack(name, [high, low, *rest], [a(low, *rest) for a in parts])
                leaf = define(name, vs, (tie(vs[0], (high, low)) * whole(high, low, *rest)).sum(high, low))
                [self.spans[leaf]] = self.infer(
                    rules.withinFlat(
                        leaf,
                        [[high, low], *([v] for v in rest)],
                        [whole(high, low, *rest)],
                        [self.spans[whole]],
                        0,
                        WORD_MOST,
                    ),
                    by=[leaf],
                )
                leaf.plain = lambda j: self.show(
                    equal(leaf(j, *rest), terms[j]),
                    [leaf, whole.plain(j // low.size), parts[j // low.size].plain(j % low.size)],
                )
            else:
                leaf = define(name, vs, *(tie(vs[0], j) * t for j, t in enumerate(terms)))
                [self.spans[leaf]] = self.infer(
                    withinCases(leaf, [self.spans[x] for x in Claim(terms).leaves], 0, WORD_MOST)
                )
                leaf.plain = lambda j: self.infer(caseAt(leaf, j))[0]
            leaf.case = lambda j: self.infer(alike(Z, leaf.plain(j), number))[0]
            return leaf

        rows = [stack("exponents of a row", [push, h], [x.rounds[j].t(0, h) for x in pushes]) for j in range(g)]
        t = self.t = stack("exponents", [m, push, h], [row(push, h) for row in rows])
        others = {
            x.i: stack("exponents of classes", [m, h], [r.t(1, h) for r in x.rounds])
            for x in pushes
            if x.planned.classes > 1
        }
        terms = [tie(which, 0) * t(m, push, h), *(tie(which, 1) * tie(push, i) * a(m, h) for i, a in others.items())]
        both = define("exponents", vs := [m, push, which, h], *terms)
        [self.spans[both]] = self.infer(withinCases(both, [self.spans[a] for a in (t, *others.values())], 0, WORD_MOST))
        self.leaves[run.t.buffer] = define(
            "exponents", [n], (tie(n, vs) * self.feeds(run.t.buffer, both)(*vs)).sum(*vs)
        )
        S.define_e(both, self.spans[both])
        self.spans |= S.bounds
        for x in pushes:
            x.t, x.other = number(t)(m, x.i), number(others[x.i])(m) if x.i in others else ONE
            x.F, _ = self.factors(x, [m], m, x.t, x.other)
        row_log = exp(
            "a row's factors", S.vs, *((ints(x.N)(*S.vs, *x.cy) * log(x.F)(m, *x.F_at)).sum(*x.cy) for x in pushes)
        )
        steps = []
        for j in range(g):
            of_row, cases = t.case(j), [rows[j].case(x.i) for x in pushes]
            for x in pushes:
                r, by = x.rounds[j], [
                    of_row,
                    cases[x.i],
                    *[cases[x.i - x.planned.back]] * bool(x.i),
                    *[others[i].case(j) for i in [x.i] if i in others],
                ]
                rule = unlog([], [r.F(*x.F_at)], [x.F(j, *x.F_at)], [])
                by += [index_is(0)] * (not x.c.top)
                [r.stacked], r.log = self.infer(rule, by=[log(r.F), log(x.F), *by]), rule.needs[0]
            (X, _), (after, _) = self.starts[j : j + 2]
            steps.append(
                self.show(
                    in_ring(Z, [log(after)(*cell), -log(X)(*cell), -log(row_log)(*cell, j)]),
                    [log(row_log), *(a for x in pushes for a in (log(x.rounds[j].X), x.rounds[j].log))],
                )
            )
        whole, _ = self.added_up(Z, [log(X)(*cell) for X, _ in self.starts], log(row_log)(*S.vs), steps)
        e = [ints(S.e)(card, unit, k, page, p) for k in range(2)]
        numbers = [number_is(t, m, push), *(number_is(a, m) for a in others.values())]
        self.last_log = self.show(
            in_ring(Z, [log(self.X)(*cell), -e[0], -(2**64) * e[1]]),
            [
                whole,
                log(self.start),
                log(row_log),
                *map(self.closed, pushes),
                *(self.lifted_to(Z, a.claim) for a in (S.e, S.u, both)),
                *numbers,
            ],
        )

    def added_up(self, ring, states, term, steps):
        """Each row has added the term to the state. Returns that all have, and the same for runs of rows if there are many."""

        def over(first, v, size, parts):
            claim = in_ring(ring, [states[first + v.size], -states[first], -term.at({m: first + v}).sum(v)])
            return self.shown_by(
                claim,
                lambda work: cut_up(work, work.cells[2], v, [size] * (v.size // size)),
                adding=[(a, -ONE) for a in parts],
            )

        m = self.S.vs[4]
        if m.size <= STACK:
            return over(0, m, 1, steps), {}
        low = Var("low_row", 128)
        runs = {first: over(first, low, 1, steps[first : first + low.size]) for first in range(0, m.size, low.size)}
        return over(0, m, low.size, runs.values()), runs

    def closed(self, x):
        """The logarithm of a pair's factor, by what e and u read."""
        S, vs, i, back = self.S, self.S.vs, x.i, x.planned.back
        (card, unit, page, p, m), many = vs, x.planned.classes > 1
        terms = [x.t * ints(S.b[i])(*vs), x.t * ints(S.gate)(*vs), *[x.other * ints(S.cls)(*vs)] * many]
        by = [
            log(x.F),
            index_is(1 + x.y),
            (S.H[i].index, 1),
            self.lifted_to(Z, S.H[i].total),
            self.lifted_to(Z, x.N.claim),
        ]
        if i:
            terms.append(number(self.t)(m, i - back) * ints(S.p[i])(*vs))
            by.append(self.lifted_to(Z, S.p[i].claim))
        else:
            k = x.undo[3]
            terms.append(-(number(self.logs)(k) * ints(S.w)(card, unit, k, page, p, m)).sum(k))
            by.append(self.lifted_to(Z, S.w.claim))
        if many:
            by += [self.lifted_to(Z, x.kind.claim), self.lifted_to(Z, S.G[0].claim), *map(index_is, range(x.c.size))]
        claim = in_ring(Z, [(ints(x.N)(*vs, *x.cy) * log(x.F)(m, *x.F_at)).sum(*x.cy), *(-t for t in terms)])
        return self.show(claim, by, [(self.lifted_to(Z, equal(S.gate(*vs) * S.b[i](*vs), S.b[i](*vs))), -x.t)])

    # Steps 6 and 7

    def on_ends(self, run, Y):
        cell, (card, unit, page, p) = self.cell, self.cell
        self.value_ends, pieces = {}, []
        for v in self.value_terms:
            buffer = Y[v.lot.number][v.part].buffer
            y, root = self.pairs_of(run.Y_roots[buffer], buffer), run.Y_roots[buffer]
            self.value_ends[v.lot, v.part] = x = SimpleNamespace(
                pairs=y, root=root, entry=y.element(card, aff((*v.vs[1:], p)))
            )
            pieces.append((tie(unit, v.pre[1]) * tie(page, v.pre[2]) * x.entry).sum(*v.vs[1:]))
        self.Y = self.in_G("Y", cell, *pieces)
        for v in self.value_terms:
            self.value_ends[v.lot, v.part].claim = self.show(
                in_ring(G, [self.Y(*v.pre, p), -self.value_ends[v.lot, v.part].entry]), [self.Y]
            )
        Y = self.Y
        true = self.true_ends = in_ring(G, [self.X(*cell), -Y(*cell)])
        for v in self.value_terms:
            v.term = (product(v.on_page) * v.on_place(p) * Y(*v.pre, p)).sum(*v.vs, p)
        self.G.trade(
            [(self.beta(*cell) * self.X(*cell)).sum(*cell)], [v.term for v in self.value_terms], by=[true, self.beta]
        )

    def second_trees(self, sums):
        S, x, net, cell, Y = self.S, sums.moves, sums.net.moves, self.cell, self.Y
        (card, unit, k, page, _), p = x.vs, net.place
        self.trees(sums, Y, TWO.power(64 * k))
        P, e = x.padded, (TWO.power(64 * k) * ints(S.e)(card, unit, k, page, p)).sum(k)
        lives, gap = alive([], P, cell), in_ring(Z, [log(P)(*cell), -e])
        self.true_roots(
            sums, [], self.X, in_ring(G, [Y(*cell), -self.X(*cell)]), [self.last_log], self.lifted_to(Z, x.joined)
        )
        rule = self.by_net(net, [lives, gap])
        self.show(rule.needs[0], [self.lifted_to(G, net.picked.claim)], [(x.lives, -ONE.sum(p, net.b))])
        self.show(
            rule.needs[1],
            [self.lifted_to(Z, net.sig.claim)],
            [(x.logs, -ONE), (self.lifted_to(Z, x.joined), TWO.power(64 * k).sum(k))],
        )
        rule = unlog([], [self.X(*cell)], [P(*cell)], [], [(P, cell)])
        self.show(rule.needs[0], [self.last_log], [(gap, ONE)], expand=2)
        self.show(self.true_ends, [*self.infer(rule), x.is_W])
