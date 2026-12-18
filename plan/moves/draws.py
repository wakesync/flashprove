# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Step 7 of a tick. The copies show that u agrees with the references' fold at the drawn places. See spec/PROTOCOL.md, section 7."""

from functools import cache, partial
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.rules import is_bit
from plan.moves.syntax import ONE, Claim, Var, aff, define, equal, product, tie, variables
from plan.moves.tables import own_variables


class Draws:
    @cache
    def one_hot(self, M):
        d, p, q = variables(d=M.shape[0], p=M.shape[1], q=M.shape[1])
        if not M.claim:
            return self.infer(rules.hot(M, d, p, q))
        (twice, total, _), parts = rules.hot(M, d, p, q).gives, list(map(self.one_hot, M.reads))
        if parts[1:]:
            return self.show(twice, [M, *(x[0] for x in parts)]), self.show(total, [M, *(x[1] for x in parts)])
        digits = {
            v: variables(**{f"side of {word}": 2, f"rest of {word}": v.size // 2}) for word, v in zip("dpq", (d, p, q))
        }
        return self.show_by_parts(twice, digits, by=[M, parts[0][0]]), self.show(total, [M, parts[0][1]])

    def is_hot(self, rule, M):
        """Shows the last two needs of a rule on a defined pick."""
        for need, claim in zip(rule.needs[-2:], self.one_hot(M)):
            self.show(need, adding=[(claim, -ONE, dict(zip(claim.free, need.free)))])
        return rule

    def setting_rule(self, table, M, C, d, *more):
        return (
            self.is_hot(rules.settingAt(table, M, C, d, *more), M)
            if M and M.claim
            else rules.setting(table, M, C, d, *more)
        )

    @cache
    def both_sides(self, M):
        """Each side draws the places that M has for all cards."""
        d, p, side, i, a = variables(d=2 * M.shape[0], p=2 * M.shape[1], side=2, i=M.shape[0], a=M.shape[1])
        return define(M.name, [d, p], (tie(d, (side, i)) * tie(p, (side, a)) * M(i, a)).sum(side, i, a))

    def pick(self, t):
        """The draw from a table, by sides."""
        return self.both_sides(self.picks[t]) if self.one_sided(t) else self.picks[t]

    def drawn(self, copy):
        return (
            self.both_sides(self.picks[copy.source])
            if self.one_sided(copy.source) and not copy.drawn.per_card
            else self.picks[copy.source]
        )

    @cache
    def within_sides(self, t):
        """An equation that brings out that each side draws from its own places."""
        if self.one_sided(t):
            return self.pick(t)
        M, sides = self.picks[t], self.axes(t).side.size
        j, i, k, a = variables(j=sides, i=M.shape[0] // sides, k=sides, a=t.places)
        own = define("draws of a side", [j, i, a], M((j, i), (j, a)))
        return self.show(
            equal(M((j, i), (k, a)), tie(j, k) * own(j, i, a)), by=[own], adding=[(self.in_runs(M, j, i, k, a), -ONE)]
        )

    # A copy's parts

    def common_rows(self, copy):
        """Variables, and a row's number under them in the widest source and in the copy."""
        source = max((d.table for d in copy.draws), key=lambda t: t.R)
        if copy.source and copy.width > source.width:
            slot, plane = vs = variables(slot=source.slots, plane=source.width)
            return vs, aff(vs), copy.width * slot + plane
        return (r := Var("r", min(source.R, copy.R)),), r.aff, r.aff

    def from_copy(self, draw, leaf, *rest):
        """The entry of a leaf on the copy's places, at the place p of one source's draws."""
        v, d = self.axes(draw.table), Var("draw", draw.places.size)
        return (
            tie(Var("p", v.side.size * d.size), (v.side, d)) * self.entry(leaf, v.side, v.c, draw.first + d, *rest)
        ).sum(v.side, d)

    @cache
    def as_source(self, copy, n=0):
        draw, (vs, theirs, own) = copy.draws[n], self.common_rows(copy)
        v, p = self.axes(draw.table), Var("p", self.pick(draw.table).shape[0])
        leaf = define(
            copy.name,
            [p, v.c, v.row, v.lane],
            (tie(v.row, theirs) * self.from_copy(draw, self.near(copy), own, v.lane)).sum(*vs),
        )
        self.inherit(draw.table, leaf, copy, partial(self.from_copy, draw))
        return leaf

    def is_copy(self, copy):
        return self.is_picked(copy.source, self.as_source(copy))

    def is_picked(self, t, C, source=None):
        v, d = self.axes(t), Var("d", C.shape[0])
        return rules.picked(C, self.pick(t)(d, v.p), source or self.compared(t), d, v.p, own_variables(C)[1:])

    # Their rules

    def start_copy(self, copy, on_place):
        """The variables of the tick that drew the copy, and q for its own places."""
        v = self.axes(t := copy.draws[0].table)
        return SimpleNamespace(
            copy=copy,
            side=v.side,
            c=v.c,
            lane=v.lane,
            q=Var("q", copy.places),
            on_place=on_place,
            state=self.tick_of[t].state,
            its_side=self.axes(t, True).side,
            cards=(v.side, v.c)[not self.one_sided(t) :],
        )

    def picking(self, x, draw):
        """The variables of a draw and of the place that it picks, and the factor that says so."""
        d, place = variables(draw=draw.places.size, place=draw.table.places)
        side = [x.side] * (not self.one_sided(draw.table))
        return d, place, self.picks[draw.table]((*side, d), (*side, place))

    def fold_claim(self, x):
        s, (vs, theirs, own), row, terms = x.state, self.common_rows(x.copy), Var("row", x.copy.R), []
        for draw in x.copy.draws:
            d, place, pick = self.picking(x, draw)
            terms.append((tie(x.q, draw.first + d) * pick * s.us[draw.table]((x.its_side, place))).sum(d, place))
        x.on_row, x.u = define("on a copy's rows", [row], (tie(row, own) * s.lam(theirs)).sum(*vs)), define(
            "drawn u", [x.its_side, x.q], *terms
        )
        fold = (
            s.eq_card(x.cards)
            * x.on_row(row)
            * s.eq_lane(x.lane)
            * self.entry(self.near(x.copy), x.side, x.c, x.q.aff, row, x.lane)
        )
        x.folds = Claim([fold.sum(*x.cards, row, x.lane), -x.u(x.its_side, x.q)])
        return x.folds

    def on_minus_u(self, coins):
        self.u_coins = coins

    def agreement(self, x, draw, C, by):
        """C, which unfolds to the copy's part, is the reference at the drawn places. So u is that reference's fold there."""
        s, t, M = x.state, draw.table, self.picks[draw.table]
        (d, own, row), p = variables(d=M.shape[0], draw=draw.places.size, row=C.shape[2]), self.axes(t, True).p
        fold = (s.lam(row) * s.eq_card(x.cards) * s.eq_lane(x.lane) * C((*x.cards[:-1], d), x.c, row, x.lane)).sum(
            *x.cards, row, x.lane
        )
        plain = self.show_by_parts(
            equal((M(d, p) * s.us[t](p)).sum(p), fold),
            {d: (x.its_side, own)},
            by=[*by, self.within_sides(t), x.u, x.on_row],
            adding=[(x.folds, ONE, {x.q: draw.first + own})],
        )
        self.agree_at_draws(t, plain, C)

    def by_columns(self, t):
        return [self.pick(t), self.in_columns(t, self.compared(t))] * self.one_sided(t)

    def join_with_link(self, x, claim, *weights):
        """Under the coins that the link drew for the copy's places. Returns the terms, with x.on_place for those."""
        v = self.axes(x.copy.pieces)
        fine = Claim(tie(v.j2, 0) * t.at({x.q: (v.j1, v.a)}) for t in claim.terms)
        self.show(claim, adding=[(fine, -tie(x.q, (v.j1, v.a)).sum(v.j1, v.a), {v.j2: 0})])
        self.holds(fine, adding=[(claim, -tie(v.j2, 0), {x.q: (v.j1, v.a)})])
        self.copy_claim(x, claim)
        new = [product([*weights, x.on_place(x.q), t]).sum(*claim.free) for t in claim.terms]
        return self.trade(self.join(fine, *weights, *self.link), new, by=[x.on_place])

    def on_folds_to_u(self, copy, taken):
        v, link, q = self.axes(copy.pieces), self.link, Var("q", copy.places)
        on_run, wa = link[0].at({v.j2: 0}), link[1]
        x = self.start_copy(copy, define("on a copy's places", [q], (tie(q, (v.j1, v.a)) * on_run * wa).sum(v.j1, v.a)))
        s, card, row = x.state, (x.side, x.c), self.axes(copy).row
        on_bits, on_u = self.join_with_link(x, self.fold_claim(x), coin := self.array(self.u_coins, side=x.its_side))
        self.claim(
            copy,
            taken,
            coin * s.eq_card(x.cards) * on_run * x.on_row(row),
            wa,
            s.eq_lane(x.lane),
            [on_bits],
            [x.on_place],
            card,
        )
        self.hand_to_u(x, coin, on_u)
        if copy.source:
            self.agreement(x, copy.draws[0], self.as_source(copy), [self.as_source(copy)])
        else:
            self.agreement_by_fingerprint(x)

    def on_last_copy(self, copy, words, on_place, on_card, weights, summand):
        """It is committed one bit to a word. Its terms on those words are, in order, the fold, the fingerprint and two of the test of bits."""
        x = self.start_copy(copy, lambda q: self.array(on_place, place=q))
        s, c, q, lane, row, on_card = x.state, x.c, x.q, x.lane, Var("row", copy.R), self.array(on_card, card=x.c)
        near = self.nears[copy] = define(
            copy.name, [p := Var("p", q.size), c, row, lane], self.words(words)(c, p, (row, lane))
        )
        on_bits, on_u = self.join(self.fold_claim(x), coin := self.array(self.u_coins), x.on_place(q))
        self.word_term(
            words,
            0,
            coin * x.on_place(q),
            s.eq_card(c),
            x.on_row(row) * s.eq_lane(lane),
            [on_bits],
            (c, q, (row, lane)),
            by=[near],
        )
        self.hand_to_u(x, coin, on_u)

        self.tick_of[copy], f = self.tick_of[copy.draws[0].table], copy.fingerprint
        self.resume(
            self.on_fingerprint(
                f,
                f.coin,
                lambda on_place, on_word, old, vs: self.word_term(words, 1, on_place, ONE, on_word, old, vs, by=[near]),
            )
        )
        dims = dict(zip(words.array.axes, variables(**words.array.axes)))
        (on_row, on_run, on_word), place = (self.array(coins, dims) for coins in weights), (dims["row"], dims["place"])
        word, any_place = self.words(words)(c, place, dims["word"]), Var("p", words.rows * words.run)
        square, plain = self.join(is_bit(word), on_row, on_run, on_word, on_card)
        self.last_copy(x, words, is_bit(word))
        anywhere = self.show_by_parts(
            is_bit(self.words(words)(c, any_place, dims["word"])), {any_place: place}, by=[is_bit(word)]
        )
        self.show(is_bit(near(p, c, row, lane)), by=[near, anywhere])
        self.agreement_by_fingerprint(x)
        self.word_term(words, 2, -on_row * on_run, on_card, on_word, [plain], (c, place, dims["word"]))
        part = self.summand(summand, dims | {"card": c}, [on_card, on_row, on_run, on_word], [word] * 2, old=[square])
        yield summand
        self.word_term(
            words,
            3,
            part.coefs[0] * part.eq(*place),
            part.eq(c),
            part.eq(dims["word"]),
            part.terms,
            (c, place, dims["word"]),
        )
