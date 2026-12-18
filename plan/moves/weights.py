# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The stacks, which are one word each, and their running folds (plan/running.py, limbs.py)."""

from collections import defaultdict
from functools import cache, cached_property
from itertools import accumulate, product as choices
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.algebra import Work, chain
from plan.moves.folding import FOLD, Fold, Public, johnson, test_columns
from plan.moves.schedule import restated
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    ONE,
    Claim,
    Law,
    Leaf,
    List,
    Name,
    Term,
    Var,
    above,
    aff,
    bit,
    clear,
    coin,
    define,
    equal,
    numbered,
    product,
    props,
    some,
    tie,
    variables,
    vec,
    veil,
    volume,
)
from plan.moves.tensors import LIMB


class Weights:
    folds = FOLD

    @cached_property
    def given(self):
        """The weights' word, or in the second stack's one-time proof that stack's."""
        cs = [c for _, c in sorted(self.F.engine.given.items()) if c.stack not in ("safeguard", "index")]
        assert cs[0].stack == "master/safeguard" or all(
            map(self.F.engine.runs, cs)
        ), "all weights must be in the running fold"
        x = self.running_word("weights", cs)
        self.code, self.tails, self.rows = x.word.code, x.tails, x.word.rows
        self.infer(rules.formatBy(x.word))
        return x

    @property
    def of_guard(self):
        """Whether this is the second stack's one-time proof."""
        return next(iter(self.given.first)).stack == "master/safeguard"

    def running_word(self, name, cs):
        """With the first row of each commitment in it."""
        *firsts, rows = accumulate((c.rows * self.cards for c in cs), initial=0)
        word, V, weights = self.shared(name, lambda: kept_word(name, cs[0].code, cs[0].code.length, rows))
        for c, first in list(zip(cs, firsts))[1:]:
            self.infer(rules.goodJoin(word, 0, first, c.rows * self.cards))
        self.further_goals.append(("good", word, 0, rows))
        return SimpleNamespace(
            word=word,
            V=V,
            weights=weights,
            past=[weights],
            tails=cs[0].code.tails,
            first=dict(zip(cs, firsts)),
            fold=Fold(self, word, V),
            said={},
            zeros=[],
            last=None,
            query=None,
        )

    @cached_property
    def guard(self):
        """A batch's second word. Without an index it is opened like those that the proof commits."""
        cs = [c for _, c in sorted(self.F.engine.given.items()) if c.stack == "safeguard"]
        if cs and self.F.engine.runs(cs[0]):
            return self.running_word("safeguard", cs)
        for c in cs:
            word, V, weights = self.shared(
                "safeguard", lambda: kept_word("safeguard", c.code, c.length - c.code.tails, c.rows * self.cards)
            )
            self.further_goals.append(("good", word, 0, word.rows))
            self.start_word(c, word, V)
            return SimpleNamespace(word=word, V=V, weights=weights, tails=c.code.tails)

    @cached_property
    def third(self):
        """The index, a public word without tails. Its rows get their definition at the end (fill.py)."""
        if cs := [c for _, c in sorted(self.F.engine.given.items()) if c.stack == "index"]:
            *firsts, rows = accumulate((c.rows * self.cards for c in cs), initial=0)
            code = johnson(cs[0].code.n, cs[0].code.length)
            col, row, pos, point = (numbered(n - 1, i) for n, i in ((code.len, 0), (rows, 1), (code.n, 2), (2, 2)))
            V, E, N = (
                veil(Leaf(name, (v.size, rows))) for name, v in (("index", col), ("errors", pos), ("nought", col))
            )
            z = Leaf("points of the index", [2], True)
            f = define(
                "word of the index", [pos, row], (V(col, row) * rules.DOMAIN.power(col, pos)).sum(col), E(pos, row)
            )
            ans = clear("its answers", [point, row], (V(col, row) * z.power(col, point)).sum(col))
            errors, facts = rules.Word(E, N, z, rows, code), []
            for leaf in N, E:
                law = Law(props([]), props([zero := equal(leaf(numbered(leaf.shape[0] - 1, 0), row))]))
                facts.append((("implies", List([leaf]), List(), law), rules.granted([leaf], [], law, [], [zero])))
            self.index.granted += [("outside", E, z, rows, code), ("isValue", N, errors), *(x for x, _ in facts)]
            self.index.named |= {0: z, 1: V, 2: f, 3: ans, 5: E, 6: N}
            x = SimpleNamespace(
                word=rules.Word(f, ans, z, rows, code),
                errors=errors,
                nought=self.infer(facts[0][1])[0],
                exact=facts[1][1],
                V=V,
                weights=V,
                past=[],
                tails=0,
                first=dict(zip(cs, firsts)),
                said={},
                zeros=[],
                last=None,
                query=None,
            )
            self.by_rule(facts[0][1])
            x.fold = Public(self, x)
            return x

    def word_of(self, fold):
        e = self.F.engine
        return self.third if fold is e.third else self.guard if fold is e.second and not self.p.once else self.given

    def kept(self, c):
        return self.third if c.stack == "index" else self.guard if c.stack == "safeguard" else self.given

    @cached_property
    def row_claims(self):
        return defaultdict(list)

    @cached_property
    def reserved(self):
        x, y = self.given, self.guard
        return [
            rules.DOMAIN,
            *x.word[:3],
            x.V,
            x.weights,
            self.shared("copy", lambda: Leaf("copy", x.word.f.shape)),
            self.own[0],
            *(self.provers_own if self.p.once else [*y.word[:3], y.V, y.weights] if y else []),
        ]

    @cached_property
    def provers_own(self):
        """In a one-time proof: the two tails, and the copy's rows."""
        return self.shared(
            "tails",
            lambda: [
                Leaf("tail", (self.tails, self.rows)),
                Leaf("tail", (self.tails, self.rows)),
                Leaf("rows", self.given.V.shape),
            ],
        )

    def limb_of(self, c):
        return (LIMB,) * (self.F.engine.settings.limbs > 1 and c.stack.endswith("weights"))

    @cache
    def long_rows(self, c):
        """On (card, whole row, column of the card's run, perhaps limb). Without across, each row lies on one card."""
        if not c.long_rows.across:
            card, row, col = variables(card=self.cards, row=c.rows, col=c.length - c.code.tails)
            return define(f"rows of {c.keep}", [card, row, col], self.kept(c).weights(col, (row, card)))
        card, row, col, k, r = variables(
            card=self.cards,
            row=self.cards * c.rows,
            col=c.long_rows.across // volume(limb := self.limb_of(c)),
            k=self.cards,
            r=c.rows,
        )
        entry = self.kept(c).weights((card, *limb, col), self.kept(c).first[c] + self.cards * r + k)
        return define(f"rows of {c.keep}", [card, row, col, *limb], (tie(row, (k, r)) * entry).sum(k, r))

    @cache
    def flat_part(self, c, part):
        parts = c.long_rows.parts
        card, row, col, i = variables(card=self.cards, **parts[part].axes, i=parts[part].size)
        entry = self.long_rows(c)(card, first_row(c, part) + row, col, *self.limb_of(c))
        return define(
            f"part {part} of {c.keep}", [card, i, *self.limb_of(c)], (tie(i, (row, col)) * entry).sum(row, col)
        )

    @cache
    def weight(self, c, number):
        """The commitment's tensor of that number, on (card, row, col). Its .layers are itself and the leaves between it and the weights.
        Of a tensor that lies whole on every card, each card has an equal run of the rows. A bf16 buffer also has the limb, and integers lie in the first.
        """
        t, (card, row, wide, entry) = c.long_rows.tensors[number], self.padded_weight(c, number)
        col, limb = Var("col", t.axes["col"]), (LIMB,) * t.buffer.exact
        leaf = define(t.buffer.name, [card, row, col, *limb], entry.at({wide: col, LIMB: limb}))
        leaf.layers = leaf, *entry.leaves, self.long_rows(c)
        return leaf

    def padded_weight(self, c, number, lines=1):
        """With each row cut into so many lines."""
        part, first = c.long_rows.where[t := c.long_rows.tensors[number]]
        card, row, col = variables(card=self.cards, row=int(t.axes["row"] * lines), col=c.long_rows.pitch(t) // lines)
        return card, row, col, self.flat_part(c, part)(card, first + col.size * row + col, *self.limb_of(c))

    def claim_rows(self, c, number, a, b, old, vs=None, lines=1, on_limb=None, **how):
        """Trades old terms for a x b x that tensor, in the order of the planner's claim_rows. vs is the (card, row, col) of the Terms a and b,
        each as for aff(); by default variables of these names. on_limb is a Term in LIMB."""
        leaf, (card, row, col, entry) = self.weight(c, number), self.padded_weight(c, number, lines)
        args, limb = [*map(aff, vs or leaf.claim.free[:3])], self.limb_of(c)
        a, b = define("weights on rows", [card, row], *moved_to(a, [card, row], args[:2])), define(
            "weights on columns", [col], *moved_to(b, [col], args[2:])
        )
        on_col = b(col) * (on_limb or product(tie(v, 0) for v in limb))
        self.trade(
            old,
            [(on_col * (a(card, row) * entry).sum(row)).sum(card, col, *limb)],
            **how | {"by": [a, b, leaf, *how.get("by", ())]},
        )
        self.row_claims[c].append(((number, lines), a, on_col))

    def column_parts(self, c, summands):
        claims, parts = self.row_claims.pop(c, []), []
        for s, (tensor, a, b) in zip(summands, claims or [((0, 1), lambda *vs: 0 * ONE, None)], strict=True):
            card, row, col, entry = self.padded_weight(c, *tensor)
            on_col = b or 0 * product(tie(v, 0) for v in (col, *self.limb_of(c)))
            parts.append(
                (
                    *tensor,
                    a,
                    self.summand(
                        s,
                        {"card": card, "col": col, "limb": self.limb_of(c)},
                        [on_col],
                        [(a(card, row) * entry).sum(row)],
                        old=None if b else [],
                    ),
                )
            )
        return parts

    def on_long_rows(self, c, summands, values):
        parts = self.column_parts(c, summands)
        s = (yield "long_places", c)["summand"]
        card, place, word, row = variables(card=self.cards, place=s.sizes["place"], word=c.long_rows.width, row=c.rows)
        part = self.place_part(c, s, parts, (card, place, word), on_word := eq_at(parts[0][-1].point, word))
        yield s
        yield from self.open(
            c,
            values,
            [(0, (place, word), part.eq(place) * on_word)],
            part.eq(card),
            part.terms,
            [(row, part.coef() * part.eq(row))],
            [self.long_rows(c), self.guard.weights],
        )

    @cached_property
    def choice_rules(self):
        return [
            equal(self.weight(c, 0)(Var("card", self.cards), 0, 0), note["value"] * ONE)
            for c, note in self.notes("choice")
        ]

    def on_choice(self, c, value, coins):
        card, weight, old = Var("card", self.cards), 0 * ONE, []
        for rule in self.choice_rules:
            self.goals[rule] = None
            old = self.join(rule, weight := self.array(coins, card=card))[:1]
        self.claim_rows(c, 0, weight, ONE, old, (card, 0, 0))

    # The running fold

    def on_weight_columns(self, summands, old):
        """By commitment, the summands of its claims; and the fold's, if it has begun."""
        parts = {c: self.column_parts(c, own) for c, own in summands.items()}
        part, limb, x = parts[c := [*parts][-1]][-1][-1], self.limb_of(c), self.kept(c)
        first = self.old_columns(x, old)

        note = yield "weight_places", summands
        run = c.long_rows.across // volume(limb) or c.code.length // self.cards
        card, place, word = variables(card=self.cards, place=run // note["width"], word=note["width"])
        vs, on_word = (card, *limb, place, word), eq_at(part.point, word) * part.eq(*limb)
        whole = place if c.long_rows.across else Var("place of a row", card.size * place.size)
        places = {
            c: self.place_part(c, s, parts[c], (card, whole, word), on_word) for c, s in zip(summands, note["new"])
        }
        assert c.long_rows.across or not first
        second = self.old_places(x, note["old"], first, vs, on_word)

        note = yield "weight_values", summands
        on_run = places[c].eq(card, place) if c.long_rows.across else places[c].eq(whole).at({whole: (card, place)})
        self.new_weights(x, vs, on_word, on_run, part.eps[0], first, second)
        yield "laid", note["values"][c].buffer
        for c, values in note["values"].items():
            self.to_values(c, values, places[c])

    def old_columns(self, x, old):
        if last := x.last:
            card, *limb, place, word = last.vs
            secret = (last.on_fold * last.on_run * fold_entry(x, x.fold.sums[-1], last.vs)).sum(FOLD, place)
            return self.summand(
                *old, {"card": card, "word": word, "limb": tuple(limb)}, [last.on_word], [secret], old=last.terms
            )

    def old_places(self, x, old, first, vs, on_word):
        if first:
            card, *limb, place, word = vs
            public = first.coef() * first.eq(card) * x.last.on_fold * x.last.on_run
            secret = (on_word * fold_entry(x, x.fold.sums[-1], vs)).sum(word, *limb)
            return self.summand(*old, {"card": card, "fold": FOLD, "place": place}, [public], [secret], old=first.terms)

    def new_weights(self, x, vs, on_word, on_run, round, first, second):
        last, x.last = x.last, (
            now := SimpleNamespace(
                vs=vs, on_word=on_word, on_run=on_run, on_fold=None, terms=second.terms if first else []
            )
        )
        now.false = NotZero(self, Claim([ONE]), round).times_eq(on_run * on_word).end()
        if last:
            now.on_fold = second.coef() * second.eq(FOLD)
            self.still_false(last, first, second, now.on_fold)

    def said_values(self, c, values):
        k, r = variables(k=self.cards, r=c.rows)
        said = self.kept(c).said[c] = Claim([-(value := self.array(values, card=k, row=r)), self.true_values(c, k, r)])
        self.holds(said, self.fills(values, dict(card=k, row=r), said.terms[1]))
        return k, r, value

    def to_values(self, c, values, part):
        (k, r, value), x, card = self.said_values(c, values), self.kept(c), Var("card", self.cards)
        on_row = (
            part.eq(row := Var("row", k.size * r.size)).at({row: (k, r)})
            if c.long_rows.across
            else part.eq(card, row := Var("row", r.size)).at({card: k, row: r})
        )
        self.trade(part.terms, [(part.coef() * on_row * value).sum(k, r)], by=[x.said[c], self.long_rows(c), *x.past])

    def on_weight_mixes(self, mixes, on_fold):
        """A branch says of the rows that it doesn't use that their values are 0."""
        x = self.kept(next(iter(mixes)))
        now, sums = x.last, x.fold.sums
        if now and not now.on_fold:
            self.fresh_weights(now, on_fold)
            if sums:
                now.terms = self.join(zero := Claim([under_b(x, fold_entry(x, sums[-1], now.vs))]), now.on_fold)
                self.holds(zero, sums + x.zeros)
                x is self.given and self.earlier_rows_are_zero(zero)
        for c, mix in mixes.items():
            k, r = variables(k=self.cards, r=c.rows)
            x.fold.add(x.first[c], k.size * r.size, self.coin_name(mix))
            x.zeros += [] if c in x.said else self.unused(c)
            if now:
                mix, said = self.array(mix, fold=FOLD, row=r, card=k), x.said.get(c) or Claim(
                    [self.true_values(c, k, r)]
                )
                self.holds(said, x.zeros)
                if self.p.once and c not in x.said:
                    self.show(self.under_rows_eq(self.zero_rows(x.first[c], (r, k)), [k, r]), adding=[(said, -ONE)])
                now.terms = now.terms + self.join(said, now.on_fold, mix, fresh=mix)[-1:]
        if now:
            now.terms = self.trade(now.terms, [fold_term(x, sums[-1])], by=sums[-len(mixes) :])

    def fresh_weights(self, now, on_fold):
        now.on_fold, k = self.array(on_fold, fold=FOLD), self.coin_name(on_fold)
        self.live(Claim([ONE]), [("times", k, some(FOLD.aff))], Claim([now.on_fold]), round=k[0])

    def zero_rows(self, first, rows):
        """The format has this goal. Returns the claim on the rows' entries that gives it."""
        x, (col, _), row = self.given, self.given.weights.claim.free, Var("unused", volume(rows))
        fine = Claim([x.V(self.tails + aff(x.last.vs), first + aff(rows))])
        self.goals[
            self.show_by_parts(
                zero := equal(x.weights(col, first + row)),
                {col: x.last.vs, row: rows},
                by=[x.weights],
                adding=[(fine, -ONE)],
            )
        ] = None
        self.holds(fine, [(x.weights.claim, 1), zero])
        return fine

    def under_rows_eq(self, claim, keep):
        return self.weigh(
            claim, *(Term(fs=(f,)) for f in (self.given.last.on_run * self.given.last.on_word).fs), keep=keep
        )

    def earlier_rows_are_zero(self, zero):
        x, total = self.given, None
        for first, j, k in x.fold.blocks if self.p.once else ():
            weighed = self.weigh(self.zero_rows(first, (j,)), vec(k, j), keep=x.last.vs)
            total = self.merge(total, weighed, k) if total else weighed
        if total:
            self.show(self.under_rows_eq(total, []), x.fold.sums, [(zero, -ONE, {FOLD: 0})])

    def true_values(self, c, k, r):
        x = self.kept(c)
        return under_b(x, x.V(x.tails + aff(x.last.vs), x.first[c] + self.cards * r + k))

    def place_part(self, c, s, claims, vs, on_word):
        """The terms that the sum-check over the columns left, as one over the rows and their places."""
        (card, place, word), long, row = vs, c.long_rows, Var("row", s.sizes["row"])
        old, body, flat, limb = [], [], [], self.limb_of(c)
        for n, array in enumerate(long.parts):
            own, i, terms = (
                [claim for claim in claims if long.where[long.tensors[claim[0]]][0] == n],
                Var("i", array.size // word.size),
                [],
            )
            if not own:
                continue
            by = [*on_word.leaves]
            for number, lines, a, part in own:
                _, r, col, _ = self.padded_weight(c, number, lines)
                high = Var("high", col.size // word.size)
                on_high = eq_at(part.point[len(part.coins(col)) - high.top.bit_length() :], high)
                where = tie(i, long.where[long.tensors[number]][1] // word.size + high.size * r + high)
                terms.append((where * part.coef() * part.eq(card) * a(card, r) * on_high).sum(r, high))
                by += on_high.leaves + part.eq(col).leaves
            on_places, leaf = define("weights on places", [card, i], *Work(terms).run()), self.flat_part(c, n)
            old += self.trade(
                [part.terms[0] for *_, part in own],
                [(on_places(card, i) * on_word * leaf(card, (i, word), *limb)).sum(card, i, word, *limb)],
                by=[on_places, *by],
            )
            r, j = variables(r=array.axes["row"], j=array.axes["col"] // word.size)
            body.append((tie(row, first_row(c, n) + r) * tie(place, j) * on_places(card, (r, j))).sum(r, j))
            flat.append(leaf)
        weights = define("weights on rows and places", [card, row, place], *Work(body).run())
        secret = (on_word * self.long_rows(c)(card, row, (place, word), *limb)).sum(word, *limb)
        return self.summand(
            s,
            {"card": card, "row": row, "place": place},
            [weights(card, row, place)],
            [secret],
            old=old,
            by=[weights, *flat],
        )

    def still_false(self, last, first, second, on_fold):
        """The fold's weights weren't 0, so neither is what two sum-checks leave of them."""
        (card, *limb, place, word), x = last.vs, NotZero(self, last.false, first.eps[0]).scale(last.on_fold)
        for v in word, *limb:
            x.point(first, v)
        x.times_eq(first.eq(card)).other_coins(first)
        x.point(second, card).point(second, place).point(second, FOLD).other_coins(second)
        eq = NotZero(self, Claim([ONE]), second.eps[0]).times_eq(second.eq(FOLD)).end()
        x = NotZero(self, x.end(), self.now).scale(first.inverse()).scale(second.inverse()).scale(*eq.terms)
        by = [
            leaf
            for part in (first, second)
            for leaf in (part.coef, part.missing, *part.folds.values(), *part.definitions, *part.eq(*part.dims).leaves)
        ]
        work = restated([x.term], [on_fold], by + (last.on_run * last.on_word).leaves)
        self.live(x.claim, [*x.steps, chain(work.steps)], Claim([on_fold]), work.used)

    def on_lay_fold(self, running, body, tail):
        yield "laid", body.buffer
        x, body = self.word_of(running), body.reshape(fold=2, col=body.size // 2)
        card, i, j = variables(card=self.cards, i=tail.axes["col"] if tail else 1, j=body.axes["col"])
        runs = ((0, tail, i), (x.tails, body, j))[not tail :]
        w = define(
            "folded weights",
            [x.fold.col, FOLD],
            *(
                (tie(x.fold.col, first + v.size * card + v) * self.array(a, card=card, fold=FOLD, col=v)).sum(card, v)
                for first, a, v in runs
            ),
        )
        true = x.fold.commit(w)
        by = [
            claim
            for first, a, v in runs
            for claim in self.fills(
                a, dict(card=card, fold=FOLD, col=v), x.fold.sums[-1](first + v.size * card + v, FOLD)
            )
        ]
        self.holds(
            true,
            [w, *by],
            by[1:] and [(self.in_ranges(x.fold.col, [x.tails, x.word.code.len - x.tails]), -true.terms[1])],
        )
        if x.last:  # A link has no terms on the weights.
            self.unfold(self.trade(x.last.terms, [fold_term(x, w)], by=[x.fold.true]), w)

        yield "weight_positions", running
        test_columns(self, {x.fold: x.query})

        note = yield "weight_test", running
        x.fold.test(note["inside"], note["outside"], self.array(note["rho"], fold=FOLD), x.tails)


class NotZero:
    """Steps from a claim of one term that is known to be false, under coins of this round and later ones."""

    def __init__(self, moves, claim, round):
        self.moves, self.claim, [self.term], self.round, self.steps = moves, claim, claim.terms, round, []

    def step(self, around, *steps):
        self.steps, self.term = [*self.steps, *steps], around.inside(self.term)
        return self

    def scale(self, u):
        return self.step(u, ("scale", u))

    def point(self, part, v):
        """Sums v under eq, and frees its name."""
        ks = part.coins(v)
        self.step(product(bit(k, b, v) for b, k in enumerate(ks)).sum(v), ("point", v, List(ks)))
        work, w = Work([self.term]), v.moved(above([v, *self.term.vars]))
        work.put(*work.cells, v, ("rename", Name(w)), ((w,), w))
        self.steps, self.term = self.steps + work.steps, work.cells[0].term
        return self

    def times_eq(self, eqs):
        for f in eqs.fs:
            for b, k in enumerate(f.leaf.point):
                self.step(bit(k, b, *f.args), ("start", k, [some((b, *f.args))]), ("round", []))
        return self

    def other_coins(self, part):
        for k in part.eps, *(k for a, k in enumerate(part.point) if a not in part.how):
            self.step(coin(k), ("times", k, "none"))
        return self

    def end(self):
        return self.moves.live(self.claim, self.steps, Claim([self.term]), round=self.round)


def kept_word(name, code, length, rows):
    """The word, its value, and the part of that past the tails, as the kernel names them at its start."""
    own = johnson(code.n, code.tails + length, skip=code.skip)
    word = rules.Word(
        Leaf(f"word of {name}", (own.n, rows)),
        Leaf("its answers", (2, rows), True),
        Leaf("its points", [2], True),
        rows,
        own,
    )
    V, weights, col, row = (
        Leaf("its value", (own.len, rows)),
        Leaf(name, (length, rows)),
        numbered(length - 1, 0),
        numbered(rows - 1, 1),
    )
    weights.claim = equal(weights(col, row), V(code.tails + col, row))
    return word, V, weights


def under_b(x, entry):
    return (x.last.on_run * x.last.on_word * entry).sum(*x.last.vs)


def fold_entry(x, leaf, vs):
    return leaf(x.tails + aff(vs), x.fold.s)


def fold_term(x, leaf):
    return (x.last.on_fold * under_b(x, fold_entry(x, leaf, x.last.vs))).sum(x.fold.s)


def eq_at(point, v):
    return eq_leaf(point[: v.top.bit_length()], v.size)(v) if v.top else ONE


def inlined(t):
    """With all defined leaves unfolded, as a list of terms."""

    def entry(f):
        if not (f.leaf and f.leaf.move):
            return [Term(1, (), (f,))]
        return [u.at(dict(zip(f.leaf.move[2], f.args))) for term in f.leaf.claim.terms[1:] for u in inlined(-term)]

    return [(t.coef * product(factors)).sum(*t.bound) for factors in choices(*map(entry, t.fs))]


def first_row(c, part):
    return sum(array.axes["row"] for array in c.long_rows.parts[:part])


def moved_to(t, vs, args):
    """The weights on vs that t, on variables of its own, puts on these arguments."""
    marked = t * product(tie(0, a) for a in args)
    marked, n = marked.sum(*marked.free).clear_of(vs), len(args)
    return Work(
        [marked._replace(fs=(*(tie(v, f.args[1]).fs[0] for v, f in zip(vs, marked.fs[-n:])), *marked.fs[:-n]))]
    ).run()
