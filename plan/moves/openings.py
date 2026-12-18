# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Sheets and words, from their commitments to the last check (plan/commitments.py)."""

from collections import defaultdict
from functools import cached_property
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.algebra import Work, without
from plan.moves.folding import FOLD, POINT, Fold, johnson, query, test_columns, value_of
from plan.moves.laps import Single, first_code, places_left
from plan.moves.syntax import ONE, Claim, Term, Var, aff, clear, define, equal, tie, variables, volume
from plan.moves.weights import Weights, moved_to


class Openings(Weights):
    @cached_property
    def committed(self):
        """What is known of each Commitment and each Words."""
        return {}

    def on_commit(self, c):
        cards, ways, m = self.cards, c.code.ways, c.code.points
        code, rows = johnson(c.code.used, ways * c.length, skip=ways * c.code.skip), c.all_rows * cards // ways
        code = first_code(*code[:2], c.code.t, self.F.engine.tested(c), code.skip) if m > 2 else code
        f = self.oracle(c.kind, code.n, rows)
        z = self.made("outside points", [m], self.label(m, self.now), ("many", 3, m) if m > 2 else ("far", 3))
        self.watch(self.now, "outside", f, self.feeds(c.z.buffer, z), rows, code)
        self.draw(0)
        V = value_of(self, word := rules.Word(f, self.send("answers", m, rows), z, rows, code))
        self.start_word(c, word, V)

    def start_word(self, c, word, V):
        """.entry(card, row, col) is an entry of a card's row, past the tail."""
        x = self.committed[c] = SimpleNamespace(word=word, V=V, query=None, fold=None)
        x.column = lambda card, col: c.code.ways * (c.code.tails + col) + (card if c.woven else 0)
        x.entry = lambda card, row, col: V(x.column(card, col), row if c.woven else self.cards * row + card)

    # Sheets

    def on_sheet(self, sheet):
        card, row, col, i = variables(card=self.cards, **sheet.commitment.parts[0].axes, i=sheet.size)
        entry = self.committed[sheet.commitment].entry(card, row, col)
        self.leaves[sheet.buffer] = self.shared(
            ("sheet", entry, i),
            lambda: define(f"sheet of {sheet.name}", [card, i], (tie(i, (row, col)) * entry).sum(row, col)),
        )
        for area, array in sheet.dealt:
            i, j = variables(i=array.size, j=area.size)
            self.leaves[array.buffer] = define(
                "masks", [i], (tie(i, (card, j)) * self.array(area, card=card, i=j)).sum(card, j)
            )
        self.signal(("laid", sheet.buffer))

    def dense(self, leaf, vs, power=1, hidden=False):
        """Adds up the terms on a leaf, or on its squares. Returns their weights on these variables, and the one term."""
        old, body = [t for t in self.held(leaf) if t.leaves.count(leaf) == power], []
        for t in (t.clear_of(vs) for t in old):
            own = [f for f in t.fs if f.leaf is leaf]
            body.append(
                Term(t.coef, t.bound, (*(tie(v, a).fs[0] for v, a in zip(vs, own[0].args)), *without(t.fs, own)))
            )
            assert body[-1].shown or hidden, f"{t} has further secrets"
        by = [weights := define(f"weights on {leaf}", vs, *Work(t for t in body if t.shown).run())]
        if hidden:
            by.append(
                weights := define(f"hidden weights on {leaf}", vs, weights(*vs), *(t for t in body if not t.shown))
            )
            weights.shown, weights.veiled = False, weights.shown or weights.veiled
        term = weights(*vs).inside(Term(1, (), leaf(*vs).fs * power)).sum(*vs)
        return weights, self.trade(old, [term], by=by)

    def dense_sheet(self, sheet, size, power=1, hidden=False):
        card, i = variables(card=self.cards, i=size)
        for _, array in sheet.dealt if power == 1 else ():
            self.unfold(self.dense(leaf := self.leaves[array.buffer], [Var("i", array.size)])[1], leaf)
        return self.dense(self.leaves[sheet.buffer], [card, i], power, hidden)

    def on_reduce_sheet(self, sheet, summands, values):
        """Hidden weights leave a term for each of their parts. Whoever waits for ("reduced", the buffer) gets the Part, and finds its terms by held()."""
        leaf, parts = self.leaves[sheet.buffer], []
        for s in summands:
            dims = dict(
                zip(("card", "row", "col"), (vs := variables(card=self.cards, row=s.sizes["row"], col=s.sizes["col"])))
            )
            power = sum(e for _, secret, e in s.operands if secret) - (hidden := hasattr(s, "known"))
            (card, row, col), (weights, old) = vs, self.dense_sheet(sheet, volume(vs[1:]), power, hidden)
            on_entry = [weights(card, (row, col))]
            parts.append(
                (
                    self.summand(
                        s, dims, on_entry * (not hidden), [leaf(card, (row, col))] * power + on_entry * hidden, old=old
                    ),
                    row,
                )
            )
        yield s
        part = parts[0][0]
        for part in (hidden := [x for x, _ in parts[::-1] if x.terms[1:]]):
            [weights], [f] = part.secret[1].leaves, part.secret[1].fs
            pieces = [
                (part.coefs[1] * part.eq(*part.dims) * -t.at(dict(zip(weights.claim.free, f.args)))).sum(*part.at)
                for t in weights.claim.terms[1:]
            ]
            self.trade([part.terms.pop()], pieces, by=[weights])
        if hidden:
            part.squares = parts[-1][0]
            self.signal(("reduced", sheet.buffer), part)
        yield from self.open(
            sheet.commitment,
            values,
            [(0, (col,), part.eq(col))],
            part.eq(card),
            [t for x, _ in parts for t in x.terms],
            [(row, x.coefs[0] * x.eq(row)) for x, row in parts],
            [leaf],
        )

    # Words

    def on_words(self, c):
        for w in c.words:
            card, place, word, row, i = variables(
                card=self.cards, place=w.rows * w.run, word=w.width, row=w.rows, i=w.run
            )
            entry = self.committed[c].entry(card, row, w.first + w.width * i + word)
            leaf = define("words", [card, place, word], (tie(place, (row, i)) * entry).sum(row, i))
            self.committed[w] = SimpleNamespace(leaf=leaf, terms=defaultdict(list))

    def words(self, words):
        """The leaf on (card, place, word). It has words.rows x words.run places, which may be more than words.places."""
        return self.committed[words].leaf

    def word_term(self, words, which, on_place, on_card, on_word, old, vs=None, **how):
        """Trades old terms for on_place x on_card x on_word x the words, as a part of the planner's term with that number or those weights on the places.

        vs is the (card, place, word) of these three Terms, each as for aff(); by default variables(card=cards, place=words.places, word=words.width).
        on_place may have the card too. All parts of one term have the same on_card and on_word."""
        if not isinstance(which, int):
            which = [term[0].buffer for term in words.terms].index(which.buffer)
        entry = self.words(words)(*vs or variables(card=self.cards, place=words.places, word=words.width))
        [term] = self.trade(old, [(on_place * on_card * on_word * entry).sum(*entry.free)], **how)
        self.committed[words].terms[which].append(
            SimpleNamespace(on_place=on_place, on_card=on_card, on_word=on_word, args=entry.fs[0].args, term=term)
        )

    def on_reduce_words(self, c, summands, values):
        parts = {}
        for w, own in summands.items():
            card, place, word, row, i = variables(
                card=self.cards, place=w.rows * w.run, word=w.width, row=w.rows, i=w.run
            )
            for n, s in enumerate(own):
                first, *_ = terms = self.committed[w].terms[n]
                by_card = any(v in t.on_place.free for t in terms for _, v in t.args[0].ms)
                vs = [card, place][not by_card :]
                on_place = define(
                    "weights on places",
                    vs,
                    *(x for t in terms for x in moved_to(t.on_place, vs, t.args[not by_card : 2])),
                )
                on_card = define("weights on cards", [card], *moved_to(first.on_card, [card], first.args[:1]))
                on_word = define("weights on words", [word], *moved_to(first.on_word, [word], first.args[2:]))
                secret = (on_word(word) * self.words(w)(card, (row, i), word)).sum(word)
                operands = [
                    on_place(*[card] * by_card, (row, i)),
                    on_card(card) if first.on_card.free else first.on_card,
                ]
                part = self.summand(
                    s,
                    {"card": card, "row": row, "place": i},
                    operands,
                    [secret],
                    old=[t.term for t in terms],
                    by=[on_place, on_card, on_word],
                )
                parts.setdefault((w, i, word), []).append((part, on_word))
        yield s
        b, by = [], []
        for (w, i, word), own in parts.items():
            by += self.words(w), define("weights on words", [word], *(x.coefs[0] * on_word(word) for x, on_word in own))
            b.append((w.first, (i, word), own[0][0].eq(i) * by[-1](word)))
        yield from self.open(
            c,
            values,
            b,
            part.eq(card),
            [x.terms[0] for own in parts.values() for x, _ in own],
            [(row, part.eq(row))],
            by,
        )

    # An opening

    def open(self, c, values, b, on_card, old, on_rows, by):
        """The old terms are on_card x the rows' values under b, x weights on the rows for each (variable, weights) in on_rows.
        A piece of b is (its first column, its variables, its weights)."""
        x, (card, row) = self.committed[c], variables(card=self.cards, row=c.rows)
        pieces = [
            (sum((volume(vs[i + 1 :]) * v for i, v in enumerate(vs)), first), vs, weight) for first, vs, weight in b
        ]

        def total(t):
            return (on_card * t).sum(card) if c.woven else t

        def under_b(entry):
            return [total((weight * entry(col)).sum(*vs)) for col, vs, weight in pieces]

        yield "laid", values.buffer
        value = total(self.array(values, card=card, row=row))
        said = Claim([-value, *under_b(lambda col: x.entry(card, row, col))])
        self.holds(
            said,
            self.fills(
                values,
                dict(card=card, row=row),
                *((weight * x.entry(card, row, col)).sum(*vs) for col, vs, weight in pieces),
            ),
        )
        self.trade(
            old,
            [(weight * on_card * self.array(values, card=card, row=r)).sum(card, r) for r, weight in on_rows],
            by=[said, *by],
        )

        rest, rest_filled = self.rest_of(c) if c.rest else (None, None)
        note, x.fold = (yield "fold", c), (
            Single(self, x.word, x.V, places_left(c.code.used, c.code.t, self.F.engine.tested(c)), rest)
            if c.code.points > 2
            else Fold(self, x.word, x.V)
        )
        mix, pair = self.array(note["mix"], fold=(FOLD := x.fold.s), row=row, card=card), note["pair"]
        x.fold.add(0, c.rows * self.cards // c.code.ways, self.coin_name(note["mix"]))

        yield "laid", pair.buffer
        arrays = [(0, c.pair_tail), (self.cards * c.code.tails, pair)] if c.pair_tail else [(0, pair)]
        arrays = [
            (first + aff((i, card) if c.woven else (card, i)), a, i)
            for first, a in arrays
            for i in [Var("i", a.axes["col"])]
        ]
        col = Var("column", arrays[-1][0].most + 1)
        w = define(
            "folded rows",
            [col, FOLD],
            *((tie(col, at) * self.array(a, card=card, fold=FOLD, col=i)).sum(card, i) for at, a, i in arrays),
        )
        true = x.fold.commit(w)
        filled = [
            claim
            for at, a, i in arrays
            for claim in self.fills(a, dict(card=card, fold=FOLD, col=i), x.fold.sums[-1](at, FOLD))
        ]
        self.holds(
            true,
            [w, *filled],
            filled[1:] and [(self.in_ranges(col, [self.cards * i.size for *_, i in arrays]), -true.terms[1])],
        )

        note = yield "test", c
        rho, rows = self.array(note["rho"], fold=FOLD), [row] if c.woven else [row, card]
        tested = Claim([-(mix * value).sum(*rows), *under_b(lambda col: w(x.column(card, col), FOLD))])
        self.show(self.weigh(said, rho, mix), [x.fold.true, *x.fold.sums], [(tested, -rho.sum(FOLD))])
        self.holds(tested, [true, *x.fold.sums], [(said, -mix.sum(*rows))])
        old = self.join(tested, rho)[1:]
        x.fold.test(note["inside"], note["outside"], rho, c.code.ways * c.code.tails)
        if rest:
            x.fold.test_rest(note["early"], rho, rest_filled)
        weights = define("weights on folds", [col], *Work(under_b(lambda at: tie(col, x.column(card, at)))).run())
        self.unfold(self.trade(old, [(rho * weights(col) * w(col, FOLD)).sum(FOLD, col)], by=[weights]), w)

    def rest_of(self, c):
        """The leaf on (point, row), and the claims that say what an honest prover puts there."""
        (V, word), (rows, points) = (self.committed[c].V, self.committed[c].word), c.rest.axes.values()
        card, i, point, row, col = variables(
            card=self.cards, i=rows, point=points, row=word.rows, column=word.code.skip
        )
        at = dict(card=card, row=i, point=point)
        leaf = define("rest", [point, row], (tie(row, (card, i)) * self.array(c.rest, at)).sum(card, i))
        return leaf, self.fills(c.rest, at, (V(col, (card, i)) * word.z.power(col, point)).sum(col))

    def on_open(self, c, positions, columns):
        x = self.committed.get(c) or self.kept(c)
        x.query = x.query or query(self, x.word, positions)
        if self.taped:
            (q, M, opened), (card, row, pos) = x.query, variables(
                card=self.copies_of(columns.buffer), own_row=columns.axes["row"], position=x.word.code.n
            )
            M.points = self.feeds(
                positions.buffer,
                self.shared(("points", M), lambda: clear("points", [q], (M(q, pos) * rules.DOMAIN(pos)).sum(pos))),
            )
            if not c.keep:
                laid, [_, i] = (
                    self.feeds(
                        columns.buffer,
                        self.shared(opened, lambda: clear("columns", [card, row, q], opened(q, (row, card)))),
                    ),
                    opened.claim.free,
                )
                opened.relaid = self.show(
                    equal(opened(q, i), (tie(i, (row, card)) * laid(card, row, q)).sum(row, card)), [laid]
                )

    def on_columns(self, opened):
        test_columns(self, {x.fold: x.query for x in map(self.committed.get, opened) if x.fold})

    # The last commitments

    def last_equation(self, last):
        for check in () if self.tie or self.taped or self not in self.branches else self.small_checks():
            self.add("steps", check, [], [], check)
        weights = [self.dense_sheet(sheet, sheet.size)[0] for sheet in last]
        end = self.ending = SimpleNamespace(
            sheets=last,
            weights=weights,
            equation=self.end_equation(),
            shown=[],
            leaves=[self.leaves[sheet.buffer] for sheet in last],
        )
        assert len(end.equation.terms) == 1 + len(last), f"terms are left:{end.equation}"

    def on_show(self, last, e):
        self.ending.e, self.ending.k = self.array(e, row=FOLD), self.coin_name(e)

    def on_shown_rows(self, rows):
        self.ending.shown.append(self.send("shown rows", self.cards, *rows.axes.values()))

    def on_conclude(self, last):
        self.last_equation(last)
        masked = self.send("masked totals", 2)(FOLD)
        yield "shown", last
        check, _ = self.conclude(end := self.ending, self.test_last(end), ONE, masked)
        self.holds(end.masked, self.makes(*masked.leaves, [FOLD], *end.on_masks))
        self.solves(check, check, [FOLD])

    def conclude(self, end, tested, b, masked):
        """The equation times b holds if b x t is the masked total. Returns that claim, and the public t."""
        (uniform, by), card, on_masks, on_shown = tested, Var("card", self.cards), [], []
        for sheet, W, shown, rows in zip(end.sheets, end.weights, end.shown, uniform):
            col = sheet.commitment.code.tails + (i := Var("i", sheet.size))
            on_masks += [(W(n, i) * G(col, FOLD)).sum(i) for n, G in enumerate(rows)]
            on_shown.append((W(card, i) * shown(card, FOLD, col)).sum(card, i))
        t = define("total", [FOLD], end.e * end.equation.terms[0], *on_shown)
        end.on_masks, end.masked = on_masks, Claim([*(b * x for x in on_masks), -masked])
        both = self.merge(end.masked, self.weigh(Claim(map(b.inside, end.equation.terms)), end.e, keep=[FOLD]), end.k)
        self.show(both, [t, *by, *end.leaves], [(claim := Claim([-masked, b * t(FOLD)]), -ONE)], expand=self.cards)
        return claim, t

    def test_last(self, end):
        """Leaves the checks of the shown rows. Returns each sheet's uniform rows by card, and the equations that give them from the others."""
        card, uniform, by, folds = Var("card", self.cards), [], [], {}
        self.last_rows(end)
        for sheet, shown in zip(end.sheets, end.shown):
            x = self.committed[sheet.commitment]
            uniform.append([])
            for n in range(self.cards):  # The two uniform rows of a card count as a word of their own.
                f, ans = (
                    define("uniform rows", [v, FOLD], a(v, self.cards * (1 + FOLD) + n))
                    for a, v in zip(x.word, (Var("position", x.word.code.n), POINT))
                )
                uniform[-1].append(G := value_of(self, B := x.word._replace(f=f, ans=ans, rows=2)))
                self.watch(B.z.round, "outside", f, B.z, 2, B.code)
                folds[fold := Fold(self, x.word, x.V, B)], fold.shown, fold.card = x.query, shown, n
                fold.add(n, 1, end.k)
                [g] = fold.compare(w := define("shown rows", [fold.col, FOLD], shown(n, FOLD, fold.col)))
                by += (self.infer(rules.valueMember(g, G, B, 0, *fold.vs))[0], 1), g, w
                self.uniform_rows(shown, n, G, fold.col, by[-3][0], by[-2:])
        test_columns(self, folds)
        for x in folds:
            powers = (x.M(x.q, x.pos) * rules.DOMAIN.power(x.col, x.pos)).sum(x.pos), x.word.z.power(x.col, POINT)
            checks = [
                Claim(
                    [
                        -a(i, self.cards * (1 + FOLD) + card),
                        -end.e * a(i, card),
                        (power * x.shown(card, FOLD, x.col)).at({x.col: first + v}).sum(v),
                    ]
                )
                for power, a, i, first, v in zip(
                    powers, (x.columns, x.word.ans), (x.q, POINT), (0, x.skip), (x.col, x.past)
                )
            ]
            x.follows(*checks, {card: x.card})
            self.last_checks(x, checks, card)
        return uniform, by
