# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""One running fold for the commitments of a stack (spec/PROTOCOL.md, section 4).

The fold has two rows, on (place, word), and each card holds a run of the places. It is committed only at the end.
Until then the equation has one term on it: on_fold x on_place x on_word.
"""

from plan import codes
from plan.equation import Summand

LABEL = 2**27 + 2**26  # of the positions, which the stack's commitments share


class Running:

    def __init__(self, engine, settings=None):
        self.e, self.p, self.own = engine, engine.p, settings
        self.valued, self.folded = [], []
        self.on_word = self.on_fold = None
        self.ending, self.tosses = False, 0

    @property
    def settings(self):
        return self.own or self.e.settings

    def start(self, c):
        p, width = self.p, self.settings.running_width or c.long_rows.width
        self.places, rest = divmod(self.settings.weight_running, self.settings.limbs * width)
        assert rest == self.places % p.cards == 0, "the running fold's places don't divide among the cards"
        self.body = p.zero(p.field("running fold", True, fold=2, place=self.places // p.cards, word=width))
        self.tail = c.code.tails and p.zero(p.field("running tails", True, fold=2, col=c.code.tails))

    def column_summands(self, closing):
        """Those of the fold, and those of each commitment."""
        old = (
            [Summand([self.on_word], [self.p.sum("word", self.on_fold, self.own_places, self.body)])]
            if self.folded
            else []
        )
        return old, [self.e.column_summands(c) for c in closing]

    def word_weights(self, summand):
        return summand.point.eq(0, word=self.body.axes["word"])

    def by_place(self):
        return self.p.sum("fold place", self.on_word, self.body)

    def old_places(self, s):
        return Summand(
            [self.p.sum("fold place", s.coefs[0], s.eq_card, self.on_fold, self.own_places)], [self.by_place()]
        )

    def add_runs(self, body, mix, parts):
        self.p.foldrows(body, mix, parts, add=True, across=True)

    def early(self, fields, *reads, writes=()):
        self.p.emit("early", fields, reads, writes, can="p", must="p")

    def laid(self, sheet):
        return self.p.copy(sheet.add(**self.body.axes), self.body)

    def reduce(self, closing, sheet):
        """Two sum-checks give these commitments' terms and the fold's the same weights on the columns."""
        e, p, cards = self.e, self.p, self.p.cards
        with p.tag("weights"):
            assert not self.valued, "the rows' values must join first"
            if not self.folded:
                self.start(closing[0])
            old, claims = self.column_summands(closing)
            step = p.note("weight_columns", dict(zip(closing, claims)), old=old)
            e.sumcheck(first := sum(claims, old))
            self.on_word = self.word_weights(first[0])
            new = [
                e.place_summand(c, summands, self.on_word, self.places // cards) for c, summands in zip(closing, claims)
            ]
            old = list(map(self.old_places, old))
        p.note("weight_places", step, new=new, old=old, width=self.on_word.axes["word"])
        yield new + old

        self.on_place, self.last = new[0].eq("place"), old
        self.own_places = p.sum("place", new[0].eq_card, self.on_place)
        for c, s in zip(closing, new):
            self.row_values(c, s, sheet)
        self.valued = closing
        p.note("weight_values", step, values={c: c.values for c in closing})

    def row_values(self, c, s, sheet):
        p = self.p
        c.values = p.spread(
            sheet.add(row=c.rows), p.sum("row", self.own_places, s.secret[0])
        )  # The card is a part of the column's number.
        c.terms = [(c.values, s.coefs[0], s.eq("row").share("row", p.cards))]

    def add(self, sheet):
        """Adds rows whose values are committed by now. The fold's term gains what the values lose."""
        e, p = self.e, self.p
        with p.tag("weights"):
            if self.valued:
                self.on_fold = (
                    p.sum("fold", self.last[0].coefs[0], self.last[0].eq("fold")) if self.last else e.coins(fold=2)
                )
            if joining := self.joining():
                self.draw_mixes(joining)
                p.note("weight_mixes", {c: c.coins for c in joining}, on_fold=self.on_fold)
            for c in self.valued:
                e.term(*c.terms[0])
                e.term(c.values, self.on_fold, c.mix, scale=-1)
                self.add_rows(c, self.body.reshape(fold=2, col=self.body.size // 2))
                c.tail = e.weight_tail(c)
                if c.tail:
                    p.sum(self.tail, c.mix, c.tail, add=True)
                parts, tail = e.all_parts(c)
                self.early(
                    {
                        **p.rows(parts, tail, c.keep, c.long_rows.across),
                        "rows": tail.axes["row"] if tail else c.rows,
                        "n": c.code.n,
                        "t": c.code.t,
                    }
                    | c.code.on_cosets,
                    *parts,
                    *[tail] * bool(tail),
                )
            self.valued, self.folded = [], self.folded + self.valued
            if self.ending and self.folded:
                self.lay(sheet)

    def place_of(self, c):
        """The number of its toss among the fold's, and their count."""
        if not self.e.runs(c):
            return 0, 1
        self.tosses += 1
        return self.tosses - 1, sum(self.e.runs(x) and self.e.fold_of(x) is self for x in self.e.given.values())

    def joining(self):
        return self.valued

    def draw_mixes(self, joining):
        for i, c in enumerate(joining):
            if i:  # The fold that it joins must be fixed first.
                self.p.work(bits := self.e.settings.work)
                self.e.count_round(bits)
            c.mix = self.e.mix(c, self.coins)

    def coins(self, **axes):
        return self.e.coins(apart=True, **axes)

    def lay(self, sheet):
        p = self.p
        self.body, tail = self.laid(sheet), self.tail
        self.tail = tail and sheet.add(fold=2, col=tail.axes["col"] // p.cards)
        for i in range(2) if tail else ():
            p.spread(self.tail.at(fold=i), tail.at(fold=i))
        p.note("lay_fold", self, body=self.body, tail=self.tail)

    def add_rows(self, c, body):
        p = self.p
        c.parts, mix = c.long_rows.parts, p.zero(p.field("mix", fold=2, row=c.rows * p.cards))
        p.sum(mix.share("row", p.cards), c.mix, add=True)
        self.add_runs(body, p.copy("fold row", mix.slice("row", 0, sum(part.axes["row"] for part in c.parts))), c.parts)

    def open(self):
        """Tests the fold, which must be committed by now, at the common positions and outside points."""
        if not (self.ending and self.folded):
            return
        e, p, cards = self.e, self.p, self.p.cards
        n, t, tails, *_ = self.folded[0].code
        length = tails + self.settings.weight_running
        with p.tag("weights"):
            e.work(e.settings.query_work)
            e.risk("positions", codes.miss(n, t, length))
            e.bytes["weights"] += codes.proof_bytes(self.folded[0].code, 0, cards)
            opened = {c: self.columns(c) for c in sorted(self.folded, key=e.rank)}
            p.note("weight_positions", self)
            inside, outside = self.on_points = self.coins(point=t), self.coins(point=self.folded[0].z.size)
            shown = p.field("shown", tree=len(opened), fold=2)
            for i, (c, (pos, columns)) in enumerate(opened.items()):
                p.sum(shown.at(tree=i), c.mix, p.sum(p.sum("row", columns, inside), c.answers, outside, add=True))
            c.pos = pos
            powers = p.powers(p.field("powers", col=length), inside, pos=pos, n=n, share=tails or True)
            p.powers(powers, outside, x=c.z, add=True, share=tails or True)
            on_body = (
                powers.slice("col", tails, length - tails).share("col", cards).reshape(**self.body.at(fold=0).axes)
            )
            self.join(shown, c, on_body)
            e.term(self.body, self.on_fold, self.own_places, self.on_word)
            if e.tie and self is not e.third:
                e.tie.join(self.body.at(fold=0), length - tails)
        self.folded = []

    def join(self, shown, c, on_body):
        """Joins that the fold gives what the columns and answers show."""
        e = self.e
        rho = e.coins(fold=2)
        self.p.note("weight_test", self, inside=self.on_points[0], outside=self.on_points[1], rho=rho)
        e.constant(rho, shown, scale=-1)
        if c.code.tails:
            e.test_tail(self.tail, rho, c, *self.on_points, self.p.cards)
        e.term(self.body, rho, on_body)

    def columns(self, c):
        """The rows are long gone, so they are fetched again."""
        e, p = self.e, self.p
        first = len(p.lines)
        c.parts = c.fetch()
        if c.parts:  # Without rows it has no "early", and is opened at once on the tail that it still has.
            c.tail = e.weight_tail(c)
        for line in p.lines[first:]:
            line.fields["late"] = True
        e.bytes[c.kind] += 16 * c.code.t * c.rows * p.cards
        e.risk("outside points and folds", 2.0 ** (e.settings.query_work - 154))
        return e.open_tree(c)
