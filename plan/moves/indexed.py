# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Check matrices in the index (spec/PROTOCOL.md, section 10). Place x of a side is (block, card, low), and its column on the card is (block, low).

Claims on the index follow from the definition of its rows (fill.py). The signs lie in a sheet of the batch.
"""

from dataclasses import replace
from functools import cache, cached_property
from itertools import accumulate
from struct import pack
from types import SimpleNamespace

from plan import matrices
from plan.moves import rules
from plan.moves.algebra import Plain
from plan.moves.later import Later
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    LEVEL,
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    aff,
    define,
    equal,
    numbered,
    product,
    substituted,
    tie,
    variables,
    veil,
)
from plan.moves.weights import eq_at, inlined
from plan.program import PRIME, TRIES, log2, round_up

HALF, L = variables(half=2, l=16)
DEALING, KINDS = Var("dealing", 3), 2**21
FIRST = 2**24  # the number of a batch's first leaf of the index


def below(leaves):
    found = dict.fromkeys(leaves)
    for leaf in (todo := list(found)):
        todo += (new := [x for x in leaf.reads if x.move and x not in found])
        found.update(dict.fromkeys(new))
    return [x for x in found if x.move]


def on_rows(claim):
    """The twin without defined leaves, and the work that shows the claim from it."""
    names = {v: numbered(v.top, LEVEL * n) for n, v in enumerate(claim.free)}
    twin = Claim(
        Term(t.coef, tuple(new.values()), substituted(t.fs, {v: w.aff for v, w in (names | new).items()}))
        for u in claim.terms
        for t in inlined(u)
        for new in [{v: numbered(v.top, LEVEL * n + 1) for n, v in enumerate(t.bound)}]
    )
    twin.names = names
    return twin, Later(Plain, claim.terms, below(claim.leaves), [(twin, -ONE, {w: v for v, w in names.items()})])


def label_of(x, sides):
    """A matrix's name, and the number of its strings."""
    each = sum(x.slots + 5 * round_up((k + 1) * x.slots >> k, block) for k, block in x.dealings)
    return list(pack("<8I", x.slots, x.range, *sum(x.dealings, ()))), sides * TRIES * each // 4


def padded(word, n):
    return Var(word, 2 ** log2(n))


@cache
def halves(k):
    """On (half of a cube, address)."""
    q, a = variables(q=16, address=2**k)
    parts = [(n, *variables(above=2 ** (k - 1 - n % k), under=2 ** (n % k))) for n in range(k + 1)]
    return define(
        "halves", [q, a], *((tie(q, n) * tie(a, 2 * w.size * u + (n < k) * w.size + w)).sum(u, w) for n, u, w in parts)
    )


@rules.rule
def fitsSigns(v, K, y, p, o, rows, n, most):
    return [equal(v(p, *rows) * v(p, *rows), ONE), equal(2 * y(o, *rows), (v(p, *rows) * K(p, o)).sum(p))], [
        rules.within(y, -most, most)
    ]


class Indexed:
    @cached_property
    def index(self):
        return self.shared(
            "index",
            lambda: SimpleNamespace(
                labels=[], made=[], far=[], granted=[], leaves=[], choices=[], named={}, owed={}
            ),
        )

    def of_index(self, claim):
        """It follows from the definition of the rows."""
        twin, work = on_rows(claim)
        self.because(work.used, [claim], steps=work.steps)
        self.honestly(work.used, [claim], steps=work.steps)
        self.index.owed.setdefault(twin, (claim, below(claim.leaves)))
        return claim

    def honestly(self, *reason, steps):
        pass

    def write_index(self, writer, owners):
        x = self.index
        writer.line(
            (
                x.labels,
                x.made,
                x.far,
                x.granted,
                [],
                0,
                [List(claim.terms) for claim in x.choices[:-1]],
                [0 if side is None else side + 1 for side in owners] * bool(x.choices),
            )
        )

    # The matrices

    @cached_property
    def matrices(self):
        """By their fields. All programs list them in one order."""
        index, found = self.F.engine.index, {}
        for x in getattr(index, "sizes", ()):
            found[x] = SimpleNamespace(
                x=x,
                K=self.shared((x.slots, x.range, x.dealings, x.sides), lambda: self.fixed_matrix(x)),
                sides=[],
                block=Var("block of sums", max(x.sums) // 32),
            )
        for i, (x, side) in enumerate(getattr(index, "sides", ())):
            found[x].sides.append(self.one_side(found[x], side, 4 * i, index.stages(x)))
        for m in found.values():
            X, vs = Var("slot", m.K.shape[0]), (m.sides[0].digits[0], m.sides[0].vs[0], m.sides[0].digits[1])
            m.signs = define(
                "signs",
                [X],
                *((tie(X, s.side * m.x.slots + aff(vs)) * s.sign.at({s.vs[1]: s.digits})).sum(*vs) for s in m.sides),
            )
            m.signs.squared = [
                self.show(
                    equal(m.signs(X) * m.signs(X), ONE),
                    [m.signs, *(s.squared for s in m.sides)],
                    [(self.in_ranges(X, [m.x.slots] * m.x.sides),)],
                )
            ]
            for hashed, d in {m.x.hashed: 2 * matrices.errors(m.x.g), 16: 3 * matrices.errors(m.x.g)}.items():
                if (fact := ("part", m.K, *m.K.shape, hashed, d)) not in self.index.far:
                    self.index.far.append(fact)
                    self.certs.append(
                        (
                            m.K.kind + 2**32 * (16 - hashed),
                            m.K.strings,
                            *m.K.shape,
                            d,
                            m.K.bound,
                            (1012, 1000 << 129) if m.x.certified else (1, 1),
                        )
                    )
        return found

    def fixed_matrix(self, x):
        index, n = self.index, x.sides * x.slots
        K = Leaf("K", (n, x.m), shown=True)
        K.bound = bound = x.sides * max(block << k - 1 for k, block in x.dealings) * (x.range // 2)
        if not (index.labels or self.p.toy):  # All batches list all names.
            index.labels += (
                label_of(y, 2) for y in matrices.ladder("fixed.txt")[: len(matrices.fixed_rows("fixed.txt"))]
            )
        tallest = max(
            y.sides
            for y in self.F.engine.index.sizes
            if (y.slots, y.range, y.dealings) == (x.slots, x.range, x.dealings)
        )  # Only toys share strings.
        label, kind = label_of(x, tallest if self.p.toy else 2), KINDS + len(index.made)
        K.strings, K.kind = label[1], kind
        index.labels += [label] * (label not in index.labels)
        index.made.append((K, index.labels.index(label), ("matrix", kind, K.tops, bound)))
        index.leaves.append(K)
        index.granted += [("even", K, side * x.slots) for side in range(1, x.sides + 1)]
        self.kinds.append((kind, False, x.slots, list(x.dealings), x.range, 1, TRIES, x.sides, [x.slots]))
        return veil(K)

    def one_side(self, m, side, first, stages):
        x, c, run = m.x, self.F.engine.index.commitment, self.F.engine.u_run
        card, col, block, low, owner, q = variables(
            card=self.cards,
            col=x.slots // self.cards,
            block=x.slots // self.cards // run,
            low=run,
            owner=self.cards,
            q=16,
        )
        s = SimpleNamespace(
            side=side,
            first=first,
            vs=(card, col),
            planes=[self.weight(c, first + j) for j in range(4)],
            dealings=[],
            row=2,
        )
        s.sign, s.squared = self.signs_along(col)
        for j, ((k, _), (cube, mix), start) in enumerate(zip(x.dealings, stages, accumulate(x.sums, initial=0))):
            d = SimpleNamespace(
                hi=padded("cube", cube.cells),
                cell=Var("own cube", cube.cells),
                b=padded("block of a dealing", mix.cells),
                owner=owner,
                q=q,
            )
            d.mix = self.gather(
                "mix",
                mix,
                lambda row, j=j, d=d: s.planes[1 + j](owner, row, (d.cell, q)),
                0,
                [owner, d.cell, q],
                d.b,
                HALF,
                L,
            )
            if j:
                d.cube = self.gather(
                    "cube", cube, lambda row: s.planes[0](card, row, col), s.row, [card, col], d.hi, owner, q
                )
                s.row += cube.planes
            else:
                s.split = cell, _, part, _ = (
                    Var("its cube", cube.cells),
                    owner,
                    Var("part", 2**k // self.cards // run),
                    low,
                )
                d.halves = halves(k)(q, (part, card, low))
                d.cube = define(
                    "cube",
                    [card, col, owner, d.hi, q],
                    (tie(col, s.split) * tie(d.hi, cell) * d.halves * s.planes[0](card, 1, col)).sum(cell, part, low),
                )
            d.K = define(
                "K of planes",
                [card, col, HALF, d.b, L],
                (d.cube(card, col, owner, d.cell, q) * d.mix(owner, d.cell, q, HALF, d.b, L)).sum(owner, d.cell, q),
            )
            own = Var("own block", mix.cells)
            drawn = m.K(side * x.slots + aff((block, card, low)), start + aff((HALF, own, L)))
            d.true = self.of_index(
                equal(
                    (tie(m.block, own) * drawn).sum(own),
                    (tie(m.block, d.b) * d.K(card, (block, low), HALF, d.b, L)).sum(d.b),
                )
            )
            d.own, d.column = own, start + aff((HALF, own, L))
            s.dealings.append(d)
        s.digits = block, low
        return s

    def on_signs(self, index):
        """The signs of one period, and the claim that they square to 1."""
        card, col = variables(card=self.cards, col=index.grain)
        leaf = define("signs of a period", [card, col], entry := self.array(index.signs, card=card, col=col))
        self.squared = equal(entry * entry, ONE)
        self.period = leaf, self.show(equal(leaf(card, col) * leaf(card, col), ONE), [leaf, self.squared])

    def on_squared_signs(self, index, coins):
        card, col = variables(card=self.cards, col=index.grain)
        self.join(self.squared, *(self.array(x, card=card, col=col) for x in coins))

    @cache
    def signs_along(self, col):
        (leaf, squared), card = self.period, Var("card", self.cards)
        hi, lo = variables(hi=col.size // leaf.shape[1], lo=leaf.shape[1])
        sign = define("signs", [card, col], (tie(col, (hi, lo)) * leaf(card, lo)).sum(hi, lo))(card, col)
        return sign, self.show_by_parts(equal(sign * sign, ONE), {col: (hi, lo)}, by=[*sign.leaves, squared])

    def gather(self, name, stage, plane, first, sources, cell, part, entry):
        """Its .runs are (first row, variable), for the values and for each digit."""
        digits = [Var(f"digit {n}", 2**bits) for n, bits in enumerate(stage.bits[: len(stage.bits) - bool(part.top)])]
        vs = [value := Var("value", stage.values), *digits, *[part] * bool(part.top)]
        runs = list(zip(accumulate((v.size for v in vs), initial=first), vs))
        leaf = define(
            name,
            [*sources, part, cell, entry],
            (tie(entry, value) * tie(cell, digits[::-1]) * product(plane(at + v) for at, v in runs)).sum(
                value, *digits
            ),
        )
        leaf.runs, leaf.plane, leaf.digits = runs, plane, digits
        return leaf

    # A tick

    @cache
    def check_matrix(self, drawn, x, sides, places, width):
        m, (side, i, P, X, o) = (
            self.matrices[replace(x, width=width)],
            variables(
                side=sides,
                number=sum(places),
                P=sides * sum(places),
                slot=len(drawn) * x.slots,
                o=x.m,
            ),
        )

        def offsets():
            return define(
                "offsets", [Var("only", 1), o], 2 ** (width - 1) * ONE, less_half((m.signs(X) * m.K(X, o)).sum(X))
            )

        K = define("K", [P, o], (tie(P, (side, i)) * m.K(x.slots * side + i, o)).sum(side, i))
        K.fixed, K.signs = (m.K, x.slots, side, i), define(
            "signs", [P], (tie(P, (side, i)) * m.signs(x.slots * side + i)).sum(side, i)
        )
        K.signs.squared = [
            self.show_by_parts(equal(K.signs(P) * K.signs(P), ONE), {P: (side, i)}, by=[K.signs, *m.signs.squared])
        ]
        return K, offsets()

    def signs(self, tick):
        return tick.state.whole_K.signs

    def join_sums(self, tick, claim, pieces, zeta, on_side):
        s, m, f, l = tick.state, self.matrices[tick.wide], tick.zeta, Var("hashed in a block", tick.matrix.hashed)
        halved = [HALF] * (tick.sides == 1)
        ways = [
            (tie(DEALING, j) * tie(m.block, d.own), i, (*halved, d.own, l), d.own, own)
            for j, (d, (_, own, i)) in enumerate(zip(m.sides[0].dealings, s.dealings))
        ]
        fine = Claim(
            (where * piece.terms[n].at({i: vs})).sum(b)
            for n in range(len(pieces[0].terms))
            for piece, (where, i, vs, b, _) in zip(pieces, ways)
        )
        for j, (piece, (_, i, vs, b, _)) in enumerate(zip(pieces, ways)):
            self.show(piece, adding=[(fine, -tie(i, vs).sum(*vs), {DEALING: j, m.block: b})])
        self.holds(fine, adding=[(claim, -where.sum(b), {s.q: own.sub({i: aff(vs)})}) for where, i, vs, b, own in ways])
        coins = [
            self.array(x, half=HALF, j=DEALING, block=m.block, l=l)
            for x in (*[f.halves] * len(halved), f.j, f.block, f.l)
        ]
        zeta = define(
            "zeta",
            [s.q],
            *(
                (where * tie(s.q, own.sub({i: aff(vs)})) * product(coins)).sum(DEALING, m.block, *vs)
                for where, i, vs, _, own in ways
            ),
        )
        s.zeta, s.on_hashed = zeta, (tie(L, l) * on_side.at({s.side: 0 if halved else HALF}) * product(coins)).sum(l)
        terms = self.join(fine, *coins, *[on_side] * (on_side != ONE))
        return zeta(s.q), self.trade(
            terms, [(zeta(s.q) * on_side * t).sum(s.side, s.q) for t in claim.terms], by=[zeta]
        )

    def leave_on_K(self, tick, on_place, total, offsets):
        self.resume(self.wait_for_index(tick, on_place, total, offsets))

    def wait_for_index(self, tick, on_place, total, offsets):
        s, m, (K, on_sum) = tick.state, self.matrices[tick.wide], on_place.reads
        [o], held = on_sum.claim.free, s.held
        _, offsets = self.trade([offsets], [(total() * -t * on_sum(o)).sum(o) for t in s.d.claim.terms[1:]], by=[s.d])
        l = Var("held in a block", 16 - tick.matrix.hashed)
        more = [
            (
                tie(L, tick.matrix.hashed + l)
                * held.weight
                * held.z(held.n, 2 ** log2(l.size) * (DEALING + 4 * aff((m.block, HALF))) + l)
            ).sum(held.n, l)
        ]
        W = define("zeta", [HALF, DEALING, m.block, L], s.on_hashed, *more)
        same = self.show(
            equal(on_sum(o), *by_column(m, W, o)),
            [on_sum, *(x for x in on_sum.reads if x.name == on_sum.name), s.zeta, W],
        )

        point, P = self.at_u(tick, (yield "reduced", tick.u.buffer)), s.variables[0]
        [term] = self.trade(self.held(on_place), [(K.signs(P) * on_place(P) * point(P)).sum(P)], by=[point])
        (card, col), (block, low), (side, used) = m.sides[0].vs, m.sides[0].digits, point.high.claim.free
        on_high = [(tie(col, (used, low)) * point.high(side, used) * point.low((card, low))).sum(used, low)]
        a = define("a", [side, card, col], *on_high, less_half(total()))
        on_side = [(a(x.side, *x.vs) * x.sign).at({col: x.digits}) for x in m.sides[: side.size]]
        new = [
            (w * m.K(n * m.x.slots + aff((block, card, low)), o) * on_sum(o)).sum(block, card, low, o)
            for n, w in enumerate(on_side)
        ]
        old = self.trade([term, offsets], new, by=[on_place, K, K.signs, m.signs, point.apart, a])
        adding = [
            (d.true, -(w * W(HALF, j, m.block, L)).sum(*d.true.free))
            for x, w in zip(m.sides, on_side)
            for j, d in enumerate(x.dealings)
        ]
        self.matrix_term((yield "index_term", tick.u)["t"], a, W, old, [same], adding)

    # Terms

    @cached_property
    def on_index(self):
        """By the planner's term."""
        return {}

    def matrix_term(self, t, a, W, old, by, adding=()):
        """Trades old terms for the sum of a(side, card, col) x the signed matrix x W(half, dealing, block, l)."""
        m, b, terms = self.matrices[t.x], padded("any block", self.matrices[t.x].block.size), []
        for s in m.sides[: a.shape[0]]:
            terms += [
                (tie(DEALING, j) * tie(b, d.b) * a(s.side, *s.vs) * s.sign * d.K(*s.vs, HALF, d.b, L)).sum(*s.vs, d.b)
                for j, d in enumerate(s.dealings)
            ]
        vs = HALF, DEALING, b, L
        g, wide = define("a K", vs, *terms), veil(
            define("zeta", vs, (tie(b, m.block) * W(HALF, DEALING, m.block, L)).sum(m.block))
        )
        self.on_index[id(t)] = SimpleNamespace(
            a=a,
            g=g,
            W=wide,
            vs=vs,
            old=self.trade(old, [(wide(*vs) * g(*vs)).sum(*vs)], by=[g, wide, *by], adding=adding),
        )

    # The four sum-checks

    def on_index_sums(self, terms):
        for t, x in ((t, self.on_index[id(t)]) for t in terms):
            x.part = self.summand(
                t.s, dict(zip(("half", "j", "block", "l"), x.vs)), [], [x.W(*x.vs), x.g(*x.vs)], old=x.old
            )
        note = yield "index_signs", terms
        new, by, sides = [], [], []
        for x in map(self.on_index.get, map(id, terms)):
            self.unfold(x.part.terms[:1], x.W)
        for own in note["sides"]:
            s, xs = self.matrices[own.x].sides[own.side], [self.on_index[id(t)] for t in own.terms]
            A = define("A", s.vs, *(x.part.coefs[1] * x.a(s.side, *s.vs) for x in xs))
            s.A, (part, b) = veil(define("A", s.vs, A(*s.vs))), (xs[0].part, xs[0].vs[2])
            s.on_sums = [part.eq(DEALING).at({DEALING: j}) * part.eq(HALF, b, L).at({b: d.b}) for j, d in enumerate(s.dealings)]
            s.column = define(
                "column",
                s.vs,
                *((w * d.K(*s.vs, HALF, d.b, L)).sum(HALF, d.b, L) for w, d in zip(s.on_sums, s.dealings)),
            )
            new.append((s.A(*s.vs) * s.sign * s.column(*s.vs)).sum(*s.vs))
            by += s.A, A, s.column, *(x.g for x in xs)
            sides.append((own, s, part, b))
        self.trade([self.on_index.pop(id(t)).part.terms[1] for t in terms], new, by=dict.fromkeys(by))
        for (own, s, *_), old in zip(sides, new):
            s.parted = self.summand(
                own.parted, dict(zip(("card", "col"), s.vs)), [], [s.A(*s.vs), s.sign, s.column(*s.vs)], old=[old]
            )
        yield sides[-1][0].parted
        firsts = {}
        for own, s, part, b in sides:
            self.unfold(s.parted.terms[:1], s.A)
            self.claim_signs(s, own.high.axes["hi"])
            s.more = [veil(define("eq on places", s.vs, s.parted.eq(*s.vs)))(*s.vs)]
            new, by = [], [s.column, *s.more[0].leaves]
            for j, (w, d) in enumerate(zip(s.on_sums, s.dealings)):
                d.Z = define(
                    "first sums", vs := [d.owner, d.hi, d.q], (product(s.more) * d.cube(*s.vs, *vs)).sum(*s.vs)
                )
                new.append(
                    (
                        s.parted.coefs[2] * w * d.Z(d.owner, d.cell, d.q) * d.mix(d.owner, d.cell, d.q, HALF, d.b, L)
                    ).sum(d.owner, d.cell, d.q, HALF, d.b, L)
                )
                coef = s.parted.coefs[2] * part.eq(DEALING).at({DEALING: j})
                firsts[own.first, j] = s, d, new[-1], self.tables_of(d.mix, part, coef, b, HALF, L)
                by += d.Z, d.K
            self.trade(s.parted.terms[2:], new, by=by)
        note = yield "first_sums", terms
        for key, (s, d, old, (tables, how)) in firsts.items():
            runs = [
                define(
                    "run", vs := [d.owner, d.hi, d.q], (tie(d.hi, d.cell) * table * d.mix.plane(at + v)).sum(d.cell, v)
                )
                for table, (at, v) in zip(tables, d.mix.runs)
            ]
            d.part = self.summand(
                note["summands"][key],
                dict(card=d.owner, hi=d.hi, q=d.q),
                [],
                [x(*vs) for x in (d.Z, *runs)],
                old=[old],
                by=[d.mix, *runs, *how],
            )
            d.runs = runs
        note, c = (yield "index_places", terms), self.F.engine.index.commitment
        for (first, j), (s, d, _, (tables, _)) in firsts.items():
            row, col = variables(row=s.planes[1 + j].shape[1], col=16 * d.cell.size)
            on_row, on_col = self.on_planes(row, d.mix, tables, d.part.coefs[1:]), eq_leaf(
                d.part.coins(d.q) + d.part.coins(d.hi), col.size
            )
            on_row = define("on planes", [row], *on_row)
            self.claim_rows(
                c,
                first + 1 + j,
                on_row(row) * d.part.eq(d.owner),
                on_col(col),
                d.part.terms[1:],
                (d.owner, row, col),
                by=[on_row, on_col, *d.runs, *d.part.eq(d.hi, d.q).leaves],
            )
        steps = [self.over_places(self.matrices[own.x].sides[own.side], own) for own in note["sides"]]
        for step in steps:
            last = next(step)
        yield last
        for step in steps:
            next(step, None)

    def claim_signs(self, s, periods):
        (card, col), ks = s.vs, s.parted.coins(s.vs[1])
        hi, lo = variables(hi=periods, lo=col.size // periods)
        on_low, on_high = eq_at(ks, lo), eq_at(ks[log2(lo.size) :], hi)
        total = define("on periods", [], (s.parted.coefs[1] * on_high).sum(hi))
        entry = self.array(self.F.engine.index.signs, card=card, col=lo)
        by = [total, *s.sign.leaves, self.period[0], *product([on_low, on_high, s.parted.eq(col)]).leaves]
        self.trade(
            s.parted.terms[1:2], [(total() * s.parted.eq(card) * on_low * entry).sum(card, lo)], by=[*dict.fromkeys(by)]
        )

    def tables_of(self, gather, part, coef, cell, on_part, entry):
        """The weights on each run of planes, and equations that give them from eq on the cell."""
        ks, ends, (_, value) = (
            part.coins(cell),
            list(accumulate((log2(v.size) for v in gather.digits), initial=0)),
            gather.runs[0],
        )
        on_digits, fewer = [eq_at(ks[at:], v) for at, v in zip(ends, gather.digits)], (
            eq_leaf(ks[ends[-1] :], 1)(0) if ks[ends[-1] :] else ONE
        )
        first = define("on values", [value], coef * fewer * part.eq(entry).at({entry: value}))
        whole, apart = part.eq(cell).at({cell: gather.digits[::-1]}), product([fewer, *on_digits])
        how = [self.show(equal(whole, apart), whole.leaves + apart.leaves)] if whole != apart else []
        return [first(value), *on_digits, *[part.eq(on_part)] * bool(on_part.top)], [first, *how]

    def on_planes(self, row, gather, tables, coefs):
        return [
            (tie(row, at + v) * coef * table).sum(v)
            for (at, v), coef, table in zip(gather.runs, coefs, tables, strict=True)
        ]

    def over_places(self, s, own):
        (card, col), (first, *others), n, parts, tables = s.vs, s.dealings, len(s.more), [], []
        cell, owner, part, low = s.split
        value = Var("value", own.stages[0][0].values)
        on_address = define(
            "on addresses",
            [card, part, low],
            (first.part.coefs[0] * (first.part.eq(first.q) * first.halves).at({first.q: value})).sum(value),
        )
        public = [first.part.eq(first.hi).at({first.hi: cell}), first.part.eq(owner), on_address(card, part, low)]
        parts.append(
            self.summand(
                own.summands[0],
                dict(card=card, hi=cell, owner=owner, run=part, lo=low),
                public,
                [t.at({col: s.split}) for t in (*s.more, s.planes[0](card, 1, col))],
                old=first.part.terms[:1],
                by=[first.Z, first.cube, on_address, *first.halves.leaves],
            )
        )
        by = parts[0].dims[:]
        for d, summand in zip(others, own.summands[1:]):
            weights, how = self.tables_of(d.cube, d.part, d.part.coefs[0], d.hi, d.owner, d.q)
            d.runs = [
                define("run", s.vs, (table * d.cube.plane(at + v)).sum(v))
                for table, (at, v) in zip(weights, d.cube.runs)
            ]
            parts.append(
                self.summand(
                    summand,
                    dict(card=card, col=col),
                    [],
                    [*s.more, *(x(*s.vs) for x in d.runs)],
                    old=d.part.terms[:1],
                    by=[d.Z, d.cube, *d.runs, *how],
                )
            )
            tables.append(weights)
        hi, lo, row = variables(hi=own.high.axes["hi"], lo=col.size // own.high.axes["hi"], row=s.planes[0].shape[1])
        yield own.summands[0]

        self.unfold([x.terms[0] for x in parts], *s.more[0].leaves)
        on_row = define(
            "on planes",
            [row],
            tie(row, 1) * parts[0].coefs[-1],
            *(t for d, x, w in zip(others, parts[1:], tables) for t in self.on_planes(row, d.cube, w, x.coefs[n:])),
        )
        ks, old = parts[1].coins(col), [t for x in parts for t in x.terms[n:]]
        on_low, on_high = eq_at(ks, lo), eq_at(ks[log2(lo.size) :], hi)
        by = [
            on_row,
            *(x for d in others for x in d.runs),
            *product([on_low, on_high, parts[0].eq(*s.split), parts[1].eq(col)]).leaves,
        ]
        self.claim_rows(
            self.F.engine.index.commitment,
            s.first,
            on_row(row) * on_high * parts[0].eq(card),
            on_low,
            old,
            (card, (row, hi), lo),
            hi.size,
            by=dict.fromkeys(by),
        )


def by_column(m, W, o):
    return [(tie(o, d.column) * W(HALF, j, d.own, L)).sum(HALF, d.own, L) for j, d in enumerate(m.sides[0].dealings)]


def less_half(term):
    return PRIME // 2 * term
