# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Terms that wait on the draws, and their closing (spec/PROTOCOL.md, section 10)."""

from functools import cache, cached_property, partial
from itertools import batched
from math import prod

from plan.moves.algebra import Work
from plan.moves.syntax import ONE, Claim, Var, aff, bit, clear, define, equal, product, tie, variables, veil
from plan.moves.tensors import leaves_of
from plan.program import Array, log2

FAN = 16


def named(axes):
    return {axis: Var(axis, n) for axis, n in axes.items() if n > 1}


def address(part, index, **axes):
    """Of an entry of part(an array on these axes)."""
    view = part(Array(None, axes))
    return (
        sum((aff(index.get(axis, 0)) * stride for axis, stride in view.strides.items()), aff(view.offset)).normal(),
        view.axes,
    )


class Shadow:
    """Stands for a public array in plan/draws.py. entry(index by axis) is a Term."""

    is_run = True

    def __init__(self, p, axes, entry=None, buffer=None):
        self.p, self.axes, self.entry, self.size, self.buffer = p, dict(axes), entry, prod(axes.values()), buffer

    def split(self, axis, /, **sizes):
        return self.substitute(
            axis, **{a: (n, prod([*sizes.values()][i + 1 :])) for i, (a, n) in enumerate(sizes.items())}
        )

    def substitute(self, axis, start=0, /, **new):
        def entry(index):
            return self.entry(
                index
                | {
                    axis: sum(
                        (step * aff(index.get(a, 0)) for a, (n, step) in new.items() if n > 1), aff(start)
                    ).normal()
                }
            )

        sizes = {a: n for a, (n, _) in new.items()}
        return Shadow(
            self.p,
            {a: n for old, m in self.axes.items() for a, n in (sizes if old == axis else {old: m}).items()},
            entry,
            self.buffer,
        )

    def at(self, /, **fixed):
        return Shadow(
            self.p,
            {a: n for a, n in self.axes.items() if a not in fixed},
            lambda index: self.entry(index | fixed),
            self.buffer,
        )

    def rename(self, /, **names):
        return Shadow(
            self.p,
            {names.get(a, a): n for a, n in self.axes.items()},
            lambda index: self.entry(index | {a: index.get(b, 0) for a, b in names.items()}),
            self.buffer,
        )

    def reshape(self, /, **axes):
        """The last axis takes the place of those that are left out."""
        *others, last = axes
        gone = named({a: n for a, n in self.axes.items() if a not in others})
        if len(gone) < 2:
            return Shadow(
                self.p, axes, lambda index: self.entry(index | dict.fromkeys(gone, index.get(last, 0))), self.buffer
            )
        self.p.joins += last != "a"
        own = named({a: axes[a] for a in others}) | {last: Var("joined", axes[last])}
        return self.p.leaf(axes, own, (tie(own[last], vs := tuple(gone.values())) * self.entry(own | gone)).sum(*vs))

    def take(self, axis, listed):
        """The list wraps short groups."""
        (i, w, a), own = self.p.wrapping.claim.free, named(axes := self.axes | listed)
        return self.p.leaf(
            axes, own, (tie(own[axis], (i, w)) * self.p.wrapping(i, w, a) * self.entry(own | {axis: a})).sum(i, w, a)
        )


class Shadows:
    """Stands for the program. Its .made unfold all that it has made."""

    def __init__(self, cards, wrapping=None):
        self.cards, self.wrapping, self.made, self.joins = cards, wrapping, [], 0

    def leaf(self, axes, own, *terms):
        self.made.append(leaf := define("weights on draws", own.values(), *terms))
        return Shadow(self, axes, lambda index: leaf(*(index.get(axis, 0) for axis in own)))

    def field(self, name, /, **axes):
        return Shadow(self, axes)

    def filled(self, array):
        return Shadow(self, {axis: int(n) for axis, n in array.axes.items()}, array.entry)

    def const(self, x, kind=None, /, **axes):
        return axes if kind else Shadow(self, {}, lambda index: x * ONE)

    def sum(self, out, *arrays):
        own, every = named(out.axes), named({axis: n for a in arrays for axis, n in a.axes.items()})
        return self.leaf(
            out.axes,
            own,
            product(a.entry(every) for a in arrays).sum(*(v for axis, v in every.items() if axis not in own)),
        )


class Waiting:
    waited = ONE  # what a late term has gained since

    @cached_property
    def bytes(self):
        """By toss, the one-hot on (byte, its low bits)."""
        return {}

    @cached_property
    def waits_on_u(self):
        return {}

    @cached_property
    def uses(self):
        """By a Use's part: its weights and its table."""
        return {}

    def used(self, use, weights, table):
        """Returns its term."""
        self.uses[use.part] = weights, table
        index = self.index_of(use)
        high, low = variables(high=use.toss.width // use.toss.g, offset=use.toss.g)
        return (self.beside(use, index, (high, low)) * table.entry(index | {"offset": low})).sum(
            *index.values(), high, low
        )

    def beside(self, use, index, digit):
        return product(
            [
                *(w.entry(index) for w in self.uses[use.part][0]),
                self.at_byte(use, index, lambda byte: self.bytes[use.toss](byte, digit)),
            ]
        )

    def index_of(self, use):
        index = named(address(use.part, {}, i=use.toss.n)[1])
        weights, table = self.uses.get(
            use.part, ((), None)
        )  # a bridge (plan/copies.py) on the table or its weights is summed with the rest
        more = {
            axis: n
            for a in (*weights, *[table] * bool(table))
            for axis, n in a.axes.items()
            if axis not in index and axis != "offset"
        }
        return index | named(more)

    def at_byte(self, use, index, entry):
        return entry(address(use.part, index, i=use.toss.n)[0])

    def unpicked(self, use):
        return ONE, []

    # Where they come from

    def on_waits(self, term, parts):
        self.trade(
            [self.term(term)],
            list(map(self.term, parts)),
            by=self.folded(term.factors, parts) + [self.twice[x] for x in leaves_of(parts) if x in self.twice],
        )

    def on_use(self, use, draw, arrays, axes):
        self.last_use = use, draw, arrays, axes

    def take_use(self, old, entries, by):
        """entries(index) are the Terms for the arrays of the last note "use"."""
        from plan.moves.lots import wrapping

        use, draw, arrays, axes = self.last_use
        switch, more = self.unpicked(use)
        entries, by = entries + [lambda _: switch] * (switch != ONE), [*by, *more]
        p, n = Shadows(self.cards, wrapping(draw.table.shape[1], draw.toss.g)), self.cards // draw.toss.tick.sides

        def plain(index):
            return {axis[4:]: x for axis, x in index.items() if axis[:4] == "its "} | {
                "card": n * aff(index.get("side", 0)) + index.get("card", 0)
            }

        weights, table, _ = draw.parted(
            p,
            [
                Shadow(p, a.axes, lambda index, entry=entry: entry(plain(index)))
                for a, entry in zip(arrays, entries, strict=True)
            ],
            *axes,
        )
        assert table.axes == use.table.axes
        if self.waited * switch != ONE:
            old, table = self.waited.inside(old), Shadow(
                p, table.axes, lambda index, entry=table.entry, factor=self.waited * switch: factor * entry(index)
            )
        self.to_bytes(
            old,
            self.used(use, weights, table),
            draw,
            [*p.made, *by],
            p.joins > 1 or self.F.engine.settings.chunks_apart,
        )

    def to_bytes(self, old, new, draw, by, unsure):
        picks, *whole = self.by_bytes(self.picks[draw.table])
        if unsure:  # The copy's and the source's digits of a chunk may not nest, and the byte may follow either.
            try:
                Work([old, -new], [*by, picks, *whole]).finish(())
            except ValueError:
                picks = self.by_source(picks)
        self.trade([old], [new], by=[*by, picks, *whole])

    @cache
    def by_source(self, picks):
        entry, t = picks.terms
        chunk, digits = t.fs[1].args
        return self.show(
            Claim([entry, t._replace(fs=(*t.fs[:-1], t.fs[-1].sub({chunk.alone: digits})))]), adding=[(picks, -ONE)]
        )

    def on_use_of_term(self, term, renamed, factors, identity):
        if identity:
            self.meanings[identity] = lambda *index: tie(
                *(
                    address(lambda a: a, dict(zip(identity.axes, index)), **{axis: axis.size for axis in axes})[0]
                    for axes in (identity.source, identity.target)
                )
            )
        entries = [
            lambda index, f=f: self.factor(f[0], [index.get("card" if v.is_card else str(v), 0) for v in f[1]])
            for f in factors
        ]
        self.take_use(self.term(term), entries, self.folded(factors, [renamed]))

    def on_uses_of_u(self, toss, main, short):
        """All groups count as whole at first, and 'short' has a Use for each table whose last groups aren't."""
        from plan.moves.lots import wrapping

        D, g, p, point = self.bytes[toss], toss.g, Shadows(self.cards), self.waits_on_u[toss][0][2]
        (b, h, w), plain, mended, on_bytes = variables(byte=toss.n, high=toss.width // g, offset=g), [], {}, []
        for term, C, _, draws in self.waits_on_u.pop(toss):
            new, cover, by = [], [], [C]
            for draw, coin, on_place in draws:
                t, W = draw.table, wrapping(draw.table.shape[1], g)
                v, (k, i) = self.axes(t, True), variables(again=toss.times, group=draw.axes["group"])
                byte, weight = address(draw.part, dict(again=k, chunk=(v.j1, v.j2), group=i, side=v.side), i=toss.n)[
                    0
                ], coin * on_place(draw.first + aff((v.j1, v.j2, k, i)))
                on_bytes.append((tie(b, byte) * weight).sum(v.side, v.j1, v.j2, k, i))
                whole, vs = weight * D(byte, (h, w)), (v.side, v.j1, v.j2, k, h, w)
                plain.append((whole * point(self.number_of(t, aff((i, w))))).sum(*vs, i))
                new.append(plain[-1])
                if t in short:
                    turns, rest = W.ways[-1][2:]
                    mended[t] = [
                        (whole.at({i: i.top}) * x).sum(*vs)
                        for x in (
                            (tie(w, (turns, rest)) * point(self.number_of(t, rest, g * i.top))).sum(turns, rest),
                            -point(self.number_of(t, w, g * i.top)),
                        )
                    ]
                    new += mended[t]
                    cover += [(self.in_ranges(i, [i.top, 1]), plain[-1])] if i.top else []
                by += self.by_bytes(self.picks[t])[0], W
            self.trade([term], new, by=dict.fromkeys(by), adding=cover)
        on_copies = define("weights of copies", [b], *on_bytes)

        def of_copies(use):
            return Shadow(p, {}, lambda index: on_copies(address(use.part, index, i=toss.n)[0]))

        side, block = point.high.claim.free
        k, any_block = variables(again=toss.times, any_block=main.weights[1].axes["block"])
        high = p.leaf(
            {}, dict(block=any_block, side=side), (tie(any_block, (k, block)) * point.high(side, block)).sum(k, block)
        )
        low = Shadow(p, {}, lambda index: point.low(g * aff(index.get("group", 0)) + index["offset"]))
        every = k, (q := Var("any group", toss.axes["group"])), side
        plain = self.trade(
            plain, [(on_copies(every) * D(every, (h, w)) * point((side, q, w))).sum(*every, h, w)], by=[on_copies]
        )
        self.trade(plain, [self.used(main, [of_copies(main), high], low)], by=[point.apart, *p.made])
        for t, use in short.items():
            first, (turns, rest) = t.shape[1] % toss.run // g * g, wrapping(t.shape[1], g).ways[-1][2:]
            table = p.leaf(
                {},
                dict(offset=w),
                (tie(w, (turns, rest)) * point.low(first + rest)).sum(turns, rest),
                -point.low(first + w),
            )
            last = Shadow(
                p,
                {},
                lambda x, t=t: point.high(
                    x.get("side", 0),
                    t.first // toss.run
                    + t.blocks * (t.shape[2] * aff(x.get("j1", 0)) + x.get("j2", 0))
                    + (t.blocks - 1),
                ),
            )
            self.trade(
                mended[t], [self.used(use, [last, of_copies(use)], table)], by=[on_copies, point.apart, p.made[-1]]
            )

    # The closing

    def stacked_rows(self, pieces, row, digit):
        """A leaf on (row, digit) from (first row, a leaf on its own rows). Returns it, and for each piece the claim that it lies there."""
        groups = list(batched(pieces, FAN ** (log2(len(pieces)) - 1 >> 2) if pieces[FAN:] else 1))
        below = [
            (
                self.stacked_rows(
                    [(first - own[0][0], x) for first, x in own],
                    Var("row", own[-1][0] + own[-1][1].shape[0] - own[0][0]),
                    digit,
                )
                if own[1:]
                else (own[0][1], [None])
            )
            for own in groups
        ]
        parts = [(own[0][0] + r, x(r, digit), r) for own, (x, _) in zip(groups, below) for r in [Var("r", x.shape[0])]]
        leaf, claims = define("tables of draws", [row, digit], *((tie(row, at) * x).sum(r) for at, x, r in parts)), []
        for (at, x, _), own, (_, inner) in zip(parts, groups, below):
            there = self.show(equal(leaf(at, digit), x), [leaf])
            claims += [
                self.show(equal(leaf(first + r, digit), y(r, digit)), [there, claim]) if claim else there
                for (first, y), claim in zip(own, inner)
                for r in [Var("r", y.shape[0])]
            ]
        return leaf, claims

    def on_over_digits(self, s, laid):
        (row, digit), pieces, found = variables(row=s.sizes["row"], digit=s.sizes["digit"]), [], []
        for use, rows in laid:
            index, (high, low) = self.index_of(use), variables(high=digit.size // use.toss.g, offset=use.toss.g)
            at, tied = address(rows, index, row=row.size)
            r, vs = Var("its row", prod(tied.values())), [*named(tied).values(), high, low]
            entry = (
                tie(r, at._replace(c=0))
                * tie(digit, (high, low))
                * self.uses[use.part][1].entry(index | {"offset": low})
            )
            pieces.append((at.c, define("table of a draw", [r, digit], entry.sum(*vs))))
            found.append((use, index, at))
        T, claims = self.stacked_rows(pieces, row, digit)
        old = [
            self.trade(
                [self.used(use, *self.uses[use.part])],
                [(T(at, digit) * self.beside(use, index, digit)).sum(*index.values(), digit)],
                by=[claim, piece],
            )[0]
            for (use, index, at), claim, (_, piece) in zip(found, claims, pieces)
        ]
        H = veil(
            define(
                "by digit",
                [row, digit],
                *((tie(row, at) * self.beside(use, index, digit)).sum(*index.values()) for use, index, at in found),
            )
        )
        part = self.summand(s, dict(row=row, digit=digit), [T(row, digit)], [H(row, digit)], old=old, by=[H])

        note = yield "over_bytes", s
        on_rows, at_y, factors = (
            define("on rows", [row], part.coefs[0] * part.eq(row)),
            {},
            {toss: [] for toss in note["summands"]},
        )
        for toss in factors:
            at_y[toss] = define(
                "bytes at a point", [b := Var("byte", toss.n)], (part.eq(digit) * self.bytes[toss](b, digit)).sum(digit)
            )
        for (use, index, at), (_, rows) in zip(found, laid):
            shadows = self.uses.pop(use.part)[0]
            weights, on_byte = [*(w.entry(index) for w in shadows), on_rows(at)], self.at_byte(
                use, index, partial(tie, Var("byte", use.toss.n))
            )
            factors[use.toss].append(
                (
                    use if use.paged else use.part == use.toss.blocks,
                    index,
                    on_byte,
                    weights,
                    (product(weights) * self.at_byte(use, index, at_y[use.toss])).sum(*index.values()),
                )
            )
        self.trade(part.terms, [x[-1] for own in factors.values() for x in own], by=[H, on_rows, *at_y.values()])
        parts, hidden = [], []
        for toss, (first, *others) in note["summands"].items():
            dims = dict(zip(("i", "card"), variables(i=toss.n // self.cards, card=self.cards)))
            vs, b, scattered = tuple(dims.values()), Var("byte", toss.n), [x for x in factors[toss] if not x[0]]
            total = define(
                "weights on bytes",
                [b],
                *((byte * product(weights)).sum(*index.values()) for _, index, byte, weights, _ in scattered),
            )
            parts.append(
                (
                    toss,
                    vs,
                    self.summand(
                        first, dims, [total(vs)], [at_y[toss](vs)], old=[x[-1] for x in scattered], by=[total]
                    ),
                )
            )
            if masked := [x for x in factors[toss] if type(x[0]) is not bool]:
                total = define(
                    "weights on bytes",
                    [b],
                    *((byte * product(weights)).sum(*index.values()) for _, index, byte, weights, _ in masked),
                )
                parts.append(
                    (
                        toss,
                        vs,
                        self.summand(
                            others.pop(), dims, [], [at_y[toss](vs), total(vs)], old=[x[-1] for x in masked], by=[total]
                        ),
                    )
                )
                hidden.append(
                    (toss, parts[-1][2], total, vs, [(use, index, weights) for use, index, _, weights, _ in masked])
                )
            for other, (_, index, byte, (on_copies, *more), term) in zip(
                others, (x for x in factors[toss] if x[0] is True), strict=True
            ):
                on_u = define("weights on bytes", [b], (byte * product(more)).sum(*index.values()))
                parts.append(
                    (
                        toss,
                        vs,
                        self.summand(
                            other, dims, [on_copies.leaves[0](vs), on_u(vs)], [at_y[toss](vs)], old=[term], by=[on_u]
                        ),
                    )
                )

        buffer, segment, terms = (yield "cleared", s)["values"].buffer, Var("segment", len(factors)), {}
        for toss, vs, x in parts:
            ks, b = [k for v in vs[::-1] for k in x.coins(v)], Var("byte", toss.n)
            bits = product(
                [
                    *(bit(k, n, b) for n, k in enumerate(ks)),
                    *(bit(k, n, digit) for n, k in enumerate(part.coins(digit))),
                ]
            )
            entry = -D.claim.terms[1] if (D := self.bytes[toss]).claim else D(b, digit)
            terms[toss] = self.shared(
                term := (bits * entry).sum(b, digit), lambda: define("a draw at the point", [], term)
            )
        values = self.shared(
            tuple(terms.values()),
            lambda: clear(
                "draws at the point", [segment], *(tie(segment, n) * x() for n, x in enumerate(terms.values()))
            ),
        )
        self.feeds(buffer, values)
        for toss, vs, x in parts:
            same = self.show(equal(values([*terms].index(toss)), terms[toss]()), [values])
            self.trade(
                x.terms[:1],
                [x.coefs[0] * same.terms[0]],
                by=[
                    same,
                    terms[toss],
                    at_y[toss],
                    *(x.eq(*vs) * part.eq(digit)).leaves,
                    *[D for D in [self.bytes[toss]] if D.claim],
                ],
            )
        for x in hidden:
            self.hidden_bytes(*x)
