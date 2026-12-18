# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The tests of whole numbers under short coins (spec/PROTOCOL.md, section 6)."""

from collections import namedtuple
from functools import cache, partial
from itertools import accumulate
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.descent import entry_of
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    ONE,
    Aff,
    Claim,
    List,
    Term,
    Var,
    aff,
    clear,
    define,
    equal,
    some,
    tie,
    variables,
    veil,
    volume,
)
from plan.moves.weights import eq_at
from plan.program import log2
from plan.wholes import GROUPS, LENGTHS, WIDTHS

Tier = namedtuple("Tier", "ks vs pool first slides")
Strand = namedtuple("Strand", "y axes tiers")
Sieve = namedtuple("Sieve", "ring vs all lo hi")
fed, shared = cache(clear), cache(define)  # one leaf for all branches


def tier(ks, vs, pool, first, *slides):
    """A slide is a stride and a variable, and in a window the digit that is added to it."""
    return Tier(List(ks), List(vs), pool, first, List((m, v, some(*j or [None])) for m, v, *j in slides if v.top))


def in_radix(*vs):
    return aff(vs).ms


def tap(r):
    return r.pool(Aff(r.first, tuple(x for m, v, j in r.slides for x in [(m, v)] + [(m, j[1])] * (j != "none"))))


def summed(c):
    def term(s):
        fs = [*map(tap, s.tiers[::-1]), s.y(*s.axes)]
        fs[:0] = [tie(c.vs, aff(s.tiers[0].ks) + (aff(s.tiers[1].ks) + aff(s.tiers[2].ks)))] * c.ring
        return Term(1, tuple(v for r in s.tiers[::-1] for v in r.vs), tuple(x.fs[0] for x in fs))

    return list(map(term, c.all))


@rules.rule
def bySieve(c, Z, zs):
    reach = [c.hi - c.lo << len(s.tiers) - 1 for s in c.all]
    return [equal(Z(*zs), *summed(c)), rules.within(Z, c.lo, c.hi)], [
        rules.within(s.y, -R, R) for s, R in zip(c.all, reach)
    ]


@rules.rule
def byPowers(D, x, h, vs):
    return [Claim([(D(h, *vs) * x.power(h, 0)).sum(h)])], [equal(D(h, *vs))]


def bits_of(word, n):
    return tuple(Var(f"{word} bit {b}", 2) for b in reversed(range(n)))


G, K2, K3, K4, LANE = variables(group=GROUPS, k2=WIDTHS[1], k3=WIDTHS[2], k4=WIDTHS[3], lane=32)
OF_G, OF_K1, OF_A, OF_LANE = map(bits_of, ("group", "k1", "a", "lane"), (4, 3, 2, 5))
OF_K3, OF_K4 = ((Var(f"{word} div 4", 3), *bits_of(word, 2)) for word in ("k3", "k4"))


def windows(ks, js, pitch=1):
    return [(pitch * 3 ** (len(js) - 1 - b), k, j) for b, (k, j) in enumerate(zip(ks, js, strict=True))]


def run_of(slides):
    return sum((m * v for m, *vs in slides for v in vs), aff(0))


def panes(ks, js, pitch=1):
    return [(729 * pitch, ks[0]), *windows(OF_G + ks[1:], js, pitch)]


class Sieves:
    def pool(self, source):
        """The bits of a line's bytes."""
        n = 8 * source.buffer.n
        return veil(self.made("pool", [n], self.strings(source), ("bits", [n - 1])))

    def sieve(self, ring, vs, strands, width, Z, zs, **how):
        """Returns the strands' debts."""
        c = Sieve(ring, List(vs), List(strands), -(2 ** (width - 1)), 2 ** (width - 1))
        if strands:
            self.watch(strands[0].tiers[0].pool.round, "luck", "sieve", c)
            return self.infer(bySieve(c, Z, zs), **how)
        return []

    def stated(self, words, width, zs, groups, terms):
        """Returns the words as a leaf on zs, of which groups(card, left, k) are the digits, and the claim that they are these terms."""
        index = dict(zip(("card", "left", "k"), variables(card=self.cards, **words.axes)))
        digits = groups(*index.values())
        apart = [(z, own) for z, own in zip(zs, digits) if [z] != own]
        around = Term(1, tuple(v for _, own in apart for v in own), tuple(tie(*x).fs[0] for x in apart))
        Z = define("stated sums", zs, around.inside(self.array(words, index)))
        Z.around = around
        self.resume(self.sums_have_width(words, width, index, Z, digits, claim := equal(Z(*zs), *terms)))
        return Z, claim

    def sums_have_width(self, words, width, index, Z, digits, claim):
        fill = self.sieved(words, index, Z, digits, claim, width)
        self.sieved_bits(fill, *(yield from self.has_width(words, width, Z, index["k"], digits)))

    # Tensors

    def on_ring(self, tensors, parts, short, sums, b, x, on_card, cuts, weighed):
        card, h, *ks = variables(card=self.cards, power=sum(LENGTHS), **{f"coefficient {n}": n for n in LENGTHS})
        pools, point = list(map(self.pool, b)), self.made("point", [2], self.coin_name(x), ("points",))
        at_x = [
            self.feeds(
                a.buffer, fed("polynomials at x", (i := Var("i", a.size),), (B((i, k)) * point.power(k, 0)).sum(k))
            )
            for a, B, k in zip(weighed, pools, ks)
        ]
        powers, coin, found = define("powers", [h], point.power(h, 0)), self.array(on_card, card=card), []
        for a, (high, low, columns), cut in zip(tensors, parts, cuts):
            own, rows, rest, columns = self.vars(a.axes[:1]), self.vars(high), self.vars(low or ()), self.vars(columns)
            part, run, i = variables(part=cut.parts, its_run=cut.share, in_run=short)
            y, on_part = SimpleNamespace(
                a=a, reach=cut.reach, layers=[define("whole", self.vars(a.axes), *self.tensor(a))]
            ), (self.array(sums[cut.reach][2], part=part) if cut.reach else ONE)
            if low is None or part.top:  # Its rows are cut anew, and padded.
                digits = part, run, *[i] * (low is None)
                flat, wide = variables(flat_row=volume(rows), wide_row=volume(digits))
                for v, inner in (flat, rows), (wide, (flat,)):
                    y.layers.append(
                        define(
                            "whole",
                            [*own, v, *rest, *columns],
                            (tie(v, inner) * y.layers[-1](*own, *inner, *rest, *columns)).sum(*inner),
                        )
                    )
                y.entry, high, summed_over, low, axes = (
                    y.layers[-1](*own, rows, *rest, *columns),
                    digits[:2],
                    (run,),
                    digits[2:] + rest,
                    [digits, *([v] for v in rest + columns)],
                )
                on_high = tie(rows, digits) * on_part * at_x[2](cut.first + aff(high))
                y.weights = (
                    [(on_high * at_x[1](i)).sum(*digits), ONE] if digits[2:] else [on_high.sum(*digits), at_x[1](low)]
                )
            else:
                high, summed_over, low, axes = rows, rows, rest, [[v] for v in self.vars(a.axes[1:])]
                y.weights = [on_part * at_x[2](cut.first + aff(high)), at_x[1](low)]
            y.weights.append(at_x[0](columns))
            tiers = [
                tier([k], [*vs, k], B, start * k.size, *in_radix(*read, k))
                for k, vs, read, B, start in zip(
                    ks, (columns, low, summed_over), (columns, low, high), pools, (0, 0, cut.first)
                )
            ]
            y.strand = Strand(y.layers[-1], List(map(List, [[card]] * len(own) + axes)), List(tiers))
            y.term = (coin.at({card: own}) * rules.product(y.weights) * self.tensor(a)[0]).sum(*self.vars(a.axes))
            found.append(y)

        for reach, (words, extent, on_part) in sums.items():
            own, (part, both) = [y for y in found if y.reach == reach], variables(
                part=words.size // h.size, any_power=words.size
            )
            terms, weights = summed(Sieve(True, [h], strands := [y.strand for y in own], 0, 0)), (
                [self.array(on_part, part=part), coin] if reach else [coin]
            )
            stated, flat = self.stated(
                words,
                log2(extent),
                [both, card],
                lambda card, left, k: [[left, k], [card]],
                [tie(both, (part, h)).sum(part, h).inside(t) for t in terms],
            )
            Z, D = define("Z", zs := [h, part, card], entry := stated((part, h), card)), define(
                "gap", zs, *terms, -entry
            )
            self.infer(
                rules.withinBy(Z, zs, [entry], [small := rules.within(stated, -extent // 2, extent // 2)], *small[-2:])
            )
            self.watch(point.round, "luck", "along", D, point, List([part.top, card.top]), h.top)
            for y, y.debt in zip(
                own,
                self.sieve(
                    True,
                    [h],
                    strands,
                    log2(extent),
                    Z,
                    zs,
                    by=[Z, D],
                    adding=[self.infer(rule := byPowers(D, point, h, zs[1:]))],
                ),
            ):
                pass
            self.ring_fits(flat, [[part, h], [card]], terms, own, ks[2])
            self.holds(*rule.needs, self.holds(*rule.gives, [D], [(flat, ONE, {both: (part, h)})]))
            on_words = -(rules.product(weights) * powers(h) * entry).sum(*zs)
            self.trade(
                self.join(*rule.needs, *weights),
                [on_words, *(y.term for y in own)],
                by=[D, powers, *at_x, *(x for y in own for x in y.layers)],
            )
            self.unfold([on_words], stated)
        for y, (tested, *more) in ((y, y.layers) for y in found):
            if more:
                [y.debt] = self.infer(
                    rules.withinBy(tested, tested.claim.free, [y.entry], [y.debt], *y.debt[-2:]), by=more
                )
            self.is_whole(y.a, tested, y.debt)
            for (leaf, axes), w in zip((yield "whole", y.a)["factors"], y.weights):
                self.meanings[leaf] = partial(entry_of, w, list(map(self.var, axes)))
            self.expect([y.term])

    # Planes

    def on_chain(self, tick, words, width, g4, g3, upper):
        """Leaves in the tick's state what whole() returns."""
        s, pools, period = tick.state, list(map(self.pool, tick.B)), self.F.engine.settings.period
        card, chunk, run, h, row, both = variables(
            card=self.cards,
            chunk=upper.sizes["chunk"],
            run=tick.B2.axes["run"],
            h=period // 4,
            any_row=tick.B3.axes["row"],
            both=G.size * K4.size,
        )
        a, digits, places, leaves = Var("any a", run.size * period), (run, h, *OF_A), {}, {}
        for t, first in zip(tick.tables, accumulate((t.shape[0] * t.shape[2] for t in tick.tables), initial=0)):
            v, t.left = self.axes(t, True), SimpleNamespace()
            leaves[t] = define(
                "whole", [v.side, v.c, v.j1, v.j2, v.row, v.a, LANE], s.near[t](v.digits, v.c, v.row, LANE)
            )
            places[t] = (v.side, v.c), first + aff((v.j1, v.j2)), v.a, v.row

        y = define(
            "planes",
            [card, chunk, a, row, LANE],
            *(
                (rules.product(map(tie, (card, chunk, a, row), places[t])) * x.claim.terms[0]).sum(*x.claim.free[:-1])
                for t, x in leaves.items()
            ),
        )
        cards, near, low = bits_of("card", log2(card.size)), bits_of("chunk", 6 - log2(card.size)), bits_of("row", 6)
        far, high = variables(far_chunk=chunk.size >> len(near), high_row=row.size >> 6)
        tiers = [
            tier(OF_K1, [h, *OF_A, *OF_LANE], pools[0], 0, *windows(OF_G + OF_K1, OF_A + OF_LANE, h.size), (1, h)),
            tier([K2], [run, *OF_K1], pools[1], 0, *in_radix(run, *OF_G, K2, *OF_K1)),
            *(
                tier(ks, hs + js, B, 0, *panes(ks, js, B.shape[0] // 3**7), *in_radix(*hs))
                for B, ks, hs, js in ((pools[2], OF_K3, (K2, high), low), (pools[3], OF_K4, (far,), near + cards))
            ),
        ]
        of = {
            G: OF_G,
            K3: OF_K3,
            K4: OF_K4,
            a: digits,
            LANE: OF_LANE,
            card: cards,
            chunk: (far, *near),
            row: (high, *low),
        }

        def dense(vs, term, most=1):
            leaf = define(
                "bits of a level",
                vs,
                (rules.product(tie(v, of[v]) for v in vs if v in of) * term).sum(
                    *(x for v in vs for x in of.get(v, ()))
                ),
            )
            leaf.small = rules.withinFlat(
                leaf, [of.get(v, [v]) for v in vs], [term], [rules.within(B, 0, 1) for B in term.leaves], 0, most
            )
            return leaf

        C, B3, B4 = (
            dense([G, K2, a, LANE], (tap(tiers[1]) * tap(tiers[0])).sum(*OF_K1), WIDTHS[0]),
            dense([G, K3, K2, row], tap(tiers[2])),
            dense([card, chunk, G, K4], tap(tiers[3])),
        )
        L2 = define("L2", [card, chunk, G, K2, row], (C(G, K2, a, LANE) * y(card, chunk, a, row, LANE)).sum(a, LANE))
        L3 = define("L3", [card, chunk, G, K3], (B3(G, K3, K2, row) * L2(card, chunk, G, K2, row)).sum(K2, row))
        total = (B4(card, chunk, G, K4) * L3(card, chunk, G, K3)).sum(card, chunk)
        stated, flat = self.stated(
            words,
            width,
            [both, K3],
            lambda card, left, k: [[card, left], [k]],
            [(tie(both, (G, K4)) * total).sum(G, K4)],
        )
        claim = Claim([total, -stated((G, K4), K3)])
        Z = define("Z", zs := [*OF_G, *OF_K4, *OF_K3], entry := stated(aff(OF_G + OF_K4), OF_K3))
        self.infer(
            rules.withinBy(
                Z, zs, [entry], [small := rules.within(stated, -(2 ** (width - 1)), 2 ** (width - 1))], *small[-2:]
            )
        )
        strand = Strand(y, List(List(of[v]) for v in (card, chunk, a, row, LANE)), List(tiers))
        small = self.sieve(
            False,
            OF_G,
            [strand],
            width,
            Z,
            zs,
            by=[Z, L3, L2, C, B3, B4],
            adding=[(claim, ONE, {v: of[v] for v in (G, K3, K4)})],
        )
        debts = {
            t: self.infer(rules.withinBy(x, x.claim.free, [y(*places[t], LANE)], small, *small[0][-2:]), by=[y])[0]
            for t, x in leaves.items()
        }
        self.holds(claim, adding=[(flat, ONE, {both: (G, K4)})])
        terms = {
            t: (
                B4(card, chunk, G, K4).at({card: at[0], chunk: at[1]})
                * B3(G, K3, K2, row).at({row: at[3]})
                * C(G, K2, at[2], LANE)
                * x.claim.terms[0]
            ).sum(K2, *x.claim.free)
            for t, x in leaves.items()
            for at in [places[t]]
        }
        self.chain_fits(flat, [[G, K4], [K3]], [terms[t] for t in tick.tables], [C, B3, B4], [L3, L2, y])

        g4, g3, debts = self.array(g4, g=G, k4=K4), self.array(g3, k3=K3), [debts[t] for t in leaves]
        on_sums, on_words = self.join(claim, g4, g3)
        self.unfold([on_words], stated)
        first = self.summand(
            upper,
            dict(card=card, chunk=chunk, g=G),
            [],
            [(g3 * L3(card, chunk, G, K3)).sum(K3), (g4 * B4(card, chunk, G, K4)).sum(K4)],
            old=[on_sums],
        )
        lower = (yield "lower", tick)["s"]
        on_chunk, ks = first.coefs[0] * first.eq(card, chunk), first.coins(chunk)
        old = self.in_clear(
            upper,
            first,
            B4,
            tiers[3],
            eq_leaf(ks[: len(near)], 2 ** len(near))(near) * first.eq(card).at(of),
            eq_at(ks[len(near) :], far),
            (first.eq(G) * g4).at(of),
        )
        secret = (on_chunk * L2(card, chunk, G, K2, row)).sum(card, chunk), (first.eq(G) * g3 * B3(G, K3, K2, row)).sum(
            K3
        )
        second = self.summand(lower, dict(g=G, k2=K2, row=row), [], secret, old=old, by=[L3])
        yield lower
        ks = second.coins(row)
        old = self.in_clear(
            lower,
            second,
            B3,
            tiers[2],
            eq_leaf(ks[:6], 64)(low),
            second.eq(K2) * eq_at(ks[6:], high),
            (second.eq(G) * first.eq(G) * g3).at(of),
        )
        s.v, s.pools, s.on_k2 = (
            define("v", [a, LANE], (second.eq(G, K2) * C(G, K2, a, LANE)).sum(G, K2)),
            pools[:2],
            second.eq(G, K2),
        )
        weights = [
            (
                (second.coefs[0] * on_chunk * second.eq(row)).at({card: at[0], chunk: at[1], row: at[3]}),
                s.v(at[2], LANE),
            )
            for at in places.values()
        ]
        new = [(on_row * v * -x.claim.terms[1]).sum(*x.claim.free) for (on_row, v), x in zip(weights, leaves.values())]
        self.trade(old, new, by=[L2, y, s.v, *leaves.values()])
        s.chained = list(zip(new, *zip(*weights), leaves.values(), debts))

    def in_clear(self, s, part, B, r, on_j, on_h, on_k):
        """The verifier weighs the second operand's bits. Returns the other term."""
        t, hs, js, ks = Var("ternary", 3**7), r.vs[:-6], r.vs[-6:], (*OF_G, *r.ks)
        weighed = shared("weighed runs", (t,), (on_h * r.pool(r.pool.shape[0] // t.size * t + aff(hs))).sum(*hs))
        undone = shared("weighed windows", ks, (on_j * weighed(run_of(panes(r.ks, js)))).sum(*js))
        value = self.feeds(s.value.buffer, fed("weighed bits", (), (on_k * undone(*ks)).sum(*ks)))
        self.trade(
            part.terms[1:],
            [part.coefs[1] * value()],
            by=[value, undone, weighed, B, *(on_j * on_h * part.eq(*part.dims)).leaves],
        )
        return part.terms[:1]

    def subsets_on_u(self, tick, v, on_chunks, old):
        """The old terms are, for each table, weights on its chunks x v on a x u. Absent words get these weights too."""
        s, P, full, cover = tick.state, tick.state.variables[0], [], []
        for t, w in on_chunks.items():
            x, a = self.axes(t, True), Var("any a", t.blocks * self.p.block)
            full.append((tie(P, self.number_of(t, a)) * w * v(a)).sum(x.side, x.j1, x.j2, a))
            cover += (
                [
                    (
                        self.in_ranges(a, [x.a.size, a.size - x.a.size]),
                        (w * v(a) * s.U(self.number_of(t, a))).sum(x.side, x.j1, x.j2, a),
                    )
                ]
                if t in s.absent
                else []
            )
        C = define("weights of subsets on u", [P], *full)
        old = self.trade(old, [(C(P) * s.U(P)).sum(P)], by=[C, *s.us.values(), *s.absent.values()], adding=cover)
        self.trade(old, [self.with_all_u(tick, C)], by=[s.U])

        part = yield "reduced", tick.u.buffer
        point, new = self.at_u(tick, part), []
        old, values = self.trade(self.held(C), [(C(P) * point(P)).sum(P)], by=[point]), self.by_block(s, v, part)
        self.feeds(tick.by_block.buffer, values.terms[0].leaves[0])
        for t, w in on_chunks.items():
            x, block = self.axes(t, True), Var("block", t.blocks)
            high = point.high(x.side, t.first // self.p.block + aff((x.j1, x.j2, block)))
            new.append((part.coefs[1] * w * high * values.terms[0].leaves[0](block)).sum(x.side, x.j1, x.j2, block))
        self.trade(old, new, by=[C, point.apart, point.low, values])

    def by_block(self, s, v, part):
        """The claim that a fed leaf has the sums of v over each block, under the point."""
        (B1, B2), (card, _, col), (_, i), H = s.pools, part.at, self.in_block(), self.F.engine.settings.period // 4
        ks, blocks = part.coins(col), v.shape[0] // self.p.block
        t, run, piece, h, upper, b = variables(
            ternary=3**7,
            run=v.shape[0] // (4 * H),
            piece=4 * H // self.p.block,
            h=self.p.block // 4,
            upper=i.size // 4,
            any_block=blocks,
        )
        eqs = eq_at(ks, i), eq_at(ks[2:], upper), eq_leaf(ks[:2], 4)(OF_A), s.eq_lane(OF_LANE), part.eq(card)
        on_h = shared("on runs of bits", (h,), (tie(h, (card, upper)) * eqs[4] * eqs[1]).sum(card, upper))
        weighed = shared("weighed runs", (t, piece), (on_h(h) * B1((t, piece, h))).sum(h))
        window = run_of(windows(OF_G + OF_K1, OF_A + OF_LANE))
        undone = shared(
            "weighed windows", (piece, *OF_G, *OF_K1), (eqs[2] * eqs[3] * weighed(window, piece)).sum(*OF_A, *OF_LANE)
        )
        mixed = s.on_k2.at({G: OF_G}) * undone(piece, *OF_G, *OF_K1) * B2((run, *OF_G, K2, *OF_K1))
        values = fed("v by block", (b,), (tie(b, (run, piece)) * mixed).sum(run, piece, *OF_G, K2, *OF_K1))
        by = [values, undone, weighed, on_h, v, *v.reads, s.v.reads[-1], *rules.product(eqs).leaves]
        return self.show_by_parts(
            equal(values(b), (eqs[4] * eqs[0] * v((b, card, i))).sum(card, i)), {b: (run, piece)}, by=by
        )
