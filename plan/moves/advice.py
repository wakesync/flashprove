# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a closing spells, as advice (spec/PROTOCOL.md, section 9). All residues lie in one leaf X, and all digits are forms of the bits B of
X and its offsets."""

from functools import cache, cached_property, partial
from types import SimpleNamespace

from plan.advice import BITS, COEFS, SECOND, SIGNED
from plan.moves import fields, rules
from plan.moves.algebra import Work
from plan.moves.fields import exact, ints, two
from plan.moves.rules import is_bit, within
from plan.moves.schedule import in_bits
from plan.moves.sieves import byPowers
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    EXACT,
    ONE,
    Claim,
    Leaf,
    List,
    Var,
    View,
    aff,
    clear,
    constants,
    define,
    equal,
    in_field,
    of_field,
    product,
    tie,
    variables,
    veil,
    volume,
)
from plan.moves.tensors import LIMB
from plan.moves.weights import moved_to
from plan.program import log2

TOP, (BIT, ANY_BIT, COEF) = 15 << 122, variables(bit_of_residue=BITS, any_bit=SECOND, coefficient=COEFS)


def under(b, q, vs):
    return [
        *(2**n * b(n, *vs) for n in range(BITS - 1)),
        q(0) * b(BITS - 1, *vs),
        -(2 ** (BITS - 1)) * b(BITS - 1, *vs),
    ]


@exact
def byUnder(a, b, x, q, vs):
    with in_field(None):
        claims, same = [is_bit(b(BIT, *vs)), equal(a(*vs), *under(b, q, vs))], rules.same(a, x, vs)
    return [*claims, rules.same(ints(a), ints(x), vs), *q.debts], [same], a, b, x, *x.move[1][4:], BIT, vs, 0


@cache
def is_advised(leaf):
    return hasattr(leaf, "section") or bool(leaf.veiled and leaf.claim) and any(map(is_advised, leaf.reads))


class Advice:
    @cached_property
    def advised_plane(self):
        return Var("advised plane", 2 * SECOND)

    def prime_debts(self, q):
        with in_field(EXACT):
            q.debts = [within(q, 2**125, TOP), equal(ints(q)(0), View(q, 1, [1])(0)).debt()]
        self.learns(*q.debts)

    def in_digits(self, name, bit, are_bits, vs, width, signed=False):
        """A leaf on vs and a digit, from bit(n). Signed digits take 128 from each byte, so the top one gets a further bit."""
        padded, d = define(
            name, [ANY_BIT, *vs], (tie(ANY_BIT, BIT) * bit(BIT)).sum(BIT), *[tie(ANY_BIT, ANY_BIT.top)] * signed
        ), Var("digit", SECOND // width)
        [padded.bound] = self.infer(rules.bitWithin(padded, [ANY_BIT, *vs]), by=[padded, are_bits])
        leaf = define(
            name,
            [*vs, d],
            *(terms := [*(2**k * padded(width * d + k, *vs) for k in range(width)), *[-128 * ONE] * signed]),
        )
        [leaf.bound], leaf.padded = (
            self.infer(
                rules.withinBy(leaf, [*vs, d], terms, [padded.bound], -128 * signed, 2**width - 1 - 128 * signed)
            ),
            padded,
        )
        return leaf

    def to_bits(self, leaf, bound):
        """The claims of the current field that unfold such a leaf to bits."""
        return [
            self.infer(fields.lift(x.claim, [x.bound, more]))[0]
            for x, more in ((leaf, leaf.padded.bound), (leaf.padded, bound))
        ]

    # The closing

    def slot(self, page, w, signed, array, entry, args, first=0):
        section = page.section(w, signed)
        [(at, rows, pitch, n, dealt)] = (
            x[1:]
            for x in section.slots
            if (x[0].buffer, x[0].offset, x[0].card, x[0].size) == (array.buffer, array.offset, array.card, array.size)
        )
        card, row, col = variables(
            its_card=self.cards,
            its_row=rows,
            its_col=volume(args[0]) // self.cards if len(args) == 1 and not dealt else n,
        )
        groups = [[col, card]] if dealt else [[card, col]] if len(args) == 1 else [[card], [row], [col]]
        return SimpleNamespace(
            page=page,
            section=section,
            card=card,
            at=at + first + pitch * row + col,
            groups=groups,
            args=args,
            entry=entry,
        )

    def advise(self, late, page, ws, powers, equation, phi, tables, weights, numbers):
        """The same equation and claims, on parts of X."""
        from plan.moves.late import whole

        q, slot = late.moves.field, partial(self.slot, page)
        pairs = [
            (
                self.slot(own, ws[0], False, z.point.a[z.table], a, [(v.side, v.c), (v.j1, v.j2), (v.row,)]),
                self.slot(own, ws[1], False, z.point.b, b, [(v.a, v.lane)]),
            )
            for a, b, _, z in tables
            for v, own in [(self.axes(z.table), getattr(z.point, "pages", {}).get(z.table, page))]
        ]
        for a, b, x, c in weights:
            signed, card, rows = (
                LIMB in x.free,
                self.vars(c.leaf.axes[:1]),
                self.vars(c.leaf.axes[bool(c.leaf.card) : c.k]),
            )
            pairs.append(
                (
                    slot(ws[2 * signed], signed, c.taken.a, a, [card, (), rows] if c.leaf.card else [rows]),
                    slot(ws[2 * signed + 1], signed, c.taken.b, b, [b.free]),
                )
            )
        pairs += [
            (slot(ws[0], False, late.on_words.all, a, [a.free], volume(a.free) // self.cards * k), None)
            for k, (a, *_) in enumerate(numbers)
        ]
        cells = (
            (cells_left := late.moves.cells_left)
            and getattr(late, "on_cells", None)
            and getattr(cells_left, "claims", None)
            or []
        )
        pairs += [
            (
                slot(ws[2], False, arr, a, [a.free[0], a.free[1:-1], a.free[-1:]]),
                slot(ws[3], False, late.on_cells.b, b, [b.free]),
            )
            for arr, (a, b, *_) in (zip(late.on_cells.a, cells) if cells else [])
        ]
        slots = [slot(ws[0], False, late.remainder, phi(), [()]), *filter(None, sum(pairs, ()))]
        Var("line_in_page", 1)  # No term has it, but it holds a number among the names.
        by = [
            claim
            for own in dict.fromkeys(y.page for y in slots)
            for claim in self.lay_page(own, q, ws, powers, [y for y in slots if y.page is own])
        ]
        claims = [(a.new, b.new if b else ONE, *old[2:]) for (a, b), old in zip(pairs, tables + weights + numbers)]
        if cells:  # u's cell weights, in unsigned bytes
            cells_left.claims = [(a.new, b.new, *old[2:]) for (a, b), old in zip(pairs[-len(cells) :], cells)]
        new = Claim(
            [
                -slots[0].new,
                *(whole(*c) for c in claims),
                *(
                    (t := a * b * fields.parities(x)).sum(*t.free)
                    for a, b, x, _ in (cells_left.claims if cells else [])
                ),
            ]
        )
        self.show(equation, [(phi.claim, 1), *by], [(new, -ONE)])
        self.holds(new, [(phi.claim, 1), *by], [(equation, -ONE)])
        return (
            new,
            slots[0].new,
            claims[: len(tables)],
            claims[len(tables) :][: len(weights)],
            claims[len(tables + weights) :],
        )

    def lay_page(self, page, q, ws, powers, slots):
        """Gives each slot its part of the page's X. Returns the claims that these are the slots' entries."""
        x = page.moves = SimpleNamespace(
            q=q, vs=(vs := variables(card=self.cards, advised=32 * page.A * page.table.shape[0])), sections={}
        )
        first = {s: 32 * page.A * s.chunks[1] for s in page.residues}
        laid = {
            (y.section, y.at): product(map(tie, [*vs, *y.groups], [y.card, first[y.section] + y.at, *y.args])) * y.entry
            for y in slots
        }
        X = x.X = define("advice", vs, *Work(t.sum(*(v for v in t.free if v not in vs)) for t in laid.values()).run())
        x.offsets = [SIGNED * tie(vs[1], first[s] + (i := Var("i", s.numbers.size))).sum(i) for s in first if s.signed]
        [x.bound], body = self.infer(
            rules.Rule(of_field("residueTop", X.of, *X.of.move[1][4:]), q.debts, [within(X.of, 0, TOP)])
        ), List([X(*vs), *x.offsets])
        B = x.B = veil(
            self.ghost(
                B := Leaf("bits of the advice", (*X.shape, BITS)),
                ("is", B, "digits", List(vs), body, 0, 1, BITS, False),
                [X.of],
            )
        )
        B.words, B.bound, B.needs = (List(vs), body, 0, 1, BIT, False), within(B, 0, 1), [x.bound]
        self.spells(B)
        with in_field(None):
            [B.are_bits] = self.infer(rules.withinBits(B, [*vs, BIT]))
            for s in first:
                own, d, w = (
                    (vs[0], Var("i", s.numbers.size)),
                    Var("digit", s.w.size),
                    powers[all(s.w.buffer is not w.buffer for w in ws[::2])],
                )
                D = self.in_digits(
                    "advised digits", partial(B, vs[0], first[s] + own[1]), B.are_bits, own, SECOND // d.size, s.signed
                )
                spelled = define("spelled", own, (w(16 // d.size * d) * D(*own, d)).sum(d))
                spelled.section, x.sections[s] = s, SimpleNamespace(
                    first=first[s], vs=own, d=d, w=w(16 // d.size * d), D=D, spelled=spelled
                )
            parts = {key: self.part_of_advice(x, y) for key, y in {(y.section, y.at): y for y in slots}.items()}
        by = []
        for y in slots:
            y.new = (part := parts[y.section, y.at])(*y.args)
            around, twins = product(map(tie, y.args, y.groups)).sum(*sum(y.groups, [])), [
                z.entry.leaves[0] for z in slots if (z.section, z.at) == (y.section, y.at)
            ]
            twins = {
                leaf: None for z in twins for leaf in (z, *z.reads) if twins[1:] and leaf.of.name in (z.of.name, "flat")
            }
            by.append(self.show(equal(y.entry, y.new), [X, *twins], [(*self.infer(fields.alike(part.fine)), around)]))
        return by

    def part_of_advice(self, x, y):
        """A view with its .digits and its .spelled form."""
        s, flat = x.sections[y.section], [Var(f"flat {n}", volume(group)) for n, group in enumerate(y.groups)]
        around = product(map(tie, flat, y.groups)).sum(*sum(y.groups, []))
        entries = x.X.of(y.card, s.first + y.at), s.D(y.card, y.at, s.d), s.spelled(y.card, y.at)
        own, F, spelled = (
            define("part of the advice", flat + more, around.inside(entry))
            for entry, more in zip(entries, ([], [s.d], []))
        )
        part = ints(own)
        for leaf, a, more, entry, bound in (part, own, [], entries[0], x.bound), (F, F, [[s.d]], entries[1], s.D.bound):
            [leaf.bound] = self.infer(
                rule := rules.withinFlat(a, y.groups + more, [entry], [bound], *bound[-2:]), by=[a]
            )
            leaf.fine = rule.needs[0]
        part.digits, part.spelled, F.needs, F.spells = (
            F,
            spelled,
            [],
            lambda: self.show_by_parts(
                equal((ints(F)(*flat, s.d) * two(SECOND // s.d.size * s.d)).sum(s.d), part(*flat)),
                dict(zip(flat, map(tuple, y.groups))),
                by=[self.infer(fields.alike(leaf.fine))[0] for leaf in (part, F)],
                adding=[(self.section_spells(x, s), -ONE, dict(zip(s.vs, (y.card, y.at))))],
            ),
        )
        spelled.said = self.show(equal(spelled(*flat), (s.w * F(*flat, s.d)).sum(s.d)), [spelled, F, s.spelled])
        return part

    def section_spells(self, x, s):
        claim = equal((ints(s.D)(*s.vs, s.d) * two(SECOND // s.d.size * s.d)).sum(s.d), x.X(s.vs[0], s.first + s.vs[1]))
        return self.show(
            claim, self.to_bits(s.D, x.B.bound), [(self.spells(x.B), -ONE, {x.vs[1]: s.first + s.vs[1]})], SECOND
        )

    # Claims that ride a sum-check

    def ride_table(self, key, z, a, b, term):
        v, s = self.axes(t := z.table), (yield "ride", key)["s"]
        part = self.summand(
            s,
            dict(card=(v.side, v.c), j1=v.j1, a=v.a, j2=v.j2, row=v.row, lane=v.lane),
            [a, b],
            [z.X(v.digits, v.c, v.row, v.lane)],
            old=[term],
        )
        taken = (yield "rode", key)["taken"]
        self.claim_early(
            t,
            taken,
            part.coefs[0] * part.eq(v.side, v.c, v.j1, v.j2, v.row),
            part.eq(v.a),
            part.eq(v.lane),
            part.terms,
            [],
        )

    def claim_early(self, t, *claim):
        self.claim(t, *claim) if t in self.nears else self.early.setdefault(t, []).append((*claim, None))

    def ride_rows(self, key, c, number, a, b, old, vs, lines, on_limb, by):
        leaf, args, limb = self.weight(c, number), [*map(aff, vs)], [LIMB] * bool(on_limb)
        card, row, col, r, line = variables(
            card=self.cards, row=leaf.shape[1] * lines, col=leaf.shape[2] // lines, r=leaf.shape[1], line=lines
        )
        a, b = define("weights on rows", [card, row], *moved_to(a, [card, row], args[:2])), define(
            "weights on columns", [col], *moved_to(b, [col], args[2:])
        )
        secret, s = (tie(row, (r, line)) * (on_limb or ONE) * leaf(card, r, (line, col), *limb)).sum(r, line, *limb), (
            yield "ride",
            key,
        )["s"]
        part = self.summand(
            s, dict(card=card, row=row, col=col), [a(card, row), b(col)], [secret], old=old, by=[a, b, *by]
        )
        yield "rode", key
        self.claim_rows(
            c, number, part.coefs[0] * part.eq(card, row), part.eq(col), part.terms, (card, row, col), lines, on_limb
        )

    def ride_words(self, late, page, w, old):
        y, words = self.slot(page, w, False, late.on_words.all, None, [(), (), ()]), [c.words for c in late.on_numbers]
        (card, i, left), s = (
            variables(card=self.cards, i=late.on_words.size, left=words[0].size),
            (yield "ride", late.words)["s"],
        )
        entries = [
            (left.size * k + left, self.array(x, dict.fromkeys(x.axes, left), card=card)) for k, x in enumerate(words)
        ]
        secret = define("numbers", [card, i], *((tie(i, at) * entry).sum(left) for at, entry in entries))
        self.from_areas(secret, [card, i], [(x, lambda x, at=at: (tie(i, at) * x).sum(left)) for at, x in entries])
        part = self.summand(
            s,
            dict(card=card, i=i),
            [page.moves.sections[y.section].spelled(card, y.at.c + i)],
            [secret(card, i)],
            old=old,
            by=[secret, *Claim(old).leaves],
        )
        yield s
        self.trade(
            part.terms,
            [((part.coefs[0] * part.eq(card, i)).at({i: at}) * entry).sum(card, left) for at, entry in entries],
            by=[secret],
        )

    @cached_property
    def hurried(self):
        return {t for t, _ in self.notes("ride_u")}

    def ride_u(self, t, on_chunk, wa, old, laid):
        v, (digits, word), s = self.axes(t), self.word_of_u(t), (yield "ride_u", t)["s"]
        self.summand(
            s,
            dict(zip(("block", "card", "i"), digits)),
            [(tie(v.a, digits) * wa(v.a)).sum(v.a)],
            [(on_chunk * word).sum(v.side, v.j1, v.j2)],
            old=old,
            by=[laid],
        )

    # The table and its test

    def on_resume_late(self, late):
        self.late = late.moves

    def point_of(self, page, r):
        """Variables, and eq on each."""
        vs, ks, weights = variables(card=self.cards, lane=32, a=page.A, j1=page.table.shape[0]), self.point(r), []
        for v in vs:
            weights.append(eq_leaf(ks[: log2(v.size)], v.size)(v) if v.top else ONE)
            ks = ks[log2(v.size) :]
        return vs, weights

    def planes_of_advice(self, page):
        v, T, vs = (
            self.axes(t := page.table),
            self.reference(t),
            variables(card=self.cards, advised=32 * t.places // t.shape[2]),
        )
        groups = (v.j2, v.row), (v.side, v.c), (place := Var("advised place", vs[1].size // 32), v.lane)
        P = define(
            "planes of the advice",
            [self.advised_plane, *vs],
            (product(map(tie, [self.advised_plane, *vs], groups)) * T((v.side, place, v.j2), v.c, v.row, v.lane)).sum(
                *sum(groups, ())
            ),
        )
        return P, *self.infer(rule := rules.bitWithin(P, [self.advised_plane, *vs]), by=[P, is_bit(T(*v.all))]), rule

    def on_advice_test(self, page, r):
        x, t = page.moves, page.table
        v, T, q, vs, X = self.axes(t), self.reference(t), x.q, x.vs, x.X
        P, small, rule = self.planes_of_advice(page)
        x.planes = P
        bits, second, V = (
            rule.needs[0],
            define("second form", [BIT, *vs], P(SECOND + BIT, *vs)),
            self.in_digits("words of the advice", lambda n: P(n, *vs), rule.needs[0], vs, 16),
        )
        A, less, raised = (
            define("second form", vs, *under(second, q, vs)),
            define("q less a power", [], q(0), -(2**125) * ONE),
            define("raised advice", vs, X.of(*vs), *x.offsets),
        )
        bounds = self.infer(rules.bitWithin(second, [BIT, *vs]), by=[second, bits]) + self.infer(
            rules.withinBy(less, [], [q(0), -(2**125) * ONE], q.debts[:1], 0, TOP - 2**125)
        )
        bounds = self.infer(
            rules.withinBy(A, vs, [*under(second, q, vs)[:-2], less() * second(BIT.top, *vs)], bounds, 0, TOP),
            by=[A, less],
        )
        x.range, x.by = Claim([*(2**n * P(n, *vs) for n in range(BITS)), -A(*vs), *(-u for u in x.offsets)]), [
            A,
            second,
            V,
            V.padded,
        ]

        S, ds = self.send("advice test", COEFS), [Var(f"digit {n}", 8) for n in range(4)]
        with in_field(q):
            (card, lane, a, j1), eqs = self.point_of(page, r)
            at, now = {vs[1]: (j1, a, lane)}, self.point(r)[0][0]
            x.by_chunk = [
                -SIGNED * tie(j1, s.chunks[1] + (j := Var("its chunk", s.chunks[2]))).sum(j)
                for s in x.sections
                if s.signed
            ]
            agree = Claim(u.at(at) for u in [(ints(V)(*vs, ds[3]) * two(16 * ds[3])).sum(ds[3]), -X(*vs), *x.by_chunk])
            [same] = self.infer(rule := byUnder(A, second, X.of, q, vs))
            self.show_by_parts(
                rule.needs[2],
                at,
                by=self.to_bits(V, small),
                adding=[(*self.infer(fields.lift(x.range, [small, *bounds])), ONE, at), (agree, -ONE)],
                expand=SECOND,
            )
            around = ONE
            for u, w in zip((card, lane, a, j1), eqs):
                around = in_bits(w).sum(u).inside(around)
            weighed, steps = Claim(map(around.inside, agree.terms)), [
                ("point", u, List(w.leaves[0].point if w.fs else ())) for u, w in zip((card, lane, a, j1), eqs)
            ]
            self.watch(
                now, "luck", "late", q, now, weighed
            )  # These steps are taken only when no term needs the advice any more.
            self.because([agree.debt(now)], [agree], of_field("shared", "assume", agree.over(), [], now))
            self.because(
                [weighed.debt(now)], [agree.debt(now)], of_field("shared", "steps", False, agree.over(now), [], steps)
            )
            self.because([weighed], [weighed.debt(now)], of_field("settled", weighed.over(now)))
            es = [
                define("weights of the test", own, w)
                for own, w in (
                    ([card, v.j1], eqs[0] * (eqs[3].leaves[0](v.j1) if eqs[3].fs else ONE)),
                    ([a], eqs[2]),
                    ([lane], eqs[1]),
                )
            ]
            x.own = [card, j1], [a], [lane]
            on_all = product(e(*own) for e, own in zip(es, x.own)).sum(card, lane, a, j1)
            rest = define(
                "rest of the test",
                [],
                -(ints(S)(COEF) * two(16 * COEF)).sum(COEF),
                *(-on_all.inside(u) for u in agree.terms[1:]),
            )
            Es = [self.digits(e, 16) for e in es]
            by = [(self.spells(E), 1) for E in Es]
        true = product(
            [tie(COEF, sum(ds, aff(0))), *(E(*own, d) for E, own, d in zip(Es, x.own, ds)), V(card, at[vs[1]], ds[3])]
        ).sum(card, lane, a, j1, *ds)
        bounds, told, check = [*(E.bound for E in Es), V.bound], equal(S(COEF), true), equal(rest.of())
        bounds += self.infer(rules.withinBy(S, [COEF], [true], bounds, 0, volume(true.bound) << 61))
        with in_field(q):
            lifted, [zero] = (*self.infer(fields.lift(told, bounds)), two(16 * COEF).sum(COEF)), self.infer(
                fields.lift(check, [rest.bound])
            )
            summed = self.show(Claim(map(on_all.inside, agree.terms)), [rest, *by], [lifted, (zero,)])
            self.show(weighed, [*es, *product(eqs).leaves], [(summed, -ONE)])

        G, args = Leaf("binary of the advice", (BITS, *X.shape)), list(map(aff, vs))
        self.ghost(G, ("isBinary", G, raised, raised.tops, BITS), [raised])
        theirs, ours = (
            rules.bitsAt(G, raised, raised.tops, args, C, cs, BIT, None)
            for C, cs in ((P, [BIT.aff, *args]), (x.B, [*args, BIT.aff]))
        )
        self.show(theirs.needs[0], [bits])
        self.show(theirs.needs[1], [raised], [(x.range,), (same,)])
        self.show(ours.needs[1], [raised], [(self.spelled_advice(x),)])
        x.are_planes = self.show(equal(x.B(*vs, BIT), P(BIT, *vs)), self.infer(theirs) + self.infer(ours))
        self.advises(x, t, told, V)
        with in_field(q):
            self.holds(
                agree,
                [*self.to_bits(V, small), (*self.infer(fields.alike(x.are_planes)), 1)],
                [(self.spells(x.B), -ONE, at)],
                SECOND,
            )
            self.holds(zero, [rest, *by], [lifted, self.holds(summed, adding=[(agree, -on_all)])])
            self.by_rule(rules.Rule(of_field("cleared", rest.of, *rest.of.move[1][4:], [], 0), [zero], [check]))

        Y = self.made("point", [2], self.coin_name((yield "advice_point", page)["Y"]), ("points",))
        gap, x.powers = define("gap", [COEF], true, -S(COEF)), define("powers", [COEF], Y.power(COEF, 0))
        self.watch(Y.round, "luck", "along", gap, Y, List(), COEF.top)
        self.show(told, [gap], [self.infer(rule := byPowers(gap, Y, COEF, []))])
        [x.at_Y], x.S = rule.needs, S
        self.holds(x.at_Y, self.holds(*rule.gives, [gap], [(told,)]))
        x.spelled = [
            self.feeds(
                a.buffer,
                clear("spelled weights", e.claim.free, (Y.power(ds[0], 0) * E(*e.claim.free, ds[0])).sum(ds[0])),
            )
            for a, E, e in zip(page.spelled, Es, es)
        ]
        x.by += (gap, x.powers, *x.spelled)

    def spelled_advice(self, x):
        claim = Claim([*(2**n * x.B(*x.vs, n) for n in range(BITS)), -x.X.of(*x.vs), *(-u for u in x.offsets)])
        with in_field(EXACT):
            return self.infer(fields.lower(claim), adding=[(self.spells(x.B), -ONE)], expand=BITS)[0]

    # The gathering

    def push_advised(self):
        """Terms that are linear in spelled numbers go down to the sections."""

        def sort(terms):
            for t in terms:
                if len(hidden := [x for x in t.leaves if not x.shown]) == 1 and is_advised(*hidden):
                    todo.setdefault(*hidden, []).append(t)

        todo = {}
        sort(
            [cell.term for cell in self.cells if {*self.bundles}.isdisjoint(cell.term.leaves)]
            + [t for bundle in self.bundles for t in bundle.terms]
        )
        while leaf := max((x for x in todo if not hasattr(x, "section")), key=lambda x: x.serial, default=None):
            weights, term = self.gathered(leaf, vs := leaf.claim.free, todo.pop(leaf))
            sort(self.trade([term], [(weights(*vs) * -t).sum(*vs) for t in leaf.claim.terms[1:]], by=[leaf]))

    def digit_form(self, row, w, d):
        k = Var("bit of a digit", SECOND // d.size)
        return define(
            "on planes",
            [row],
            (tie(row, BIT) * tie(BIT, (d, k)) * w * constants(*(2**n for n in range(k.size)))(k)).sum(BIT, d, k),
        )

    def on_gather(self, page):
        x, t = page.moves, page.table
        v, P, d, held = self.axes(t), x.planes, Var("digit", 8), []
        self.push_advised()
        for section, s in x.sections.items():
            s.form, s.less = (
                self.digit_form(self.advised_plane, s.w, s.d),
                [128 * s.w.at({s.d: s.d.top}), -128 * s.w.sum(s.d)] * section.signed,
            )
            s.read = define(
                "spelled planes",
                s.vs,
                (s.form(self.advised_plane) * P(self.advised_plane, s.vs[0], s.first + s.vs[1])).sum(
                    self.advised_plane
                ),
                *s.less,
            )
            said = self.show(
                rules.same(s.spelled, s.read, s.vs),
                [s.spelled, s.D, s.D.padded, x.are_planes, s.read, s.form, s.form.reads[-1]],
            )
            s.weights, term = self.gathered(s.spelled, s.vs)
            s.old = self.trade([term], [(s.weights(*s.vs) * s.read(*s.vs)).sum(*s.vs)], by=[said])

        def on_table(vs, taken, theta, wa, wl, old, public, by):
            (card, lane, a, j1), at = (*vs[:3], v.j1), dict(
                zip((*vs[:3], self.advised_plane), ((v.side, v.c), v.lane, v.a, (v.j2, v.row)))
            )
            term = (theta * wa * wl * P(self.advised_plane, card, (j1, a, lane))).sum(
                card, lane, a, j1, self.advised_plane
            )
            self.trade(old, [term, *public], by=by)
            self.claim_early(t, taken, *(w.at(at) for w in (theta, wa, wl)), [term], [P])

        note = yield "advice_joins", page
        self.join_residues(page, note, on_table)
        yield from self.gather_sections(page, note, on_table)

    def join_residues(self, page, note, on_table):
        x, v, d, P = page.moves, self.axes(page.table), Var("digit", 8), page.moves.planes
        (vs, eqs), (first, second), (on_chunk, wa, wl) = (
            self.point_of(page, page.of_range.r),
            (self.array(k) for k, _ in note["joined"]),
            (w(*own) for w, own in zip(x.spelled, x.own)),
        )
        (card, lane, a, j1), form, on_table = (
            vs,
            self.digit_form(self.advised_plane, x.powers(d), d),
            partial(on_table, vs),
        )
        on_table(
            note["joined"][0][1],
            first * on_chunk * form(self.advised_plane),
            wa,
            wl,
            self.join(x.at_Y, first),
            [-(first * x.powers(COEF) * x.S(COEF)).sum(COEF)],
            [form, form.reads[-1], *x.by],
        )
        q, powers, at = (
            self.feeds(page.q.buffer, self.shared((self, x.q), lambda: clear("q", [], x.q(0)))),
            [2**n for n in range(BITS)],
            {x.vs[1]: (j1, a, lane)},
        )
        form = define(
            "on planes",
            [self.advised_plane],
            constants(*powers, 0, 0, *(-n for n in powers[:-1]), powers[-1], 0, 0)(self.advised_plane),
            -tie(self.advised_plane, SECOND + BIT.top) * q(),
        )
        short = Claim(
            [
                both := (form(self.advised_plane) * P(self.advised_plane, *x.vs)).sum(self.advised_plane),
                *x.range.terms[BITS + 1 :],
            ]
        )
        self.show(x.range, [form, *form.reads, *x.by[:2]], [(short, -ONE)])
        self.show(
            short, adding=[(fine := Claim([both.at(at), *x.by_chunk]), -tie(x.vs[1], at[x.vs[1]]).sum(j1, a, lane))]
        )
        self.holds(fine, adding=[(*self.holds(short, [form, *form.reads, *x.by[:2]], [(x.range, -ONE)]), -ONE, at)])
        on_table(
            note["joined"][1][1],
            second * eqs[0] * eqs[3] * form(self.advised_plane),
            eqs[2],
            eqs[1],
            self.join(fine, second, *filter(ONE.__ne__, eqs))[:1],
            [],
            [],
        )

    def gather_sections(self, page, note, on_table):
        x, v = page.moves, self.axes(page.table)
        vs = card, lane, a, j1 = variables(card=self.cards, lane=32, a=page.A, j1=page.table.shape[0])
        i, parts, on_table = Var("i", 32 * page.A), [], partial(on_table, vs)
        for summand, s in zip(note["summands"], x.sections.values()):
            s.j = Var("its chunk", summand.sizes["j1"])
            parts.append(
                self.summand(
                    summand,
                    dict(card=card, j1=s.j, i=i),
                    [s.weights(card, (s.j, i))],
                    [s.read(card, (s.j, i))],
                    old=s.old,
                )
            )
        taken, point = (yield "advice_gathered", page)["taken"], parts[0].point
        theta = define(
            "theta",
            [card, j1, self.advised_plane],
            *(
                (
                    tie(j1, s.first // i.size + s.j) * part.coefs[0] * part.eq(card, s.j) * s.form(self.advised_plane)
                ).sum(s.j)
                for s, part in zip(x.sections.values(), parts)
            ),
        )
        public = [
            (part.coefs[0] * part.eq(card, s.j, i) * u).sum(card, s.j, i)
            for s, part in zip(x.sections.values(), parts)
            for u in s.less
        ]
        wa, wl = eq_leaf(point[5 : 5 + log2(a.size)], a.size), eq_leaf(point[:5], 32)
        on_table(
            taken,
            theta(card, j1, self.advised_plane),
            wa(a),
            wl(lane),
            [part.terms[0] for part in parts],
            public,
            [theta, wa, wl, *parts[0].eq(i).leaves, *(s.read for s in x.sections.values())],
        )
