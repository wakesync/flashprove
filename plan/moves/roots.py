# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Binary roots (spec/PROTOCOL.md, section 5), from their commitments to the terms on their folded rows."""

from fractions import Fraction
from functools import cache
from itertools import batched, product as choices
from math import ceil, log2, sqrt
from types import SimpleNamespace

from plan.binary import COINS, TOSSES
from plan.moves.algebra import Work
from plan.moves.extension import BASIS, BASIS_AT_POINTS, ELEMENT, Extension, H, J, Y, claims, eq, lined, steps, view
from plan.moves.laps import on_a_line, places_left
from plan.moves.rules import Code, is_bit, renamed
from plan.moves.syntax import (
    ONE,
    Claim,
    Leaf,
    List,
    Term,
    Var,
    aff,
    coin,
    define,
    equal,
    ones,
    product,
    single,
    some,
    tie,
    variables,
    vec,
)
from plan.onefold import SAMPLE_BITS
from plan.program import ceil_div, round_up

ROW, SENT, RUN = variables(row_of_root=64, sent=26, run=13)
EXPONENTS = [e[::-1] for e in choices(range(3), repeat=3) if e != (1, 1, 1)]  # of a round's message
IN_TOTAL = [a + 3 * b + 9 * c for a, b, c in choices((1, 2), repeat=3)]


def steps_down(e, last, count):
    return [e - ceil((e - min(e, last)) * j / count) for j in range(count + 1)]


def members(code, e):
    a, k = code.n - e, code.len - 1
    return code.n * (a - k) // (a * a - code.n * k)


def largest_gap(needs, bits):
    """A toss may spoil the later ones with chance 2^-gap, if the points have so many bits."""
    return min(
        (
            (bits - SAMPLE_BITS - log2(len(needs)) - log2(need.numerator) + log2(need.denominator)) // u
            for u, need in needs
            if u
        ),
        default=160,
    )


def with_slack(n, length, e):
    slack = max(1, int(1 / ((n - e) / sqrt((length - 1) * n) - 1)) - 2)
    while (slack + 1) ** 2 * (length - 1) * n > (slack * (n - e)) ** 2:
        slack += 1
    return Code(n, length, e, slack)


@cache
def halvings(n, length, last, points):
    """The code of a root's list, and for each toss its lines and its gap."""

    def plan(e):
        codes = [with_slack(n, length, x) for x in steps_down(e, last, len(TOSSES))]
        lines = [(c, most := on_a_line(b.e, c.e), most * 5 // 4 + 2) for b, c in zip(codes, codes[1:])]
        return sum(passing + members(c, c.e) for c, _, passing in lines), codes[0], lines

    widest = n - sqrt(n * length)
    _, code, lines = min(plan(last + int((widest - last) * i / 32)) for i in range(1, 32))
    bad = [(2 * max((c.slack + 1) // 2, 3) + 1) ** 3 * n * n // (3 * (length - 1)) * members(c, c.e) for c, *_ in lines]
    needs = [(u, Fraction(x**3, s * (s - 1) * (s - most))) for u, x, (_, most, s) in zip(TOSSES, bad, lines)]
    gaps = max(0, int(largest_gap(needs, points * log2(COINS / length)))), 160
    return code, [(List((c.e, c.slack, s) for c, _, s in own), gap) for own, gap in zip(batched(lines, 3), gaps)]


@cache
def counted(n, length, t, tested, points):
    """The kernel's errors of these tosses."""
    code, tosses = halvings(n, length, places_left(n, t, tested), points)
    return [sum(passing + members(code, e) for e, _, passing in lines) / COINS + 2.0**-gap for lines, gap in tosses]


def narrow(leaf):
    leaf.narrow = True
    return leaf


def placed(vs, args, term):
    """On vs, the term at these arguments. Its other variables but J are summed."""
    term = product(tie(v, a) for v, a in zip(vs, args) if aff(a).alone is not v) * term
    return term.sum(*(v for v in term.free if v not in vs and v is not J))


def three_rounds(ks, entry):
    """One message of 26 coefficients as three rounds, each a list of (exponent, term)."""
    return [
        [
            (e[n], ones(ks[:n]) * product(coin(k, x) for k, x in zip(ks[n + 1 :], e[n + 1 :]) if x) * entry(m))
            for m, e in enumerate(EXPONENTS)
            if e[n] != 1 and all(e[:n])
        ]
        for n in range(3)
    ]


class Layer:
    """Words that lie in those of a lower layer, in parts (indices here, indices there). It has .bits, their elements .words, and the claim .laid."""

    def __init__(self, E, name, vs, lower, parts):
        self.vs, self.lower, self.parts = vs, lower, parts
        self.bits = define(name, [*vs, J], *(placed(vs, own, lower.bits(*at, J)) for own, at in parts))
        self.words = E.element(E.has_bits(self.bits, [self.bits, lower.bits.bits]))
        self.laid = E.show(
            equal(self.words(*vs), *(placed(vs, own, lower.words(*at)) for own, at in parts)),
            [self.words, E.lift(self.bits.claim), lower.words],
        )

    def below(self, leaf):
        """A leaf on this layer, as terms on the lower one."""
        return [placed(self.lower.vs, at, leaf(*own)) for own, at in self.parts]


class Roots:
    """A root has .bits on (card, column, row, bit) and .words, their elements. So have its .stream on (card, word), and its .pieces on (card, j1, a, word)."""

    def __init__(self, *args):
        super().__init__(*args)
        self.E, self.roots, self.card = Extension(self), {}, Var("card", self.cards)
        self.elements = (
            {}
        )  # by buffer of ext, once it is committed: its .leaf on (card, i), and its .root or its .bits in a sheet

    def binary_draw(self, name, *counts, work=0, later=0):
        self.E.wait_till(self.now - later)
        ks = [self.E.coins(name, n, self.label(n, self.now), later) for n in counts]
        self.draw(work)
        return ks

    def send_elements(self, name, n):
        return view(narrow(self.send(name, n, H.size)), ELEMENT)

    def on_bitcommit(self, root, folded):
        E, card, m, last = self.E, self.card, root.code.points, places_left(root.code.n, root.code.t, root.code.tested)
        code, tosses = halvings(root.code.n, self.cards * root.length, last, m)
        f, z = narrow(self.oracle("binary root", code.n, 64)), self.binary_draw("outside points", m)[0][1].of
        word = f, self.send_elements("answers", 64 * m).of, z, 6, code, m - 1
        x = self.roots[root] = SimpleNamespace(
            word=word,
            W=Leaf("value of a binary root", (code.len, 64, H.size)),
            root=root,
            tosses=tosses,
            pieces={},
            islands=[],
        )
        self.watch(z.round, "luck", "ready", word, tosses)
        W = view(self.ghost(x.W, ("is", x.W, "value", word), word[:3]), ELEMENT)

        i, bits = Var("i", root.length), E.bits_of(W)
        x.vs, x.bits = (card, i, ROW), define("bits of a root", [card, i, ROW, J], bits((i, card), ROW, J))
        x.words = E.element(E.has_bits(x.bits, [x.bits, bits.bits]))
        x.in_columns = E.show(equal(x.words(*x.vs), W((i, card), ROW)), [x.words, E.lift(x.bits.claim), bits.spells])
        x.start = start = round_up(root.code.tails, root.nested[-1])  # Here the stream begins past the tails.
        x.runs = [
            (64 * max(first - start, 0), max(at, start), Var("u", n - less))
            for first, at, n in root.runs()
            if n > (less := max(start - first, 0)) and root.message["cuts"]
        ]
        word = Var("word of the stream", 64 * sum(u.size for *_, u in x.runs) or 1)
        x.stream = x.runs and Layer(
            E,
            "stream",
            (card, word),
            x,
            [((card, first + aff((u, ROW))), (card, at + u, ROW)) for first, at, u in x.runs],
        )
        for other in folded:
            (first, second), (i, u) = root.at[other.folded.buffer]["at"], variables(
                i=other.length, u=other.length // 64
            )
            at = first + (second - first) * H + u
            leaf = E.define(
                "folded row", [card, i], placed([card, i], [card, (u, ROW)], Y.power(H) * x.words(card, at, ROW))
            )
            self.elements[other.folded.buffer] = SimpleNamespace(leaf=leaf, root=root, at=at, u=u)

    @cache
    def piece(self, t):
        """A cut is (a word's number, from its slice and its number there; these two; blocks). A block is (a, from two digits; these; a word of the stream)."""
        return self.cut_piece(t.words.root, t.words.planes.buffer, t, self.axes(t))

    def cut_piece(self, root, buffer, t, v):
        x, cuts = self.roots[root], []
        for n, (*_, first, end, bits) in enumerate(
            cut[:6] for cut in root.message["cuts"] if root.pieces[cut[0]] is buffer
        ):
            m, w = variables(slice=ceil_div(end - first, 2**bits), word_of_slice=2**bits)
            blocks = [
                (
                    a + aff(digits := variables(high=count, low=size)),
                    *digits,
                    (1 if root.nested[2] else 64) * at - 64 * x.start + aff((v.j1, m, *digits, w)),
                )
                for a, count, size, at in root.blocks(buffer, n)
            ]
            cuts.append((first + aff((m, w)), m, w, blocks))
        parts = [((self.card, v.j1, a, k), (self.card, at)) for k, *_, blocks in cuts for a, *_, at in blocks]
        piece = x.pieces[t] = Layer(
            self.E, t.name, (self.card, v.j1, v.a, Var("word", cuts[-1][0].most + 1)), x.stream, parts
        )
        piece.cuts, piece.terms = cuts, []
        return piece

    def on_spelled(self, elements, bits):
        card, i, t = variables(card=self.cards, i=elements.size, t=self.cards * elements.size)
        leaf = define("bits of elements", [card, i, J], entry := self.array(bits, card=card, i=i, bit=J))
        element = self.E.element(self.E.has_bits(leaf, [leaf, is_bit(entry)]))
        flat = self.E.define("elements in a row", [t], placed([t], [(card, i)], element(card, i)))
        self.elements[elements.buffer] = SimpleNamespace(leaf=element, flat=flat, root=None, bits=leaf)

    # Folding

    def on_bitfold(self, roots, masks, work):
        """A part of a root is (its columns, the weights there)."""
        E, card, summands = self.E, self.card, []
        for x in (xs := [self.roots[root] for root in roots]):
            x.weighed, x.parts = [piece for piece in x.pieces.values() if piece.terms], []
            for piece in x.weighed:
                piece.weights = E.define(
                    "weights on a table", piece.vs, *(placed(piece.vs, term.at, term.weight) for term in piece.terms)
                )
                E.trade(
                    E.held(piece.words), [total(piece.weights(*piece.vs) * piece.words(*piece.vs))], by=[piece.weights]
                )
            if x.weighed:
                vs, x.on_stream = x.stream.vs, E.define(
                    "weights on the stream",
                    x.stream.vs,
                    *(t for piece in x.weighed for t in piece.below(piece.weights)),
                )
                old = E.trade(
                    [E.held(piece.words)[0] for piece in x.weighed],
                    [total(x.on_stream(*vs) * x.stream.words(*vs))],
                    by=[x.on_stream, *(piece.laid for piece in x.weighed)],
                )
                x.parts = [(at + u, x.on_stream(card, first + aff((u, ROW)))) for first, at, u in x.runs]
                E.trade(old, [total(w * x.words(card, at, ROW)) for at, w in x.parts], by=[x.stream.laid])
            x.parts += [(at, w) for _, at, w in x.islands]
            summands += E.held(x.words)

        ks, scale = self.binary_sumcheck(summands, ROW, masks, work)
        mix = E.define("mix", [ROW], scale * eq(ks, ROW))
        for x in xs:
            x.ks, x.scale, x.mix, x.fold = (
                ks,
                scale,
                mix,
                E.define("true fold", x.vs[:2], (eq(ks, ROW) * x.words(*x.vs)).sum(ROW)),
            )
            x.parts = [(at, (mix(ROW) * w).sum(ROW)) for at, w in x.parts]
            E.trade(E.held(x.words), [total(w * x.fold(card, at)) for at, w in x.parts], by=[x.fold, mix])

    def binary_sumcheck(self, summands, v, masks, work):
        """Over the bits of v, three a toss. Each summand ends in its secret factor. Returns the coins, and the factor that the summands have gained."""
        E, blocks, pool, first = self.E, masks.size // 27, self.elements[masks.buffer], masks.offset
        mu, [eps], sent, ks = self.send_elements("mu", 1), self.binary_draw("coin", 1, work=work), [], []
        for a in range(blocks):
            sent.append(self.send_elements("round", SENT.size))
            ks += self.binary_draw("coin", 1, 1, 1, work=work, later=a + 1)
        totals = [
            E.define("total of masks", [], *(pool.flat(first + 27 * a + n) for n in IN_TOTAL)) for a in range(blocks)
        ]
        plain = [
            E.define(
                "unmasked",
                [SENT],
                x(SENT),
                *(-placed([SENT], [13 * h + RUN], pool.flat(first + 27 * a + 14 * h + RUN)) for h in range(2)),
                *(-tie(SENT, 0) * later() for later in totals[a + 1 : a + 2]),
            )
            for a, x in enumerate(sent)
        ]

        rider = E.pack("rider", others := [t for t in E.equation.terms if t not in summands])
        claim, first_sum = self.start_binary_rounds(rider(), v, ks), Claim(
            [totals[0]() * ones(ks), -mu(0) * ones(ks)], tuple(ks)
        )
        self.binary_total(first_sum, masks, totals)
        E.equation = E.merge(
            first_sum, E.advance(claim, [("times", eps, "none")], map(coin(eps).inside, claim.terms)), eps
        )
        E.settle(E.equation, eps)
        for a, h in enumerate(plain):
            own, later = ks[3 * a : 3 * a + 3], ks[3 * a + 3 :]
            rounds = three_rounds(own, lambda m: h(m) * ones(later))
            claim = Claim(
                [
                    *E.equation.terms,
                    *(
                        x.inside(t)
                        for k, terms in zip(own, rounds)
                        for n, t in terms
                        for x in (-coin(k, n), (1 if n else 2) * coin(k))
                    ),
                ],
                later,
            )
            self.infer(steps(False, E.now, E.equation, [("round", terms) for terms in rounds], [], claim))
            self.binary_round(E.equation, rounds, claim, h, a)
            E.equation = claim
            E.settle(claim, own[0])
            self.gather_in_E(h, [SENT], later)

        inverse, cancels = E.invert([eps, *ks])
        E.equation = E.advance(E.equation, [("scale", inverse())], map(inverse().inside, E.equation.terms), [cancels])
        old = [t for leaf in (*plain, totals[0]) for t in E.held(leaf)]
        new = E.trade(old, Work(old, plain + totals).run(), by=plain + totals)
        self.gather_in_E(pool.flat, [Var("mask", masks.size)], first=first, old=[t for t in new if not t.shown])
        E.trade(E.held(rider), others, by=[cancels, rider])
        return ks, inverse() * coin(eps)

    def gather_in_E(self, leaf, vs, later=(), first=0, old=None):
        """Terms on a leaf become one. Returns its weights, which leave out coins to come."""
        old, body = old or self.E.held(leaf), []
        for t in (t.clear_of(vs) for t in old):
            [f] = (f for f in t.fs if f.leaf is leaf)
            ties = (tie(v, a._replace(c=a.c - first)).fs[0] for v, a in zip(vs, f.args))
            body.append(Term(t.coef, t.bound, (*ties, *(g for g in t.fs if g is not f and g.head[1] not in later))))
        weights = self.E.define(f"weights on {leaf}", vs, *Work(body).run())
        self.E.trade(old, [total(weights(*vs) * leaf(*(first + v for v in vs)) * ones(later))], by=[weights])
        return weights

    def start_binary_rounds(self, rider, v, ks):
        work, other = Work(self.E.equation.terms), Var("other", v.size)
        for cell in (summands := [cell for cell in work.cells if cell.term != rider]):
            work.copy(cell, v.aff, other, (*cell.term.fs[:-1], cell.term.fs[-1].sub({v: other.aff})))
        work.steps += [
            ("start", k, [some((a, v.aff) if cell in summands else None) for cell in work.cells])
            for a, k in enumerate(ks)
        ]
        work.cells[-1].term = ones(ks[::-1]) * rider
        for cell in summands:
            bound, fs = cell.term.bound, eq(ks, v).fs + eq(ks, other).fs + cell.term.fs[1:]
            work.apply(
                cell,
                ("order", List(bound), List(single(("tie", len(ks)), v, other).fs + fs)),
                Term(cell.term.coef, bound, fs),
            )
            work.steps.append(("rw", 0, "untie"))
        return self.E.record(self.E.equation, work, tuple(ks))

    # Opening

    def on_bitopen(self, root):
        E, x, row, (n, t, cell, *_) = self.E, self.roots[root], self.elements[root.folded.buffer], root.code
        (f, _, z, _, code, more), (card, i, _), coins = x.word, x.vs, [c for _, c in x.ks]
        col, q, position, s = variables(column=code.len, opened=t, position=n, point=more + 1)
        g = E.define("folded row", [col], placed([col], [(i, card)], row.leaf(card, i)))
        M = self.made("positions", (t, n), self.strings(root.weights), ("cells", n, t, cell))
        for a, toss in enumerate(x.tosses):
            self.watch(
                coins[3 * a].of.round,
                "luck",
                "halve",
                x.word,
                coins[: 3 * a],
                code.e,
                coins[3 * a : 3 * a + 3],
                toss,
                x.tosses[a + 1 :],
            )
            code = code._replace(e=toss[0][-1][0])
        self.watch(M.round, "luck", "cells", (*x.word[:4], code, more), coins, g, M, t, cell)
        rule = lined(
            x.word,
            x.W,
            g,
            columns := self.query(f, M, q, position, ROW),
            M,
            cell,
            x.tosses,
            x.ks,
            col,
            q,
            position,
            ROW,
            s,
        )
        is_fold = E.show(
            equal(x.fold(card, i), row.leaf(card, i)),
            [x.fold, x.in_columns, g],
            [(*E.infer(rule), ONE, {col: (i, card)})],
        )
        old = E.trade(E.held(x.fold), [renamed(term, {x.fold: row.leaf}) for term in E.held(x.fold)], by=[is_fold])

        inside, outside, _ = tests = claims(rule.needs)
        self.binary_opening(root, is_fold, g, tests[:2], (columns, M, f, q, position, ROW))
        eta, more = self.binary_draw("eta", t, s.size, work=self.F.engine.settings.work)
        E.join((inside, (eta, [q])), (outside, (more, [s])))
        x.opening = [
            -(vec(eta, q) * view(M)(q, position) * BASIS_AT_POINTS((i, card), position)).sum(q, position),
            -(vec(more, s) * view(z, BASIS)((i, card), s)).sum(s),
        ]
        x.weights = E.define(
            "weights on a folded row", [card, i], *(placed([card, i], [card, at], w) for at, w in x.parts), *x.opening
        )
        old = E.trade(old + E.held(g), [total(x.weights(card, i) * row.leaf(card, i))], by=[x.weights, g])
        if row.root:
            (later := self.roots[row.root]).islands.append((x, row.at, w := Y.power(H) * x.weights(card, (row.u, ROW))))
            E.trade(old, [total(w * later.words(card, row.at, ROW))], by=[row.leaf])
        E.absorb()


def total(t):
    return t.sum(*t.free)
