# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hand-over and the proof of the tape (spec/PROTOCOL.md, section 12). From the hand-over on, the first branch's replay speaks for all."""

from collections import ChainMap
from fractions import Fraction
from functools import cached_property
from itertools import accumulate
from types import SimpleNamespace

from plan.moves.algebra import Cell
from plan.moves.rules import granted
from plan.moves.schedule import EQUATION
from plan.moves.sumchecks import eq_leaf
from plan.moves.syntax import (
    ONE,
    Aff,
    Claim,
    Law,
    Leaf,
    List,
    Var,
    aff,
    define,
    equal,
    product,
    props,
    tie,
    variables,
    veil,
    volume,
)
from plan.moves.weights import eq_at, fold_entry, under_b
from plan.program import log2
from plan.tape import DIGITS, FANS

SIDE = Var("side of a gate", 2)


def filed(law, src, ghosts):
    """How the kernel lists a law that rests on these leaves."""
    return Law(props([]), props([("follows", List(zip(src, src)), List(ghosts), law.needs[0], law.gives[0])]))


class Taped:
    handed = None

    @cached_property
    def taped(self):
        for _, fields in self.notes("handover"):
            for sheet in fields["outs"]:
                sheet.dealt = sheet.handed
            return True

    # The index of tapes

    def tapes(self, tape, c, count):
        """The rows, and for each listed tape its digits and the claims that the rows are these."""

        def digits(d, e):
            leaf = Leaf(f"digit {e} of tape {d}", (2 * tape.gates * self.cards, 2 ** tape.widths[e]), shown=True)
            leaf.data = "digit", d + (self.p.once and (7 if self.of_guard else 3)), *tape.digits()[e]
            self.index.leaves.append(leaf)
            return veil(leaf)

        self.matrices
        k, col = variables(card=self.cards, gate=2 * tape.gates)
        x = SimpleNamespace(vs=(k, col), digits=[[digits(d, e) for e in range(DIGITS)] for d in range(count)])
        x.runs = list(
            zip(
                accumulate((2**w for w in tape.widths), initial=0),
                (Var(f"v{e}", 2**w) for e, w in enumerate(tape.widths)),
            )
        )
        x.rows = self.weight(c, 0)
        x.same = [
            [self.of_index(equal(x.rows(k, at + v, col), D((k, col), v))) for D, (at, v) in zip(*x.digits, x.runs)]
        ]
        return x

    # The hand-over

    def on_shares(self, shares):
        for fold, share in shares.items():
            x = self.word_of(fold)
            (card, *others), entry = x.last.vs, fold_entry(x, x.fold.sums[-1], x.last.vs)
            value = self.array(share, card=card, fold=self.folds).sum(card)
            x.share = Claim([-value, under_b(x, entry)])
            self.holds(
                x.share,
                self.fills(
                    share, dict(card=card, fold=self.folds), (x.last.on_run * x.last.on_word * entry).sum(*others)
                ),
            )
            self.trade(x.last.terms, [(x.last.on_fold * value).sum(self.folds)], by=[x.share])

    def on_handover(self, tape, outs):
        for check in () if self.tie else self.small_checks():
            self.add("steps", check, [], [], check)
        weights = [self.dense_sheet(sheet, sheet.size)[0] for sheet in outs]
        equation, (*firsts, last) = self.end_equation(), accumulate((sheet.size for sheet in outs), initial=0)
        assert len(equation.terms) == 1 + len(outs), f"terms are left:{equation}"
        k, i = variables(card=self.cards, output=last + 1)
        terms = [(tie(i, first + j) * w(k, j)).sum(j) for w, first in zip(weights, firsts) for j in w.claim.free[1:]]
        self.handed = SimpleNamespace(
            equation=equation,
            out=define("outputs", [k, i], *terms, -tie(k, 0) * tie(i, last) * equation.terms[0]),
            outs=list(zip(firsts, outs)),
        )
        for sheet in outs:
            sheet.dealt = []

    def close(self, branches):
        branches[1:] and self.catch_up()
        self.all, self.side, told = branches, None, set(getattr(self, "entries", ()))
        for name in self.known_to_provers:
            late = (
                {x: why for x, why in self.truths.items() if isinstance(x, Claim) and all(t.shown for t in x.terms)}
                if name == "truths"
                else {}
            )
            for b in branches:
                setattr(b, name, ChainMap(*[late] * (b is self), getattr(b, name), late))
        self.go_on()
        for name in self.known_to_provers * (not branches[1:]):
            setattr(self, name, dict(getattr(self, name)))
        self.branches, self.side = branches, 0
        for b in branches[1:] * self.plans:
            b.entries |= {leaf: x for leaf, x in self.entries.items() if leaf not in told}
        return self

    known_to_provers = ()

    def on_cells(self, tape, cells, index):
        self.side = 0
        t = self.t = self.tapes(tape, index, len(self.all))
        (k, col), g, U, G, t.tape = t.vs, log2(tape.cells), tape.U, tape.gates, tape
        a, j, r = variables(address=self.cards << g, cell=tape.cells, input=tape.blocks[-1] * U)
        t.cell, t.j, t.x = (
            (C := define("cells", [k, j], self.array(cells, card=k, j=j)))(k, j),
            j,
            Leaf("inputs", [r.size * self.cards], shown=True),
        )
        t.y = [
            define(
                "words",
                [n := Var("any input", t.x.shape[0])],
                (tie(n, n.size - volume(vs) + aff(vs)) * self.by_card(*vs)).sum(*vs),
            )
            for vs in ([self.by_card.claim.free] if self.p.header["tape"].get("words") else [])
        ]
        for y in t.y:
            y.shown = False
        W = t.W = define("cells", [a], (tie(a, 2**g * k + j) * t.cell).sum(k, j))
        t.levels = [[define("digit", [k, col, v], t.rows(k, at + v, col)) for at, v in t.runs]]
        while len(level := t.levels[-1]) > 1:
            pairs = [
                (low, high, *variables(both=low.shape[2] * high.shape[2], low=low.shape[2], high=high.shape[2]))
                for low, high in zip(level[::2], level[1::2])
            ]
            t.levels.append(
                [
                    define("digits", [k, col, v], (tie(v, (y, x)) * low(k, col, x) * high(k, col, y)).sum(y, x))
                    for low, high, v, x, y in pairs
                ]
            )
        A = t.A = define("read", [k, col], (level[0](k, col, a) * W(a)).sum(a))
        *starts, last, _ = accumulate((n * U for n in tape.blocks), initial=0)
        t.blocks = [
            (start, first, *variables(record=n * U, fan=f))
            for start, first, n, f in zip(
                starts, accumulate((f * n * U for f, n in zip(FANS, tape.blocks)), initial=0), tape.blocks, FANS
            )
        ]
        t.rule = Claim(
            [
                -t.cell,
                *((tie(j, last + r) * x((r, k))).sum(r) for x in (t.x, *t.y)),
                *(
                    (tie(j, start + s) * A(k, first + aff((s, f))) * A(k, G + first + aff((s, f)))).sum(s, f)
                    for start, first, s, f in t.blocks
                ),
            ]
        )
        products = [
            (t.cell.at({j: first + i}), leaf(k, i), i)
            for first, sheet in self.handed.outs
            for leaf in [self.leaves[sheet.buffer]]
            for i in leaf.claim.free[1:]
        ]
        i = self.handed.out.claim.free[1]
        t.products, start = products, Claim(
            [*((x * y).sum(k, v) for x, y, v in products), -t.cell.at({k: 0, j: i.top})]
        )
        t.solution = Leaf("solution", W.shape)
        t.filled = self.makes(C, [k, j], t.solution(2**g * k + j))  # Their sheet also holds the masks that hide them.
        self.holds(C.claim, t.filled + self.fills(cells, dict(card=k, j=j), t.solution(2**g * k + j)))
        vs, us = [v for _, v in t.runs], [Var(f"u{e}", v.size) for e, (_, v) in enumerate(t.runs)]

        def solved(W, digits):
            def read(first, s, f, vs):
                return product(D(Aff(first, ((2 * G, k), (f.size, s), (1, f))), v) for D, v in zip(digits, vs)) * W(
                    vs[::-1]
                )

            return [
                *(
                    equal(
                        W(Aff(start, ((2**g, k), (1, s)))),
                        (read(first, s, f, vs) * read(G + first, s, f, us)).sum(f, *vs[::-1], *us[::-1]),
                    )
                    for start, first, s, f in t.blocks
                ),
                equal(W(Aff(last, ((2**g, k), (1, r)))), *(x(Aff(0, ((self.cards, r), (1, k)))) for x in (t.x, *t.y))),
            ]

        for self.side, (b, digits) in enumerate(zip(self.all, t.digits)):
            x = b.handed
            x.digits, x.cells, x.gives = digits, solved(W, digits), equal(W(Aff(0, ((2**g, k), (1, i)))), x.out(k, i))
            gathered = self.show(
                equal(A(k, col), (product(D((k, col), v) for D, v in zip(digits, vs)) * W(vs[::-1])).sum(*vs)),
                [A, *sum(t.levels, []), *t.same[self.side]],
            )
            is_cell = self.show(equal(W(2**g * k + j), t.cell), [W])
            for claim, (first, *_, s, _) in zip(x.cells, [*t.blocks, (last, r, 0)]):
                self.show(claim, [gathered], [(t.rule, ONE, {j: first + s}), (is_cell, -ONE, {j: first + s})])
            outputs = self.show(equal(t.cell.at({j: i}), x.out(k, i)), adding=[(x.gives, -ONE), (is_cell, ONE, {j: i})])
            self.show(x.equation, [outputs, x.out], [(start, -ONE)])
            b.true_cells(self, solved, start, gathered, is_cell, outputs)
        self.side, self.cells, self.met, self.last_merge = None, list(map(Cell, start.terms)), set(), self.now
        self.add("hand_over")
        self.add("steps", start, [], [], EQUATION)

    def with_inputs(self, pieces):
        """Each branch's outputs follow from the inputs by the definitions that lie between."""
        self.end_waiting()
        x, fed = self.t.x, {leaf for _, term in pieces for leaf in term.leaves} | {
            leaf for y in self.t.y for leaf in y.reads
        }
        define(
            x,
            [j := Var("any input", x.shape[0])],
            *((tie(j, first + aff(term.free)) * term).sum(*term.free) for first, term in pieces),
        )
        for self.side, b in enumerate(self.branches):
            needs, data, strange, seen, todo = (
                [x.claim, *(y.claim for y in self.t.y)],
                [],
                set(),
                set(fed),
                [(b.handed.out, None)],
            )
            while todo:
                leaf, claim = todo.pop()
                if claim:
                    needs.append(claim)
                elif leaf not in seen:
                    seen.add(leaf)
                    if leaf in self.data and self.data[leaf][0] in ("dense", "pick") and not hasattr(leaf, "relaid"):
                        data.append(leaf)
                        continue
                    if not (hasattr(leaf, "relaid") or leaf.move and leaf.move[0] == "define" and not leaf.fed):
                        strange.add(leaf.name)
                        continue
                    claim = getattr(leaf, "relaid", None) or equal(leaf(*leaf.move[2]), *leaf.move[3])
                    self.known.setdefault(claim, None)
                    todo += [(leaf, claim), *((y, None) for y in list(claim.leaves)[:0:-1])]
            assert not strange, f"the tape reads {strange}"
            law = Law(props(needs := needs + b.handed.cells), props([b.handed.gives]))
            self.laws[filed(law, src := b.handed.digits + data, [])] = None
            b.by_rule(rule := granted(src, [], law, needs, [b.handed.gives]))
            self.infer(rule)
        self.side = 0

    # The closing

    def on_tape(self, tape, shares):
        for fold in shares:
            x, coins = self.word_of(fold), shares[fold]
            self.fresh_weights(x.last, coins)
            x.last.terms = self.join(x.share, x.last.on_fold)[1:]

    def on_gates(self, tape, tau, gamma, s, old):
        t, (k, col), ks, G = self.t, self.t.vs, self.point(tau), tape.gates
        unit, low, i, high = variables(unit=tape.units, low=tape.U, one_gate=G, high=G // tape.U)
        fine = Claim(x.at({t.j: (unit, low)}) for x in t.rule.terms)
        self.show(t.rule, adding=[(fine, -tie(t.j, (unit, low)).sum(unit, low))])
        self.holds(fine, adding=[(t.rule, -ONE, {t.j: (unit, low)})])
        gamma, on_card, on_cell = (
            self.array(gamma),
            eq_at(ks[log2(tape.cells) :], k),
            [eq_at(ks[tape.unit :], unit), eq_at(ks, low)],
        )
        _, _, *gates = self.join(fine, gamma, *on_cell, *[on_card] * bool(k.top))
        for y in t.y:
            row = Var("unit of words", self.by_card.shape[0] // low.size)
            on_row = on_card * gamma * on_cell[0].at({unit: unit.size - row.size + row})
            self.claim_rows(
                c := self.F.words.handle,
                0,
                on_row,
                on_cell[1],
                [gates.pop(0)],
                (k, row, low),
                Fraction(c.long_rows.tensors[0].axes["col"], low.size),
                by=[y, self.by_card],
            )
        on_gate = define(
            "on gates",
            [i],
            *(
                (tie(i, first + aff((r, f))) * tie((unit, low), start + r) * gamma * product(on_cell)).sum(
                    r, f, unit, low
                )
                for start, first, r, f in t.blocks
            ),
        )
        part = self.summand(
            s, dict(card=k, i=i), [on_card, on_gate(i)], [t.A(k, i), t.A(k, G + i)], old=gates, by=[on_gate]
        )
        for pair, (x, y, v) in zip(old, t.products):
            self.summand(pair, dict(card=k, i=v), [], [x, y])

        s, [a] = (yield "cell_sums", tape)["s"], t.W.claim.free
        owner, j = variables(owner=self.cards, any_cell=a.size // self.cards)
        on_side, [H], at = (
            define("on sides", [SIDE], *(tie(SIDE, n) * coef for n, coef in enumerate(part.coefs))),
            t.levels[-1],
            (SIDE, high, low),
        )
        on = [part.eq(k), eq_at(part.point[tape.unit :], high), eq_at(part.point, low)]
        pushed = define("pushed", [a], (on_side(SIDE) * product(on) * H(k, at, a)).sum(k, *at))
        part = self.summand(
            s,
            dict(card=owner, j=j),
            [],
            [pushed((owner, j)), t.W((owner, j))],
            old=part.terms,
            by=[t.A, pushed, on_side, *part.eq(i).leaves, *product(on[1:]).leaves],
        )

        pairs, sigma = (yield "halving", tape)["pairs"], part.point
        self.unfold(part.terms[1:], t.W)
        self.unfold(self.held(*t.cell.leaves), *t.cell.leaves)
        tables, coefs = [eq_leaf(sigma, a.size)], [part.coefs[0] * on_side(SIDE)]
        nodes = [define("node", t.vs, (tables[0](a) * H(k, col, a)).sum(a))]
        olds = self.trade(
            part.terms[:1],
            [(coefs[0] * product(on) * nodes[0](k, at)).sum(k, *at)],
            by=[pushed, *nodes, *tables, *part.eq(owner, j).leaves],
        )
        for depth in range(log2(DIGITS))[::-1]:
            above, tables = list(zip(tables, nodes, t.levels[depth + 1])), [
                eq_leaf(sigma[shift : shift + bits], 2**bits) for shift, bits in tape.digits(2**depth)
            ]
            nodes = [
                define("node", t.vs, (table(v) * H(k, col, v)).sum(v))
                for table, H in zip(tables, t.levels[depth])
                for v in H.claim.free[2:]
            ]
            parts = []
            for n, (s, coef, old, parent) in enumerate(zip(pairs, coefs, olds, above)):
                both = nodes[2 * n : 2 * n + 2]
                apart = self.show(
                    equal(parent[1](*t.vs), product(x(*t.vs) for x in both)),
                    [*parent, *both, *tables[2 * n : 2 * n + 2]],
                )
                parts.append(
                    self.summand(
                        s,
                        dict(card=k, side=SIDE, high=high, low=low),
                        [coef, *on],
                        [x(k, at) for x in both],
                        old=[old],
                        by=[apart],
                    )
                )
            pairs = (yield "halving", tape).get("pairs")
            on, coefs, olds = (
                [parts[0].eq(v) for v in (k, high, low)],
                [coef * x.eq(SIDE) for x in parts for coef in x.coefs],
                [term for x in parts for term in x.terms],
            )
        row = Var("row", t.rows.shape[1])
        on_row = define(
            "on digits",
            [row, SIDE],
            *((tie(row, first + v) * coef * table(v)).sum(v) for (first, v), coef, table in zip(t.runs, coefs, tables)),
        )
        self.claim_rows(
            self.F.engine.given["index/tape"],
            0,
            on[0] * on_row(row, SIDE) * on[1],
            on[2],
            olds,
            (k, (row, SIDE, high), low),
            2 * high.size,
            by=[on_row, *nodes, *t.levels[0]],
        )
