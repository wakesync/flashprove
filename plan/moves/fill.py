# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The index's rows, as definitions that read the matrices' strings and the tape's file alone. See spec/PROTOCOL.md, section 13."""

from collections import defaultdict
from itertools import accumulate
from types import SimpleNamespace

from plan.moves import rules
from plan.moves.algebra import Plain
from plan.moves.honest import fresh, placed
from plan.moves.indexed import HALF, L, halves
from plan.moves.rules import granted
from plan.moves.later import either
from plan.moves.syntax import (
    ONE,
    Aff,
    Law,
    Leaf,
    List,
    Term,
    Var,
    aff,
    define,
    equal,
    numbered,
    props,
    tie,
    variables,
    veil,
)


def raw(*sizes, first=0):
    """Variables under the kernel's own names."""
    return [numbered(n - 1, first + i) for i, n in enumerate(sizes)]


class Fills:
    def plane(self, m, name, kind, j, shape, room=0):
        """A leaf that the matrix's strings make, which nobody computes."""
        leaf, [(label, code)] = veil(Leaf(name, shape)), (
            (label, how[1]) for x, label, how in self.index.made if x is m.K
        )
        self.index.made.append(
            (leaf, label, ("matrix", code + 2**24 * (kind + 8 * j + 32 * room), leaf.tops, 2**127 * shape[0]))
        )
        self.index.leaves.append(leaf)
        return leaf

    def proves(self, claim, by=(), adding=()):
        work = either(claim, by, adding, 0)
        self.honestly(work.used, [claim], steps=work.steps)
        self.because(work.used, [claim], steps=work.steps)
        return [claim]

    def infers(self, rule):
        """It rests on a granted fact."""
        self.by_rule(rule)
        self.file_reason(rule.needs, rule.gives, rule.words, None, self.where, self.side, True)
        return rule.gives

    def grant(self, src, *claims):
        self.index.granted.append(("implies", List(src), List(), law := Law(props([]), props(claims))))
        return self.infers(granted(src, [], law, [], list(claims)))

    def one_of(self, M):
        self.index.granted.append(("oneHot", M, *M.shape))
        return self.infers(rules.hot(M, *variables(source=M.shape[0], target=M.shape[1], other_target=M.shape[1])))[0]

    def drawn_planes(self, m):
        """For each dealing, with the claim that they give K."""
        x, S, found = m.x, m.x.slots, []
        for j, ((k, _), d, start) in enumerate(zip(x.dealings, m.sides[0].dealings, accumulate(x.sums, initial=0))):
            F, room, run = (k + 1) * S >> k, d.b.size, d.own.size
            y = SimpleNamespace(
                k=k,
                F=F,
                **{
                    name: self.plane(m, name, kind, j, shape, room * (kind == 4))
                    for kind, (name, shape) in enumerate(
                        dict(
                            sign=(x.sides * S, 1),
                            slot=(x.sides * S, d.hi.size * self.cards << k),
                            letter=(x.sides * F, 16),
                            block=(x.sides * F, 2 * room),
                            half=(2**k, k + 1),
                        ).items(),
                        1,
                    )
                },
            )
            s, p, u, b, l, c, a, q = raw(x.sides, S, 2, run, 16, S >> k, 2**k, k + 1)
            place, f = Aff(0, ((S, s), (1, p))), Aff(0, ((F, s), (k + 1, c), (1, q)))
            factors = (
                y.sign(place, 0)
                * y.slot(place, Aff(0, ((2**k, c), (1, a))))
                * y.half(a, q)
                * y.block(f, Aff(0, ((room, u), (1, b))))
                * y.letter(f, l)
            )
            [y.product] = self.grant(
                [y.block, m.K, y.sign, y.slot, y.half, y.letter],
                equal(m.K(place, Aff(start, ((16 * run, u), (16, b), (1, l)))), factors.sum(c, a, q)),
            )
            y.vs, (i, other, side) = (s, p, u, b, l), variables(first_sum=x.sides * F, other_block=room, other_half=2)
            y.cell = define("block", [i, HALF, d.b], (tie(d.b, d.own) * y.block(i, room * HALF + d.own)).sum(d.own))
            y.by = self.proves(
                equal(
                    y.cell(i, HALF, d.b) * y.cell(i, side, other),
                    tie(HALF, side) * tie(d.b, other) * y.cell(i, HALF, d.b),
                ),
                [y.cell, self.one_of(y.block)],
            )
            y.by += (
                [self.one_of(y.slot)]
                if j
                else [
                    *self.grant([y.slot], equal(y.slot(place, z := raw(y.slot.shape[1], first=2)[0]), tie(p, z))),
                    self.as_halves(y.half, k),
                ]
            )
            found.append(y)
        return found

    def as_halves(self, half, k):
        (a, q), ways = variables(address=2**k, value=k + 1), [
            raw(2 ** (k - 1 - n % k), 2, 2 ** (n % k)) for n in range(k + 1)
        ]
        bits = self.grant(
            [half],
            *(
                equal(half(Aff(0, ((2 * w.size, u), (w.size, t), (1, w))), n), tie(t, int(n < k)))
                for n, (u, t, w) in enumerate(ways)
            ),
        )
        fine = [
            (
                *self.proves(equal(half(vs, n), halves(k)(n, vs)), [halves(k)], [(known, -ONE)]),
                -(tie(q, n) * tie(a, vs)).sum(*vs),
            )
            for n, (known, vs) in enumerate(zip(bits, map(tuple, ways)))
        ]
        same = equal(half(a, q), halves(k)(q, a))
        return self.proves(same, adding=fine + [(self.in_ranges(q, [1] * q.size), -t) for t in same.terms])[0]

    def true_planes(self, new):
        """Fills 'new', which maps a leaf on the rows to its definition."""
        for m in self.matrices.values():
            drawn = self.shared(("planes", m.K), lambda: self.drawn_planes(m))
            for s in m.sides:
                (card, col), (block, low), row = s.vs, s.digits, Var("row", s.planes[0].shape[1])
                X, cubes = s.side * m.x.slots + aff((block, card, low)), []
                terms = [tie(row, 1) * drawn[0].sign(X, 0)]
                for d, y in zip(s.dealings[1:], drawn[1:]):
                    (at, value), a = d.cube.runs[0], Var("address", 2**y.k)
                    cubes.append((y.sign(X, 0) * y.slot(X, (d.hi, d.owner, a)) * y.half(a, value)).sum(a))
                    terms += [
                        (tie(row, at + value) * cubes[-1]).sum(value, d.hi, d.owner),
                        *(
                            (tie(row, at + v) * y.slot(X, vs)).sum(*vs)
                            for at, v in d.cube.runs[1:]
                            for vs in [(*d.cube.digits[::-1], d.owner, a)]
                        ),
                    ]
                new[s.planes[0]] = define(
                    "planes", [card, row, col], *((tie(col, s.digits) * t).sum(*s.digits) for t in terms)
                )
                for j, (d, y, planes) in enumerate(zip(s.dealings, drawn, s.planes[1:])):
                    row, col, q = variables(row=planes.shape[1], col=planes.shape[2], half_of_cube=y.k + 1)
                    f = s.side * y.F + aff((d.cell, d.owner, q))
                    terms = [
                        (tie(row, L) * y.letter(f, L)).sum(L),
                        *(
                            (tie(row, at + v) * y.cell(f, HALF, d.mix.digits[::-1])).sum(HALF, *d.mix.digits)
                            for at, v in d.mix.runs[1:]
                        ),
                    ]
                    new[planes] = define(
                        "planes", [d.owner, row, col], *((tie(col, 16 * d.cell + q) * t).sum(d.cell, q) for t in terms)
                    )
                    true, (cube, mix) = primed(d.true, new), map(new.get, (d.cube, d.mix))
                    by = self.proves(
                        equal(mix.claim.terms[0], (tie(d.q, q) * y.letter(f, L) * y.cell(f, HALF, d.b)).sum(q)),
                        [mix, new[planes], y.by[0]],
                    )
                    if j:
                        value = d.cube.runs[0][1]
                        by += self.proves(
                            equal(
                                cube(card, s.digits, d.owner, d.hi, d.q), (tie(d.q, value) * cubes[j - 1]).sum(value)
                            ),
                            [cube, new[s.planes[0]], y.by[1]],
                        )
                    else:
                        by += (cube, new[s.planes[0]], *y.by[1:])
                    values = dict(zip(y.vs, (s.side, (block, card, low), HALF, d.own, L)))
                    self.proves(true, [new[d.K], *by, y.cell], [(y.product, -tie(m.block, d.own).sum(d.own), values)])

    def true_tape(self, t, new):
        [digits], [same], row = t.digits, t.same, Var("row", t.rows.shape[1])
        new[t.rows] = define(
            "rows",
            [t.vs[0], row, t.vs[1]],
            *((tie(row, at + v) * D(t.vs, v)).sum(v) for D, (at, v) in zip(digits, t.runs)),
        )
        for claim in same:
            self.proves(primed(claim, new), [new[t.rows]])

    def lay(self, new, weights, name, shows, *bare):
        """Adds what lies under the tensors in 'new', down to the rows. Returns for each layer the claim that it lies there."""
        tensors, laid = [x for x in new if hasattr(x, "layers")], {}
        for depth in range(3):
            terms = defaultdict(list)
            for x in dict.fromkeys(tensor.layers[depth] for tensor in tensors):
                [entry, t], [under] = x.claim.terms, x.reads
                terms[under] += [
                    u.sum(*(v for v in u.free if v not in vs))
                    for vs in [fresh(*under.shape)]
                    for u in placed(vs, t.fs[-1].args, Term(1, (), t.fs[:-1]) * rules.renamed(entry, new))
                ]
                laid[x] = under
            new |= {
                x: define(
                    name if x is weights else x.name,
                    vs := fresh(*x.shape),
                    *own,
                    *(placed(vs, bare, weights(*bare)) if bare and x is weights else ()),
                )
                for x, own in terms.items()
            }
        return {x: shows(rules.renamed(x.claim, new), [new[under]])[0] for x, under in laid.items()}

    def define_index(self):
        V, new = self.third.V, {}
        self.true_planes(new)
        self.taped and self.true_tape(self.t, new)
        for rows, vs, same in self.files:
            new[rows] = define(
                "steps",
                free := rows.claim.free,
                *((tie(free[2], vs[2:]) * -t.at(dict(zip(vs, free[:2])))).sum(*vs[2:]) for t in same.terms[1:]),
            )
            self.proves(primed(same, new), [new[rows]])
        laid = self.lay(new, V, V, self.proves)
        for twin, (claim, leaves) in self.index.owed.items():
            work = Plain(twin.terms, [laid.get(x) or new.get(x, x) for x in leaves]).finish(
                [(primed(claim, new), -ONE, twin.names)]
            )
            self.honestly(work.used, [twin], steps=work.steps)
            self.because(work.used, [twin], steps=work.steps)


def primed(claim, new):
    """The claim on the twins, which are made as needed."""

    def twin(leaf):
        if leaf not in new and leaf.move and [x for x in leaf.reads if twin(x) is not x]:
            new[leaf] = define(leaf.name, leaf.move[2], *(rules.renamed(t, new) for t in leaf.move[3]))
        return new.get(leaf, leaf)

    return rules.renamed(claim, {x: twin(x) for x in claim.leaves})
