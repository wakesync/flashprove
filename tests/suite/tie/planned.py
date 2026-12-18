# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The plan's side: messages, covers and bounds as lean/KL/Plan.lean defines them (Look.cover, Look.needs), and the masks' factors at random coins.

A leaf is named by its number. Side 0 is the schedule, and side 1 the plan. The fields are F, E, G and L (late, modulo the drawn prime).
"""

import re
import sys
from hashlib import blake2b
from math import prod

sys.setrecursionlimit(10**8)
P = 2**128 - 9 * 2**32 + 1
UNITS = 2**20 - 1
EXP, LOG = [0] * (2 * UNITS), [0] * (UNITS + 1)
x = 1
for i in range(UNITS):
    EXP[i] = EXP[i + UNITS] = x
    LOG[x] = i
    x = x << 1 ^ (x >> 19) * (1 << 20 | 9)
LEAVES = re.compile(rb"(?:leaf|power) (\d+)")
INDEX, INDEX_COLUMNS = 2**24 + 2, 2**24 + 4
MADE = dict(points=0, groups=2, spots=2, far=1, lanes=1, ext=1, cells=3, prime=0, late=1, third=1, expo=1, wires=2)
MADE |= dict(many=2, bytes=3, lot=10)
ITEMS = dict(value=1, rows=4, entry=2, residue=4, pair=2, told=3)
VECTORS = dict(F="scalars", E="elems", L="lateMasks", G="pairs")
# The field, and the places of the entries and of the vector of masks, if it is named
STACKS = dict(stack=("F", 1, 0), extStack=("E", 2, 0), fairStack=("L", 6, 3), thirdStack=("G", 3, 2))
# What stands ahead of the list of terms: n a number, v a variable, V a list of variables
BOUNDED = dict(body=("VV", "F"), coefs=("vV", "F"), lateCoefs=("vvV", "L"))
WHOLE = dict(extCoefs="nvV", thirdCoefs="nvV", extCube="nVV", low="V")
GHOSTS = dict(sum="V", sumG="V", exp="V", digits="V", residue="nV", quotient="n")


class Fp:
    of = staticmethod(lambda n: n % P)
    add = staticmethod(lambda a, b: (a + b) % P)
    mul = staticmethod(lambda a, b: a * b % P)
    power = staticmethod(lambda a, n: pow(a, n, P))
    flip = staticmethod(lambda a: (1 - a) % P)


class F2:  # a stand-in for E and G: any field of characteristic 2 tests these identities
    of = staticmethod(lambda n: n & 1)
    add = staticmethod(lambda a, b: a ^ b)
    mul = staticmethod(lambda a, b: EXP[LOG[a] + LOG[b]] if a and b else 0)
    power = staticmethod(lambda a, n: 1 if n == 0 else EXP[LOG[a] * n % UNITS] if a else 0)
    flip = staticmethod(lambda a: a ^ 1)


def coin(F, toss, i):
    n = int.from_bytes(blake2b(b"%d %d" % (toss, i), digest_size=24).digest(), "little")
    return 2 + n % (P - 2) if F is Fp else 2 + n % (UNITS - 1)


class Secret(Exception):
    """A leaf has no public value."""


def width(leaf):
    return 16 if leaf < 2**32 else 8


def under(leaves):
    """The leaves behind the names that terms outside F use."""
    return [i >> 3 for i in leaves if i % 8 not in (5, 6)]


def parsed_term(raw):
    """The coefficient, the bound variables, and the factors (kind, head, arguments). An argument is a number and a list of (multiple, variable)."""
    t = raw.split()
    coef, count, i = int(t[0]), int(t[1]), 2
    bound = [(int(t[i + 2 * k]), int(t[i + 2 * k + 1])) for k in range(count)]
    i += 2 * count + 1
    factors = []
    for _ in range(int(t[i - 1])):
        kind, args = t[i], []
        n = {b"leaf": 1, b"power": 1, b"tie": 1, b"vec": 2}.get(kind, 3)
        head = tuple(map(int, t[i + 1 : i + 1 + n]))
        i += 2 + n
        for _ in range(int(t[i - 1])):
            c, m = int(t[i]), int(t[i + 1])
            args.append((c, [(int(t[k]), (int(t[k + 1]), int(t[k + 2]))) for k in range(i + 2, i + 2 + 3 * m, 3)]))
            i += 2 + 3 * m
        factors.append((kind, head, args))
    return coef, bound, factors


class Reader:
    def __init__(self, words, at=0):
        self.words, self.at = words, at

    def num(self):
        self.at += 1
        return int(self.words[self.at - 1])

    def word(self):
        self.at += 1
        return self.words[self.at - 1].decode()

    def list(self, f=None):
        return [(f or self.num)() for _ in range(self.num())]

    def var(self):
        return self.num(), self.num()

    def nums(self, n):
        return [self.num() for _ in range(n)]

    def terms(self, ahead):
        for x in ahead:
            self.num() if x == "n" else self.var() if x == "v" else self.list(self.var)
        return self.list()


class Lazy(dict):
    """Rows of text, split when they are read."""

    def __init__(self, skip=0):
        self.skip = skip

    def __getitem__(self, k):
        return dict.__getitem__(self, k).split()[self.skip :]

    def get(self, k):
        return self[k] if k in self else None

    def items(self):
        return ((k, self[k]) for k in self)


class Plan:
    def __init__(self, moves, plans, batch):
        self.terms, self.claims = ({}, {}), ({}, {})
        self.read_moves(moves)
        self.read_plans(plans)
        self.item = {}
        for x in self.items:
            self.item.setdefault(x[1], []).append(x)
        self.entries = {x[1:3] for x in self.items if x[0] in ("entry", "residue", "pair")}
        self.random = {  # kind and slot
            i: (t[0].decode(), int(t[2] if t[0] == b"lateMasks" else t[1]))
            for i, t in self.own.items()
            if t[0] in (b"random", b"scalars", b"words", b"elems", b"longs", b"pairs", b"lateMasks")
        }
        self.vectors = {i for i, (kind, _) in self.random.items() if kind in VECTORS.values()}
        self.parsed, self.memo, self.term_bounds = {}, {}, {}
        # A one-time proof has the kept tails in its slots 0 and 1.
        self.bounds = (
            dict.fromkeys(range(13), 0) if batch else {0: 0, 3: 0, 5: 0, 1: 1, 2: 1, 4: 1, 8: 1, 6: 2, 9: 2, 10: 2}
        )

    def rows(self, path, side):
        """The rows that aren't terms or claims, with their words."""
        for row in open(path, "rb"):
            if row[:2] in (b"T ", b"C "):
                n, _, text = row[2:].partition(b" ")
                (self.terms if row[0] == 84 else self.claims)[side][int(n)] = text
            elif row[:2] != b"L ":
                yield row, row.split()

    def read_moves(self, path):
        self.events, self.drawn, self.data, self.counts, self.base, self.shape = [], {}, {}, [], set(), {}
        self.tables, self.moved = {}, Lazy()
        for row, t in self.rows(path, 0):
            r = Reader(t, 1)
            if t[0] == b"M":
                self.read_move(row, t)
            elif t[0] == b"B":
                self.tables[int(t[1])] = int(t[2])
            elif t[0] == b"head":
                self.skip, self.kept_rows, self.tails = map(int, t[6:9])
            elif t[0] in (b"data", b"own"):
                shapes = dict(r.list(lambda: (r.num(), r.list())))
                self.base |= shapes.keys()
                self.shape |= shapes
                self.clients = [*shapes]  # The row "own" is the last.
            elif t[0] == b"given":
                self.data[int(t[1])] = t[2].decode(), [*map(int, t[4:])] if t[2] in (b"dense", b"pick") else None
            elif t[0] == b"certs":
                r.list(lambda: r.nums(8))
                self.cards = r.list()

    def read_move(self, row, t):
        kind, r = t[2], Reader(t, 3)
        if kind == b"define":
            self.moved[int(t[3])] = row
            if int(t[3]) == INDEX_COLUMNS:
                _, bound, factors = parsed_term(self.terms[0][int(t[-1])])
                sizes = int(t[5]) + 1, bound[0][0] + 1, int(t[7]) + 1
                self.events.append(("query", INDEX_COLUMNS, factors[1][1][0], factors[0][1][0], *sizes))
        elif kind == b"ghost":
            self.moved[int(t[4]) if t[3] != b"isRef" else self.tables[int(t[4])]] = row
        elif kind == b"send":
            i = r.num()
            self.shape[i] = r.list()
            self.events.append(("send", i, prod(a + 1 for a in self.shape[i])))
        elif kind == b"commit":
            i, n, rows = r.nums(3)
            self.events.append(("commit", i, n, rows))
            self.shape[i] = [n - 1, rows - 1]
        elif kind == b"query":
            v = r.nums(8)
            self.events.append(("query", v[0], v[1], v[2], v[3] + 1, v[5] + 1, v[7] + 1))
            self.moved[v[0]] = row
        elif kind == b"draw":
            work, counts, toss = r.num(), r.list(), len(self.counts)
            self.counts.append(counts)
            for _ in range(r.num()):
                i, label, made = r.num(), r.num(), r.word()
                more = (
                    r.list() if made == "bits" else r.nums(MADE[made]) if made != "matrix" else r.terms("n") + r.nums(1)
                )
                self.drawn[i] = toss, sum(counts[:label]), made, more
            self.events.append(("draw", work, toss))

    def read_plans(self, path):
        self.own, self.bare, self.checked = Lazy(4), set(), set()
        for row, t in self.rows(path, 1):
            r = Reader(t, 1)
            if t[0] == b"A":
                assert t[1:3] == [b"act", b"own"] and int(t[3]) not in self.own
                self.own[int(t[3])] = row
            elif t[0] == b"items":
                self.items = r.list(lambda: (kind := r.word(), *r.nums(ITEMS[kind])))
            elif t[0] == b"answers":
                found = r.list(lambda: r.nums(3))
                self.answers = {x[0]: x[1] for x in found if x[0] > 1}
                self.more, self.skips = ({x[1]: x[2] for x in found if x[0] == kind} for kind in (0, 1))
            elif t[:2] == [b"solve", b"made"]:
                self.bare.add(int(t[2]))
            elif t[:2] == [b"solve", b"check"]:
                first = int(self.claims[1][int(t[2])].split()[2])
                self.checked.add(parsed_term(self.terms[1][first])[2][0][1][0])
            elif t[0] == b"plans":
                assert t[1] == b"1"
            elif t[0] == b"plan":
                self.mask = r.terms("V")

    def term(self, side, n):
        if len(self.parsed) > 200000:
            self.parsed.clear()
        if (t := self.parsed.get((side, n))) is None:
            t = self.parsed[side, n] = parsed_term(self.terms[side][n])
        return t

    def random_shape(self, i):
        k, r = self.random[i][0], Reader(self.own[i], 2)
        return r.list() if k in ("random", "words") else [int(self.own[i][3 if k == "lateMasks" else 2])]

    def volume(self, i):
        return prod(a + 1 for a in self.random_shape(i))

    def value(self, field, i, where):
        """An entry of a public leaf."""
        key = field, i, where
        if (v := self.memo.get(key)) is None:
            v = self.memo[key] = self.computed(field, i, where)
        return v

    def computed(self, field, i, where):
        F = F2 if field in "EG" else Fp
        if field != "F":
            j, kind = i >> 3, i % 8
            if kind == 5:
                return 2
            if kind == 6:
                return (P + 1) // 2 if field == "L" else 12345
            if j in self.drawn and self.drawn[j][2] == dict(L="late", E="ext", G="third")[field]:
                return coin(F, self.drawn[j][0], self.drawn[j][1] + where[0])
            t = self.moved.get(j)
            how = dict(L=b"residue", E=b"sum", G=b"sumG")[field]
            if t and t[2:4] == [b"ghost", b"is"] and t[5] == how and j not in self.own:
                r = Reader(t, 6 + (field == "L"))
                return self.body(field, 0, r.list(r.var), r.list(), where)
            if kind:
                raise Secret(i)
            v = self.value("F", j, where)
            v = v - P if v > P // 2 else v
            return F.of(v)
        if i in self.drawn:
            now, first, kind, a = self.drawn[i]
            if kind not in ("points", "far", "many"):
                raise Secret(i)
            c = coin(F, now, first + where[0])
            return c if kind == "points" or not a[0] else a[0] * c * c % P
        if i in self.data and self.data[i][0] == "dense":
            f = 0
            for a, top in zip(where, self.shape[i]):
                if a > top:
                    return 0
                f = f * (top + 1) + a
            return self.data[i][1][f] % P
        t = self.moved.get(i)
        if t and t[2] == b"define" and i not in self.own:
            r = Reader(t, 4)
            return self.body(field, 0, r.list(r.var), r.list(), where)
        raise Secret(i)

    def body(self, field, side, params, terms, where):
        if any(a > v[0] for a, v in zip(where, params)):
            return 0
        F, total = F2 if field in "EG" else Fp, 0
        for n in terms:
            for _, c in self.walk(field, self.term(side, n), dict(zip(params, where))):
                total = F.add(total, c)
        return total

    def walk(self, field, t, values, skip=None):
        """For each value of the bound variables at which no tie fails: the arguments of the factor 'skip', and the product of the others."""
        coef, bound, factors = t
        F = F2 if field in "EG" else Fp
        used = {v for f in factors for a in f[2] for _, v in a[1]}
        scale = F.of(coef * prod(v[0] + 1 for v in bound if v not in used))
        if not scale:
            return
        values = {v: a for v, a in values.items() if v not in bound}
        ties = [f for f in factors if f[0] == b"tie"]
        at_values = lambda a, e: a[0] + sum(m * e[v] for m, v in a[1])

        def go(free, e):
            for f in ties:
                unknown = [(side, m, v) for side in (0, 1) for m, v in f[2][side][1] if v not in e]
                if not unknown and at_values(f[2][0], e) >> f[1][0] != at_values(f[2][1], e) >> f[1][0]:
                    return
                if len(unknown) == 1 and not f[1][0] and unknown[0][1]:
                    side, m, v = unknown[0]
                    d = at_values(f[2][1 - side], e) - at_values(f[2][side], e | {v: 0})
                    if d < 0 or d % m or d // m > v[0]:
                        return
                    yield from go([w for w in free if w != v], e | {v: d // m})
                    return
            if free:
                v = free[0]
                if v[0] > 1 << 20:
                    raise Secret("long sum")
                for a in range(v[0] + 1):
                    yield from go(free[1:], e | {v: a})
                return
            c = scale
            for f in factors:
                kind, head, args = f
                if f is skip or kind == b"tie":
                    continue
                points = tuple(at_values(a, e) for a in args)
                if kind == b"leaf":
                    y = self.value(field, head[0], points)
                elif kind == b"power":
                    y = F.power(self.value(field, head[0], points[1:]), points[0])
                else:
                    at = points[0] if kind == b"vec" else 0
                    if field == "F":
                        y = coin(F, head[0], sum(self.counts[head[0]][: head[1]]) + at)
                    else:
                        y = self.value(field, head[1], (at,))
                    if kind == b"pow":
                        y = F.power(y, head[2])
                    elif kind != b"vec" and not points[0] >> head[2] & 1:
                        y = F.flip(y)
                c = F.mul(c, y)
                if not c:
                    return
            yield skip and tuple(at_values(a, e) for a in skip[2]), c

        yield from go(sorted((v for v in bound if v in used), key=lambda v: v[0]), values)

    def linear(self, field, terms):
        """The factors of the entries of vectors of masks in these terms of the plan."""
        F, shift, out = F2 if field in "EG" else Fp, 3 * (field != "F"), {}
        for n in terms:
            if any(int(i) >> shift in self.vectors for i in LEAVES.findall(self.terms[1][n])):
                t = self.term(1, n)
                [f] = [f for f in t[2] if f[0] == b"leaf" and f[1][0] >> shift in self.vectors]
                for (j,), c in self.walk(field, t, {}, f):
                    out[f[1][0] >> shift, j] = F.add(out.get((f[1][0] >> shift, j), 0), c)
        return out

    def stack(self, i):
        """The field of a message, and for each entry its named mask (or none), that mask's factor and the other terms."""
        if (x := self.memo.get(("stack", i))) is None:
            t = self.own[i]
            field, at, vector = STACKS[t[0].decode()]
            r = Reader(t, at)
            if vector:
                x = [
                    ((int(t[vector]), j), unit, terms)
                    for j, unit, terms in r.list(lambda: (r.num(), r.list(), r.list()))
                ]
            else:
                x = [(None, [], terms) for terms in r.list(r.list)]
            x = self.memo["stack", i] = field, x
        return x

    def row(self, i, n):
        """Entry n of message i: its masks' coefficients, the mask that covers it, its slot, and the bound of the rest (Look.cover)."""
        field, entries = self.stack(i)
        named, unit, terms = entries[n]
        F = F2 if field in "EG" else Fp
        found = self.linear(field, terms)
        if named:
            found[named] = F.add(found.get(named, 0), self.body(field, 1, [], unit, ()))
            lead, rest = named, unit + terms
        else:
            coef, bound, factors = self.term(1, terms[0])
            f = factors[-1]
            lead = f[1][0] if field == "F" else f[1][0] >> 3, f[2][0][0]
            assert coef == 1 and not bound and f[0] == b"leaf" and not f[2][0][1]
            assert len(factors) == 1 or field == "F" and len(factors) <= 3
            rest = terms[1 + (len(factors) == 2) :]
        return (
            {k: c for k, c in found.items() if c},
            lead,
            self.random[lead[0]][1] + lead[1],
            self.bound(field, 1, rest),
        )

    def bound(self, field, side, terms):
        """One more than the highest slot of a mask on which these terms may depend."""
        return max((self.term_bound(field, side, n) for n in terms), default=0)

    def term_bound(self, field, side, n):
        if (d := self.term_bounds.get((field == "F", side, n))) is None:
            leaves = [*map(int, LEAVES.findall(self.terms[side][n]))]
            leaves = leaves if field == "F" else under(leaves)
            d = 0
            if not self.vectors.isdisjoint(leaves):
                leaves = []
                for kind, head, args in self.term(side, n)[2]:
                    if kind in (b"leaf", b"power"):
                        for j in [head[0]] if field == "F" else under([head[0]]):
                            if kind == b"leaf" and len(args) == 1 and self.random.get(j, (0,))[0] == VECTORS[field]:
                                d = max(d, self.random[j][1] + args[0][0] + sum(m * v[0] for m, v in args[0][1]) + 1)
                            else:
                                leaves.append(j)
            for j in leaves:
                d = max(d, self.depends(j))
            if field == "F" or side:
                self.term_bounds[field == "F", side, n] = d
        return d

    def most(self, leaves):
        return max(map(self.depends, leaves), default=0)

    def leaves(self, side, terms):
        return [int(i) for n in terms for i in LEAVES.findall(self.terms[side][n])]

    def ghost(self, side, t, at):
        kind, r = t[at].decode(), Reader(t, at + 1)
        if kind in GHOSTS:
            return self.most(under(self.leaves(side, r.terms(GHOSTS[kind]))))
        if kind in ("value", "folded"):
            return self.most(r.nums(3))
        if kind in ("bits", "carries", "hot"):
            return self.depends(r.num())
        if kind in ("inverse", "below"):
            return self.depends(r.nums(2)[1])
        if kind == "such":
            me, _, claims = r.num(), r.list(), r.list()
            terms = [n for c in claims for n in Reader(self.claims[side][c].split()).terms("V")]
            return self.most(i for i in self.leaves(side, terms) if i != me)
        if kind == "chart":
            m = next(m for m in range(len(t)) if int(t[-1 - m]) == m)
            return self.most(map(int, t[len(t) - m :]))
        assert kind in ("tally", "count"), kind
        r.list()
        return self.most([j for j, _ in r.list(lambda: (r.num(), r.list()))] + [r.num()])

    def depends(self, i):
        """The bound of a leaf (Look.needs)."""
        if (d := self.bounds.get(i)) is None:
            d = self.bounds[i] = self.acted(i) if i in self.own else self.scheduled(i)
        return d

    def acted(self, i):
        t = self.own[i]
        kind, r = t[0].decode(), Reader(t, 1)
        if i in self.random:
            return self.random[i][1] + 1 + (0 if kind in ("random", "words") else self.random_shape(i)[0])
        if kind == "witness":
            return 0
        if kind in BOUNDED:
            return self.bound(BOUNDED[kind][1], 1, r.terms(BOUNDED[kind][0]))
        if kind in WHOLE:
            return self.most(under(self.leaves(1, r.terms(WHOLE[kind]))))
        if kind == "extStack":
            return self.most(under(self.leaves(1, (n for x in self.stack(i)[1] for n in x[2]))))
        if kind in STACKS:
            field, entries = self.stack(i)
            named = [self.random[m[0]][1] + m[1] + 1 for m, _, _ in entries if m]
            return max(named + [self.bound(field, 1, unit + terms) for _, unit, terms in entries])
        if kind in ("binary", "folded", "foldAt"):
            return self.depends(r.num())
        if kind == "eval":
            return self.most(r.nums(2))
        if kind == "rows":
            r.num()
            return self.most(j for block in r.list(lambda: r.nums(4)) for j in block[2:])
        if kind == "join":
            r.list(r.var)
            return self.most(j for j, _ in r.list(lambda: (r.num(), r.var())))
        if kind == "fairFlag":
            return int(t[2]) + int(t[3]) + 1
        assert kind in ("count", "ghost"), kind
        return self.ghost(1, t, int(kind == "ghost"))

    def scheduled(self, i):
        if i in self.drawn or i in self.base or 2**24 <= i < 2**24 + 8 and i not in self.moved:
            return 0
        t = self.moved[i]
        if t[2] == b"define":
            return self.bound("F", 0, Reader(t, 4).terms("V"))
        if t[2] == b"query":
            return self.depends(int(t[4]))
        if t[3] == b"is":
            return self.ghost(0, t, 5)
        return self.most(map(int, t[5 : {b"isNear": 8, b"isValue": 8, b"isBinary": 6}[t[3]]]))

    def blocks(self, f):
        """Length and blocks (rows, tail's length, tail, load) of the rows behind an oracle."""
        t = self.own[f]
        if t[0] == b"eval":
            assert int(t[1]) == 0
            w = int(t[2])
        elif t[0] == b"low":
            [n] = Reader(t, 1).terms("V")
            w = self.term(1, n)[2][0][1][0] >> 3
        else:
            r = Reader(self.own[int(t[1])], 1)
            r.list(r.var)
            a, b = r.list(lambda: (r.num(), r.var()))
            return int(t[2]), [(16, 2 * a[1][0] + 2, a[0], b[0])]
        r = Reader(self.own[w], 1)
        return r.num(), r.list(lambda: r.nums(4))
