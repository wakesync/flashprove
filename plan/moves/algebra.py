# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Finds the kernel's steps that bring a sum of terms to nothing. See README.md.

Each term is brought to a normal form, rewritten by the given equations as long as one fits, and added to any like term.
An equation is a defined leaf, a claim whose first term is the pattern, or (a claim, the number of that term).
That pair may go on with a test of the values that the pattern's variables take.
Every step leaves its results in front, so the same steps serve for any claim that begins with these terms.
"""

from collections import Counter
from functools import cache, cached_property

from plan.moves.syntax import (
    FIELD,
    HALF,
    LEVEL,
    ONE,
    TWO,
    Aff,
    Claim,
    Leaf,
    List,
    Name,
    Packed,
    Ring,
    Term,
    above,
    aff,
    bit,
    coin,
    combination,
    equal,
    given,
    number,
    numbered,
    single,
    substituted,
    tie,
)
from plan.program import PRIME, ceil_div, log2

NOTHING, MODULUS, STOOD = Claim([ONE, -ONE]), Claim([PRIME * ONE]), {}


def nothing():
    return (
        given(("shared", "steps", False, (claim := Claim(NOTHING.terms)).over(), [], [("collect", 0, 0)]), claim)
        if FIELD[-1]
        else NOTHING
    )


def halvings(t):
    """A constant power of a half among the factors, and its exponent."""
    return next((((f,), f.args[0].c) for f in t.fs if f.leaf is HALF and not f.args[0].ms), ((), 0))


class Cell:
    term, holding = None, {}  # by term, all cells that hold it

    def __init__(self, term):
        self.term = term

    def __setattr__(self, name, value):
        if name == "term":
            if self.term:
                del (cells := self.holding[self.term])[self]
                if not cells:
                    del self.holding[self.term]
            if value:
                self.holding.setdefault(value, {})[self] = None
        super().__setattr__(name, value)

    @cached_property
    def names(self):
        """The term up to the names of its bound variables, and these in an order that like terms share."""
        t = self.term._replace(fs=without(self.term.fs, halvings(self.term)[0])) if FIELD[-1] else self.term
        colors, classes = {v: v.top for v in t.bound}, 0
        while True:
            seen, whole = {v: [] for v in t.bound}, []
            for f in t.fs:
                args = [
                    hash((a.c, *sorted((m, colors.get(v, ~(v.name << 40 | v.top))) for m, v in a.ms))) for a in f.args
                ]
                whole.append(hash((f.color, *(sorted(args) if f.kind == "tie" else args))))
                for i, a in enumerate(f.args):
                    for m, v in a.ms:
                        if v in seen:
                            seen[v].append((whole[-1], args[i] if f.kind == "tie" else i, m))
            counts = Counter(colors.values())
            if len(counts) == len(colors):
                return sorted(whole), sorted(t.bound, key=colors.get)
            if len(counts) == classes:  # The rest are symmetric, so any one may go first.
                seen[min((v for v in t.bound if counts[colors[v]] > 1), key=colors.get)].append((0,))
            colors, classes = {v: hash((colors[v], *sorted(seen[v]))) for v in t.bound}, len(counts)


def pattern_of(x):
    return (x.claim, 0) if isinstance(x, Leaf) else (x, 0) if isinstance(x, Claim) else x


def stand(by, alone=False):
    """These equations serve all work from now on, after those on the same factor, or alone."""
    found = Work(by=by).equations
    Work.standing = Work.standing | {head: Work.standing.get(head, []) * (not alone) + found[head] for head in found}
    STOOD.update((claim, number(claim)) for claim, *_ in sum(found.values(), []))


class Work:
    """Sums over variables of at most 'expand' values are written out."""

    standing = {}  # equations for all work, by their first factor

    def __init__(self, terms=(), by=(), expand=0):
        self.cells = list(map(Cell, terms))
        self.todo, self.expand = self.cells[::-1], expand
        self.steps, self.used, self.resting, self.equations = [], {}, {}, {}
        for claim, i, *tests in map(pattern_of, by):
            pattern = sorted(claim.terms[i].fs, key=lambda f: f.kind == "tie")
            self.equations.setdefault(pattern[0].head, []).append((claim, i, pattern, tests))

    def run(self):
        """Returns the terms that are left."""
        while self.todo:
            cell = self.todo.pop()
            while cell.term and (self.simplify(cell) or self.rewrite(cell) or self.write_out(cell)):
                pass
            if cell.term:
                self.add_to_like(cell)
        return [cell.term for cells in self.resting.values() for cell in cells]

    def finish(self, adding=(), again=False):
        """'adding' has further multiples of claims, each as the arguments of use(). A second try writes out pairs."""
        for arguments in adding:
            self.todo += self.use(*arguments)
        if (left := self.run()) and again:
            self.todo, self.resting, self.expand = [x for cells in self.resting.values() for x in cells], {}, max(self.expand, 2)
            [vars(x).pop("names", None) for x in self.todo]
            left = self.run()
        if left:
            raise ValueError(f"these terms don't cancel:{Claim(left)}")
        return self

    # The kernel's steps

    def pull(self, cell):
        del self.cells[j := self.cells.index(cell)]
        return j

    def apply(self, cell, rewrite, term=None, other=None):
        self.steps.append(("rw", self.pull(cell), rewrite))
        cell.term = term
        if other:
            self.todo.append(Cell(other))
            self.cells.insert(0, self.todo[-1])
        if term:
            self.cells.insert(0, cell)
        return True

    def use(self, claim, around=ONE, values={}, n=None):
        """Adds the claim, with these values for its free variables, inside a term."""
        values = {v: aff(a) for v, a in values.items()}
        assert all(a.most <= v.top for v, a in values.items()), values
        if n is None:
            n = above([*around.vars, *around.bound, *(w for v in claim.free for _, w in values.get(v, v.aff).ms)])
        self.steps.append(("use", claim, List(values.items()), n, around))
        self.used[claim] = None
        self.cells[:0] = cells = [Cell(around.inside(t.instance(values, n) if values or n else t)) for t in claim.terms]
        return cells

    def collect(self, cell, other):
        t, u = cell.term, other.term
        assert t.bound == u.bound and same_factors(t, u), Claim([t, u])
        self.steps.append(("collect", self.pull(cell), self.pull(other)))
        cell.term = other.term = None
        if t.coef + u.coef:
            cell.term = t._replace(coef=t.coef + u.coef)
            self.cells.insert(0, cell)

    def order(self, cell, bound, fs):
        if (bound, fs) != cell.term[1:]:
            self.apply(cell, ("order", List(bound), List(fs)), Term(cell.term.coef, bound, fs))

    def arrange(self, cell, *first, last=None):
        """Brings factors to the front and a bound variable to the end. Returns the other variables and factors."""
        bound, rest = tuple(v for v in cell.term.bound if v is not last), without(cell.term.fs, first)
        self.order(cell, bound + (last,) * bool(last), first + rest)
        return bound, rest

    def replace(self, cell, old, rewrite, new=ONE):
        bound, rest = self.arrange(cell, *old)
        return self.apply(cell, rewrite, Term(cell.term.coef, bound, new.fs + rest))

    def put(self, cell, v, rewrite, *ways):
        """Replaces a bound variable. Each way is (new variables, its value in them) and gives a term."""
        bound, fs = self.arrange(cell, last=v)
        return self.apply(
            cell, rewrite, *(Term(cell.term.coef, bound + vs, substituted(fs, {v: aff(a)})) for vs, a in ways)
        )

    def split(self, cell, v, n):
        parts = halves(cell.term, v, v.size // n, n)
        self.put(cell, v, ("split", *parts), (parts, parts))
        return {v: aff(parts)}

    def cut(self, cell, v, n):
        low, high = halves(cell.term, v, n, v.size - n)
        return self.put(cell, v, ("cut", low, high), ((low,), low), ((high,), n + high))

    def copy(self, cell, a, w, fs):
        """The factors have the new variable w where the term has a."""
        self.apply(cell, ("copy", a, w, List(fs)), Term(cell.term.coef, (*cell.term.bound, w), tie(a, w).fs + fs))

    def eliminate(self, cell, f, w):
        """Sums w away against the tie f."""
        if f.args[1] != w.aff:
            self.replace(cell, [f], ("retie", *f.args[::-1]), tie(*f.args[::-1]))
            f = cell.term.fs[0]
        bound, rest = self.arrange(cell, f, last=w)
        t = Term(cell.term.coef, bound, normal(substituted(rest, {w: f.args[0]})))
        return self.apply(cell, ("back", t, ("copy", f.args[0], w, List(rest))), t)

    def reshape(self, cell, u, names):
        """Gives a term the form of u, by these new names for its bound variables."""
        names = {v: w for v, w in names.items() if v is not w}
        while names:
            v = next((v for v in names if names[v] not in names), None)
            if v:
                w = names.pop(v)
            else:
                w = (v := next(iter(names))).moved(above([*cell.term.vars, *u.bound]))
                names[w] = names.pop(v)
            self.put(cell, v, ("rename", Name(w)), ((w,), w))
        self.order(cell, u.bound, normal(cell.term.fs))
        for f in () if same_factors(cell.term, u) else (Counter(cell.term.fs) - Counter(u.fs)).elements():
            self.replace(cell, [f], ("retie", *f.args[::-1]), tie(*f.args[::-1]))

    # The normal form

    def simplify(self, cell):
        t = cell.term
        if t.coef == 0:
            return self.apply(cell, "vanish")
        if t.coef % PRIME == 0 and not FIELD[-1]:
            return not self.collect(cell, *self.use(MODULUS, t._replace(coef=-t.coef // PRIME)))
        if t.coef % 2 == 0 and getattr(FIELD[-1], "log", None) is False:
            return not self.collect(cell, *self.use(given(("two",), Claim([2 * ONE])), t._replace(coef=-t.coef // 2)))
        ties = [f for f in t.fs if f.head == ("tie", 0)]
        for f in ties:
            a, b = f.args
            if a.most < b.c or b.most < a.c:
                self.arrange(cell, f)
                return self.apply(cell, "vanish")
        if (fs := normal(t.fs)) != t.fs:
            return not self.order(cell, t.bound, fs)
        present = t.vars
        for v in t.bound[::-1]:
            if v not in present:
                bound, fs = self.arrange(cell, last=v)
                return self.apply(cell, "count", Term(v.size * t.coef, bound, fs))
            if v.top == 0:
                return self.put(cell, v, "single", ((), 0))
        for v in present:
            if v.top == 0:
                w = v.moved(above(present))
                self.copy(cell, v.aff, w, substituted(t.fs, {v: w.aff}))
                self.put(cell, w, "single", ((), 0))
                return self.replace(cell, cell.term.fs[:1], "untie")
        return (
            any(self.easy_tie(cell, f) for f in ties)
            or self.merge(cell)
            or any(self.hard_tie(cell, f) for f in ties)
            or any(self.coins_and_powers(cell, f) for f in t.fs if f.kind not in ("leaf", "tie"))
            or FIELD[-1]
            and getattr(FIELD[-1], "log", True)
            and self.dyadic(cell)
        )

    def dyadic(self, cell):
        """Constant powers of two go into the coefficient, which is odd beside a power of a half."""
        t = cell.term
        for f in (f for f in t.fs if f.leaf is TWO and (f.args[0].c or not f.args[0].ms)):
            c, (bound, rest) = f.args[0].c, self.arrange(cell, f)
            if f.args[0].ms:
                rest = TWO.power(f.args[0]._replace(c=0)).fs + rest
                self.apply(cell, ("back", apart := Term(t.coef, bound, TWO.power(c).fs + rest), "powers"), apart)
            return self.swap(
                cell,
                given(("index" if isinstance(FIELD[-1], Ring) else "powers", aff(c)), equal(TWO.power(c), 2**c * ONE)),
                0,
                Term(-t.coef, bound, rest),
            )
        half, k = halvings(t)
        return (
            half
            and (t.coef % 2 == 0 or not k)
            and self.with_halvings(cell, k - min(k, (t.coef & -t.coef).bit_length() - 1))
        )

    def with_halvings(self, cell, n):
        t, (half, k) = cell.term, halvings(cell.term)
        a, b = min(k, n), abs(k - n)
        claim = given(("halves", a, b), equal(HALF.power(a) if a else ONE, 2**b * HALF.power(a + b)))
        return self.swap(cell, claim, n <= k, Term(t.coef >> b if n <= k else -t.coef, *self.arrange(cell, *half)))

    def swap(self, cell, claim, i, around):
        """Term i of a claim of two constants cancels the cell's, which takes the other."""
        cells = self.use(claim, around)
        self.order(cells[i], *cell.term[1:])
        self.collect(cell, cells[i])
        cell.term, cells[1 - i].term, self.cells[0] = cells[1 - i].term, None, cell
        return True

    def easy_tie(self, cell, f):
        a, b = f.args
        if a == b:
            return self.replace(cell, [f], "untie")
        if (less := excess(a, b)) != a:
            return self.replace(cell, [f], ("retie", less, excess(b, a)), tie(less, excess(b, a)))
        for x, y in (a, b), (b, a):
            if y.alone in cell.term.bound and x.most <= y.most:
                return self.eliminate(cell, f, y.alone)

    def hard_tie(self, cell, f):
        t, (a, b) = cell.term, f.args
        for base in sorted({m for m, _ in a.ms + b.ms} - {1}):
            cuts = [(v, base // m) for m, v in a.ms + b.ms if straddles(m, v, base) and v in t.bound]
            trial = {v: aff(halves(t, v, v.size // n, n)) for v, n in cuts}
            if all(digits(x.sub(trial), base)[1].most < base for x in f.args):
                for v, n in cuts:
                    f = f.sub(self.split(cell, v, n))
                (a1, a2), (b1, b2) = (digits(x, base) for x in f.args)
                return self.replace(cell, [f], ("digits", base, a1, a2, b1, b2), tie(a1, b1) * tie(a2, b2))
        for x, y in (a, b), (b, a):
            for m, w in y.ms[:1]:  # The leading variable keeps only the values that can meet the other side.
                for n in ceil_div(x.c - y.most, m) + w.top, ceil_div(x.most + 1 - y.c, m):
                    if 0 < n < w.size and w in t.bound:
                        return self.cut(cell, w, n)
        ways = [(y.alone, x) for x, y in ((a, b), (b, a)) if y.alone and x.most <= y.most]
        rest = without(t.fs, [f])
        for v, x in sorted(ways, key=lambda way: way[0].name)[-1:]:
            if any(v in g.vars for g in rest):  # The other factors take the free variable's value.
                w = v.moved(above(t.vars))
                self.arrange(cell, f)
                self.copy(cell, v.aff, w, substituted(cell.term.fs, {v: w.aff}))
                return self.eliminate(cell, cell.term.fs[1], w)

    def merge(self, cell):
        """Makes one variable of two that only occur as its digits."""
        t = cell.term
        for high, low in t.bound[1:] and digit_pairs(t.bound, *[a for f in t.fs if f.kind != "bit" for a in f.args]):
            m, both = log2(low.size), aff((high, low))
            narrow = [
                f
                for f in t.fs
                if f.kind == "bit" and (ws := f.args[0].weights()).get(high, 0) != low.size * ws.get(low, 0)
            ]
            if narrow and (
                low.size != 2**m
                or not all(f.args[0].alone is high or f.args[0].alone and f.head[2] < m for f in narrow)
            ):
                continue
            for f in narrow:
                bound, rest = self.arrange(cell, f)
                wide = Term(t.coef, bound, bit(f.head[1], f.head[2] + m * (high in f.vars), both).fs + rest)
                self.apply(cell, ("back", wide, ("bitOf", m, high.aff, low.aff)), wide)
            w, bound = numbered(high.size * low.size - 1, low.name + above(t.vars)), without(t.bound, [high, low])
            merged = Term(t.coef, (*bound, w), substituted(cell.term.fs, {high: aff(0), low: w.aff}))
            self.order(cell, (*bound, high, low), substituted(merged.fs, {w: both}))
            return self.apply(cell, ("back", merged, ("split", high, low)), merged)

    def coins_and_powers(self, cell, f):
        t, k = cell.term, f.head[1]
        if f.kind == "vec":
            return f.args[0] == aff(0) and self.replace(cell, [f], "bitAt", coin(k))
        if f.kind == "bit":
            [a], b = f.args, f.head[2]
            if a.c >> b == a.most >> b:
                rest = Term(t.coef, *self.arrange(cell, f))
                return self.apply(
                    cell, "bitAt", *([coin(k).inside(rest)] if a.c >> b & 1 else [rest, -coin(k).inside(rest)])
                )
            for m in () if a.alone else range(1, a.most.bit_length()):
                high, low = digits(a, 2**m)
                if low.most < 2**m:
                    return self.replace(
                        cell, [f], ("bitOf", m, high, low), bit(k, b, low) if b < m else bit(k, b - m, high)
                    )
            return False
        if f.head == ("pow", k, 0):
            return self.replace(cell, [f], "untie")
        for g in without(t.fs, [f]):
            if g.head[:2] == f.head[:2] and g.args[1:] == f.args[1:]:
                both = (
                    coin(k, f.head[2] + g.head[2])
                    if f.kind == "pow"
                    else single(f.head, f.args[0] + g.args[0], *f.args[1:])
                )
                return self.replace(cell, [f, g], "powers", both)

    def write_out(self, cell):
        return any(self.cut(cell, v, v.size // 2) for v in cell.term.bound if v.size <= self.expand)

    # Equations and like terms

    def rewrite(self, cell):
        for head in dict.fromkeys(f.head for f in cell.term.fs):
            for claim, i, pattern, tests in (*self.equations.get(head, ()), *self.standing.get(head, ())):
                for cuts, taken, values in matches(claim.terms[i], pattern, cell.term):
                    if not all(test(values) for test in tests):
                        continue
                    for v, n in cuts:
                        self.split(cell, v, n)
                    self.order(cell, cell.term.bound, normal(cell.term.fs))
                    t, own = cell.term, claim.terms[i].bound
                    inner = {v: values[v].alone for v in own if v.top}
                    times, odd = divmod(-t.coef, claim.terms[i].coef)
                    assert not odd, f"the pattern's coefficient doesn't divide that of {t}"
                    around = Term(times, without(t.bound, inner.values()), without(t.fs, normal(taken)))
                    cells = self.use(claim, around, {v: a for v, a in values.items() if v not in own})
                    n, twin = self.steps[-1][3], cells.pop(i)
                    for v in (v for v in own if not v.top):
                        self.put(twin, v.moved(n), "single", ((), 0))
                    self.reshape(twin, t, {v.moved(n): w for v, w in inner.items()})
                    self.collect(cell, twin)
                    self.todo += cells[::-1]
                    return True

    def add_to_like(self, cell):
        t, (half, k) = cell.term, halvings(cell.term) if FIELD[-1] else ((), 0)
        others = self.resting.setdefault(tuple(sorted(f.outline for f in without(t.fs, half))), [])
        for other in others:
            same = set(t.bound) == set(other.term.bound) and same_factors(t, other.term)
            if same or cell.names[0] == other.names[0]:
                if FIELD[-1] and (n := halvings(other.term)[1]) != k:
                    self.with_halvings(cell if k < n else other, max(k, n))
                self.reshape(cell, other.term, {} if same else dict(zip(cell.names[1], other.names[1])))
                self.collect(other, cell)
                if other.term and (FIELD[-1] or other.term.coef % PRIME == 0):
                    self.simplify(other)
                return other.term or others.remove(other)
        others.append(cell)


class Plain(Work):
    """Unfolds, and leaves all ties as they are."""

    standing = {}
    easy_tie = hard_tie = merge = lambda *_: False


class Ragged(Work):
    """Also cuts a run that ends within a block at that block's start."""

    def write_out(self, cell):
        for a, b in (pair for f in cell.term.fs if f.kind == "tie" for pair in (f.args, f.args[::-1])):
            if (
                (w := a.alone) in cell.term.bound
                and (base := max((m for m, _ in b.ms if m < w.size), default=1)) > 1
                and w.size % base
            ):
                return self.cut(cell, w, w.size // base * base)
        return super().write_out(cell)


def normal(fs):
    return tuple([f.normal for f in fs])


@cache
def digit_pairs(bound, *args):
    found = {v: [] for v in bound}
    for i, a in enumerate(args):
        for m, v in a.ms:
            if v in found:
                found[v].append((i, m))
    by_places = {tuple(places): v for v, places in found.items() if places}
    return [
        (high, low)
        for low, places in found.items()
        if (high := by_places.get(tuple((i, m * low.size) for i, m in places)))
    ]


def same_factors(t, u):
    return t.fs == u.fs or sorted([f.key for f in t.fs]) == sorted([f.key for f in u.fs])


def without(items, some):
    items = list(items)
    for x in some:
        items.remove(x)
    return tuple(items)


@cache
def excess(a, b):
    other = b.weights()
    return combination(max(a.c - b.c, 0), {v: max(m - other.get(v, 0), 0) for m, v in a.ms})


@cache
def digits(a, base):
    return Aff(a.c // base, tuple((m // base, v) for m, v in a.ms if m % base == 0)), Aff(
        a.c % base, tuple(x for x in a.ms if x[0] % base)
    )


def straddles(m, v, base):
    """Whether m v can be split into a multiple of the base and a part below it."""
    return m < base < m * v.size and base % m == 0 and v.size % (base // m) == 0


def halves(t, v, *sizes):
    name = v.name % LEVEL + above([*t.vars, *t.bound])
    return tuple(numbered(n - 1, name + i * LEVEL) for i, n in enumerate(sizes))


def matches(whole, pattern, t, cuts=(), taken=(), values={}):
    """Yields the splits of t's bound variables, the factors and the values of the pattern's variables under which it is a part of t."""
    rest = without(t.fs, taken)
    if not pattern:
        inner = {v: values[v].alone for v in whole.bound if v.top}
        outer = {v for f in rest for v in f.vars} | {w for v, a in values.items() if v not in inner for _, w in a.ms}
        if len(set(inner.values())) == len(inner) and all(
            w in t.bound and w.top == v.top and w not in outer for v, w in inner.items()
        ):
            yield cuts, taken, values
        return
    for f in (f for f in rest if f.head == pattern[0].head):
        found, wanted = dict(values), []
        if all(solve(p, a, found, wanted) for p, a in zip(pattern[0].args, f.args)):
            yield from matches(whole, pattern[1:], t, cuts, (*taken, f), found)
        for v, n in (x for x in wanted[:1] if x[0] in t.bound):
            parts = halves(t, v, v.size // n, n)
            new = {v: aff(parts)}
            finer = Term(t.coef, without(t.bound, [v]) + parts, substituted(t.fs, new))
            yield from matches(
                whole,
                pattern,
                finer,
                (*cuts, (v, n)),
                substituted(taken, new),
                {w: a.sub(new) for w, a in values.items()},
            )


def solve(p, a, values, wanted):
    """Extends the values so that p is a. If a variable of a must be split first, it goes into wanted."""
    if (v := p.alone) and v.top and v not in values:
        values[v] = a.normal()
        return a.most <= v.top
    known = Aff(p.c, tuple(x for x in p.ms if x[1] in values)).sub(values)
    c, left = a.c - known.c, Counter(a.weights())
    left.subtract(known.weights())
    if c < 0 or min(left.values(), default=0) < 0:
        return False
    for m, v in (x for x in p.normal().ms if x[1] not in values):
        values[v] = aff(0)
        if v.top:
            wanted += [(w, m // n) for w, n in left.items() if n and straddles(n, w, m)]
            values[v] = combination(c // m, {w: left.pop(w) // m for w, n in list(left.items()) if n % m == 0})
            c %= m
            if wanted or values[v].most > v.top:
                return False
    return not c and not any(left.values())


def chain(steps):
    """Many steps as one. late.py reads those of other fields."""
    return Packed().fill(pairs_of_steps(steps)) if steps[1:] and not FIELD[-1] else pairs_of_steps(steps)


def pairs_of_steps(steps):
    while len(steps) > 1:
        steps = [("both", *steps[i : i + 2]) if i + 1 < len(steps) else steps[i] for i in range(0, len(steps), 2)]
    return steps[0]
