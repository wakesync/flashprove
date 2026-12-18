# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The kernel's terms and claims, and the file that holds them. Equal objects here are equal there. See README.md."""

import gc
from array import array
from collections import namedtuple
from contextlib import contextmanager
from functools import cache, cached_property, partial, wraps
from math import prod
from sys import getrefcount

LEVEL = 4096  # A variable's name is the number of its word plus a multiple of this.
WORDS, LEAVES = {}, []


class Aff(namedtuple("Aff", "c ms")):
    """c plus the sum of weight x variable, for (weight, variable) in ms. Each is made only once, since all layers have the same."""

    __hash__, _make = object.__hash__, classmethod(lambda cls, fields: cls(*fields))

    @staticmethod
    @cache
    def __new__(cls, c, ms, /):
        return tuple.__new__(cls, (int(c), tuple((int(m), v) for m, v in ms)))

    def __add__(self, other):
        other = aff(other)
        return Aff(self.c + other.c, self.ms + other.ms)

    def __mul__(self, n):
        return Aff((n := int(n)) * self.c, tuple((n * m, v) for m, v in self.ms))

    __radd__, __rmul__ = __add__, __mul__

    def __repr__(self):
        return "+".join(
            [str(self.c)] * (self.c > 0 or not self.ms) + [f"{m}*{v}".removeprefix("1*") for m, v in self.ms]
        )

    @cached_property
    def most(self):
        return self.c + sum(m * v.top for m, v in self.ms)

    @cached_property
    def alone(self):
        """The variable that it is, if any."""
        return self.ms[0][1] if len(self.ms) == 1 and self.ms[0][0] == 1 and not self.c else None

    def weights(self):
        found = {}
        for m, v in self.ms:
            found[v] = found.get(v, 0) + m
        return found

    @cache
    def normal(self):
        return combination(self.c, self.weights())

    def sub(self, values):
        c, ms = self.c, []
        for m, v in self.ms:
            a = values.get(v) or v.aff
            c += m * a.c
            ms += [(m * n, w) for n, w in a.ms]
        return Aff(c, tuple(ms))


class Variable:
    def __init__(self, top, name):
        self.top, self.name, self.size, self.code = top, name, top + 1, number(self) << 3
        self.aff = Aff(0, ((1, self),))

    def __add__(self, other):
        return self.aff + other

    def __mul__(self, n):
        return self.aff * n

    __radd__, __rmul__ = __add__, __mul__

    def __repr__(self):
        level, word = divmod(self.name, LEVEL)
        return f"{list(WORDS)[word]}{f"'{level}" if level else ''}<{self.size}"

    def moved(self, n):
        return numbered(self.top, self.name + n)


numbered = cache(Variable)


def Var(word, size):
    assert size > 0 and len(WORDS) < LEVEL
    return numbered(int(size) - 1, WORDS.setdefault(str(word), len(WORDS)))


def variables(**sizes):
    return tuple(Var(word, size) for word, size in sizes.items())


def above(vs):
    """A shift that takes any name past all of these."""
    return (max((v.name for v in vs), default=-1) // LEVEL + 1) * LEVEL


def volume(vs):
    return prod(v.size for v in vs)


def combination(c, weights):
    return Aff(c, tuple(sorted(((m, v) for v, m in weights.items() if m), key=lambda x: (-x[0], x[1].name, x[1].top))))


def aff(x):
    """From a number, a variable, or a tuple of variables in mixed radix."""
    if (kind := type(x)) is Variable:
        return x.aff
    if kind is Aff:
        return x
    if isinstance(x, (tuple, list)):
        return mixed(*x)
    assert x >= 0
    return Aff(int(x), ())


@cache
def mixed(*vs):
    return Aff(0, tuple((volume(vs[i + 1 :]), v) for i, v in enumerate(vs)))


class Label(int):
    """The number of a label among all of its round. The file may number it otherwise."""

    __eq__, __ne__, __hash__ = object.__eq__, object.__ne__, int.__hash__

    def __new__(cls, others, key=None, final=None):
        self = super().__new__(cls, len(others))
        self.others, self.key, self.final = others, key, int(self) if final is None else final
        others.append(self)
        self.number = len(THINGS)  # It keeps its own, since many have the same hash.
        THINGS.append(self)
        return self

    def __add__(self, n):
        return self.others[int(self) + n]


class Factor:
    """The head is ("leaf", leaf), ("power", leaf), ("vec", coin), ("pow", coin, exponent), ("bit", coin, bit) or ("tie", bits).
    A coin is (its round, its label)."""

    __slots__ = "head", "args", "kind", "vars", "leaf", "key", "plain", "tint", "sketch"

    def __init__(self, head, args):
        self.key = ((i := number(head)) << 3 | FACTOR) << 32 | (j := number(args)) << 3
        self.head, self.args, self.kind = THINGS[i], THINGS[j], head[0]
        self.vars = variables_in(*args)
        self.leaf = head[1] if self.kind in ("leaf", "power") else None
        self.plain = self.tint = self.sketch = None

    def __repr__(self):
        return " ".join(map(str, self.head[self.kind == "leaf" :])) + (str(list(self.args)) if self.args else "")

    @property
    def normal(self):
        if not self.plain:
            self.plain = True if (args := tuple(map(Aff.normal, self.args))) == self.args else factor(self.head, args)
        return self if self.plain is True else self.plain

    @property
    def color(self):
        """A hash of the head that is the same in every run."""
        if self.tint is None:
            self.tint = hash((*self.kind.encode(), *([self.leaf.serial] if self.leaf else self.head[1:])))
        return self.tint

    @property
    def outline(self):
        """A hash of all but the names of its variables."""
        if self.sketch is None:
            self.sketch = hash((self.head, outline(self.args, sorted if self.kind == "tie" else list)))
        return self.sketch

    def sub(self, values):
        return (
            self
            if values.keys().isdisjoint(self.vars)
            else factor(self.head, with_values(self.args, *map(values.get, self.vars)))
        )


THINGS, NUMBERS, FACTORS, SWEEP = [], {}, {}, [2**21]
WORD, NUMBER, INDEX, TERM, FACTOR, NAME, THING = range(7)


def number(x):
    """Of a thing that packed steps name."""
    if (n := NUMBERS.get(x)) is None:
        n = NUMBERS[x] = len(THINGS)
        THINGS.append(x)
    return n


def factor(head, args):
    if (f := FACTORS.get(key := (head, args))) is None:
        f = Factor(head, args)
        FACTORS[f.head, f.args] = f
        if len(FACTORS) > SWEEP[0]:
            sweep()
    return f


def sweep():
    """Forgets the factors that nothing holds."""
    gc.collect()
    gc.freeze()
    FACTORS[None] = object()  # It shows what an entry counts that nothing else holds.
    counts = [getrefcount(f) for f in FACTORS.values()]
    for key in [key for key, n in zip(FACTORS, counts) if n <= counts[-1]]:
        del FACTORS[key]
    for function in variables_in, outline, with_values:
        function.cache_clear()
    SWEEP[0] = len(FACTORS) + max(2**21, len(FACTORS) // 4)


@cache
def variables_in(*args):
    return dict.fromkeys(v for a in args for _, v in a.ms)


@cache
def outline(args, order):
    return hash(tuple(order((a.c, *sorted((m, v.top) for m, v in a.ms)) for a in args)))


@cache
def with_values(args, *values):
    return tuple(a.sub(dict(zip(variables_in(*args), values))) for a in args)


def substituted(fs, values):
    return tuple([f.sub(values) for f in fs])


class Term(namedtuple("Term", "coef bound fs", defaults=(1, (), ()))):
    """An integer times the sum, over the bound variables, of the product of the factors."""

    __slots__ = ()

    def __repr__(self):
        return f"{self.coef} {f'sum{list(self.bound)} ' if self.bound else ''}{' * '.join(map(str, self.fs))}"

    @property
    def vars(self):
        return {v: None for f in self.fs for v in f.vars}

    @property
    def free(self):
        return tuple([v for v in self.vars if v not in self.bound])

    @property
    def leaves(self):
        return [f.leaf for f in self.fs if f.leaf]

    @property
    def shown(self):
        return all([f.leaf.shown for f in self.fs if f.leaf])

    def inside(self, t):
        return term_of((self.coef * t.coef, self.bound + t.bound, self.fs + t.fs))

    def instance(self, values, n):
        bound = tuple(v.moved(n) for v in self.bound)
        return Term(self.coef, bound, substituted(self.fs, values | {v: w.aff for v, w in zip(self.bound, bound)}))

    def clear_of(self, vs):
        return self if set(self.bound).isdisjoint(vs) else self.instance({}, above([*vs, *self.vars]))

    def at(self, values):
        """With these values for free variables."""
        values = {v: aff(a) for v, a in values.items() if v not in self.bound}
        return self.clear_of([*values, *(v for a in values.values() for _, v in a.ms)]).instance(values, 0)

    def sum(self, *vs):
        t = self.clear_of(vs)
        return term_of((t.coef, vs + t.bound, t.fs))

    def __mul__(self, other):
        if not isinstance(other, Term):
            return term_of((self.coef * int(other), self.bound, self.fs))
        t = self.clear_of(other.free) if self.bound else self
        return t.inside(other.clear_of([*t.vars, *t.bound]) if other.bound else other)

    __rmul__, __add__ = __mul__, None  # A sum is a list.

    def __neg__(self):
        return term_of((-self.coef, self.bound, self.fs))


ONE, term_of = Term(), partial(tuple.__new__, Term)


def product(terms):
    return prod(terms, start=ONE)


def single(head, *args):
    return term_of((1, (), (factor(head, tuple(map(aff, args))),)))


def tie(a, b):
    return single(("tie", 0), a, b)


def vec(k, index):
    return single(("vec", k), index)


def coin(k, exponent=1):
    return single(("pow", k, exponent))


def bit(k, b, index):
    return single(("bit", k, b), index)


def ones(ks):
    return product(map(coin, ks))


EXACT, FIELD = "exact", [None]  # A claim holds modulo p, in the rationals, or modulo the prime in a leaf (fields.py).


class Ring:
    """G, or the ring of its logarithms (third.py)."""

    def __init__(self, log):
        self.log, self.number = log, number(self)


@contextmanager
def in_field(field):
    FIELD.append(field)
    try:
        yield
    finally:
        FIELD.pop()


def by_field(function):
    """A cache for each field."""
    made = cache(lambda _, *args: function(*args))
    return wraps(function)(lambda *args: made(FIELD[-1], *args))


class Claim:
    """The terms add up to 0, at all values of their free variables, once the pending coins are summed over 0 and 1."""

    def __init__(self, terms, pending=()):
        self.terms, self.pending, self.field = tuple(terms), tuple(pending), FIELD[-1]
        self.hash = hash((self.terms, self.pending))

    def __hash__(self):
        return self.hash

    def __eq__(self, other):
        return self is other or (
            isinstance(other, Claim)
            and self.hash == other.hash
            and (self.field, self.terms, self.pending) == (other.field, other.terms, other.pending)
        )

    def __repr__(self):
        return "".join(f"\n    {t}" for t in self.terms[:12]) + f"\n    and {len(self.terms) - 12} more" * (
            len(self.terms) > 12
        )

    @cached_property
    def free(self):
        return tuple({v: None for t in self.terms for v in t.free})

    @cached_property
    def leaves(self):
        return {leaf: None for t in self.terms for leaf in t.leaves}

    @cached_property
    def coins(self):
        return {f.head[1]: None for t in self.terms for f in t.fs if f.kind in ("vec", "pow", "bit")}

    def over(self, now=None):
        """With the time up to which its coins are drawn, by default all of them."""
        return List(), max((k[0] + 1 for k in self.coins), default=0) if now is None else now, self

    def debt(self, now=None):
        if isinstance(self.field, Ring):
            return "third", self.field.log, self.over(now)
        return "late", some(None if self.field is EXACT else self.field), self.over(now)


def equal(left, *right):
    return Claim([left, *(-t for t in right)])


class Leaf:
    """An array, which is 0 outside its shape. If it has a move, that comes just before its first use, after those of the leaves it reads."""

    claim = move = debt = None
    reads = ()
    narrow = False  # whether an entry is sent in 8 bytes
    veiled = (
        False  # It is public, but counts as a secret, since the verifier reads it only through leaves from clear().
    )
    fed = False

    def __init__(self, name, shape, shown=False):
        self.name, self.shape, self.shown, self.serial, self.of = name, tuple(shape), shown, len(LEAVES), self
        LEAVES.append(self)

    def __repr__(self):
        return self.name

    def __call__(self, *args):
        assert len(args) == len(self.shape), f"{self} has the shape {self.shape}"
        return single(("leaf", self), *args)

    def power(self, exponent, *args):
        return single(("power", self), exponent, *args)

    @property
    def tops(self):
        return List(n - 1 for n in self.shape)


class View(Leaf):
    """A leaf as the binary field reads it (extension.py)."""

    def __init__(self, of, kind, shape):
        super().__init__(f"{of}.{kind}", shape, of.shown)
        self.of, self.kind = of, kind

    def __hash__(self):
        return self.serial


DOMAIN = Leaf("domain", [2**32], shown=True)
TWO, HALF = View(DOMAIN, 5, ()), View(DOMAIN, 6, ())  # The binary field reads them as x and y.


def define(name, params, *terms):
    """A leaf that is this sum. Its .claim is known. The name may be a leaf that waits for its definition."""
    terms = [t.at(idle) if (idle := {v: 0 for v in t.free if not v.top and v not in params}) else t for t in terms]
    leaf = name if isinstance(name, Leaf) else Leaf(name, (v.size for v in params), all(t.shown for t in terms))
    if FIELD[-1]:
        return FIELD[-1].residue(leaf, List(params), List(terms))
    leaf.claim, leaf.move = equal(leaf(*params), *terms), ("define", leaf, List(params), List(terms))
    leaf.reads = list(leaf.claim.leaves)[1:]
    leaf.veiled = not leaf.shown and all(x.shown or x.veiled for x in leaf.reads)
    assert len(leaf.claim.free) == len(params), f"{name} has other free variables than {params}: {leaf.claim}"
    return leaf


def veil(leaf):
    leaf.shown, leaf.veiled = False, True
    return leaf


def clear(name, params, *terms):
    """A leaf that the verifier computes from veiled ones."""
    leaf = define(name, params, *terms)
    assert leaf.shown or leaf.veiled, f"{name} reads a secret"
    for x in leaf, leaf.of:
        x.shown, x.veiled, x.fed = True, False, True
    return leaf


@by_field
def constants(*values):
    """A list of integers, as a leaf that can be unfolded."""
    i = Var("i", len(values))
    return define("constants", [i], *(x * tie(i, j) for j, x in enumerate(values) if x))


# In the file a plain tuple is its fields, a string is a constructor, and a list or List begins with its length.


class Name:
    """Of a variable, without its size."""

    def __init__(self, of):
        self.of = of


class List(tuple):
    pass


def tops(vs):
    return List(v.top for v in vs)


def some(x):
    return "none" if x is None else ("some", x)


def props(things):
    """Claims and debts. A debt is a tuple that begins with its constructor."""
    things = [x.debt() if getattr(x, "field", None) else x for x in things]
    return tuple(List(x for x in things if isinstance(x, Claim) == claims) for claims in (True, False))


class Reason(namedtuple("Reason", "needs gives rule steps where")):
    __slots__, __eq__, __hash__ = (), object.__eq__, object.__hash__


GIVEN = {}  # claims of other fields that a rule gives outright, with their Reasons
Law = namedtuple("Law", "needs gives")  # both from props()


def given(rule, *gives):
    """A rule of the current field that needs nothing. Returns the first thing that it gives."""
    if gives[0] not in GIVEN:
        GIVEN.update(dict.fromkeys(gives, Reason([], gives, of_field(*rule), None, "")))
    return gives[0]


def of_field(*words):
    if isinstance(FIELD[-1], Ring):
        return "third", FIELD[-1].log, words
    return "exact", some(None if FIELD[-1] is EXACT else FIELD[-1]), words


Table = namedtuple("Table", "T ps rows rules wholes rests inner")
Chart = namedtuple("Chart", "T ps rows inner own loose more outs")


class Packed:
    """Steps as numbers, each with its kind in the lowest three bits. It keeps the leaves that have to be defined first."""

    __slots__ = "codes", "first", "end", "leaves"

    def fill(self, step):
        codes, leaves = array("I"), {}
        add = codes.append

        def pack(x, named):
            if (kind := type(x)) is str:
                add(number(x) << 3)
            elif kind is Aff or kind is Variable:
                add(number(x) << 3 | INDEX)
            elif kind is int:
                add(x << 3 | NUMBER if 0 <= x < 2**29 else number(str(x)) << 3)
            elif kind is Factor:
                codes.extend(divmod(x.key, 2**32))
            elif kind is Term:
                codes.extend((len(x.bound) << 16 | len(x.fs) << 3 | TERM, number(str(x.coef)) << 3))
                codes.extend([v.code for v in x.bound])
                for f in x.fs:
                    codes.extend(divmod(f.key, 2**32))
                leaves.update(dict.fromkeys(f.leaf.of for f in x.fs if f.leaf) if named else ())
            elif kind is Name:
                add(number(x.of) << 3 | NAME)
            elif kind in (tuple, List, list):
                if kind is not tuple:
                    add(len(x) << 3 | NUMBER)
                named = named and x[:1] not in (("rw",), ("collect",))
                for y in x:
                    pack(y, named)
            elif kind is Label:
                add(x.number << 3 | THING)
            else:
                assert isinstance(x, (Claim, Leaf, Packed)), x
                add(number(x) << 3 | THING)
                leaves.update(dict.fromkeys(leaf.of for leaf in getattr(x, "leaves", [x])) if named else ())

        pack(step, True)
        self.codes, self.first, self.end, self.leaves = codes[:], 0, len(codes), tuple(leaves)
        return self

    def __getitem__(self, i):
        return ("both",)[i]


def digest(*key):
    return (hash(key) << 64 ^ hash((1, *key))) % 2**128


def marks(t):
    return str(t.coef), [v.code for v in t.bound], [f.key for f in t.fs]


class Gap(dict):
    """Counts on from earlier numbers, but forgets them."""

    def __init__(self, earlier=()):
        self.earlier = len(earlier)

    def __len__(self):
        return self.earlier + super().__len__()


class Writer:
    skipped = 0  # numbers of leaves, after the reserved ones

    def __init__(self, file, reserved):
        self.file, self.words, self.ids = file, [], {leaf: i for i, leaf in enumerate(reserved)}
        self.words_seen = {
            i: i for i in range(3)
        }  # The file numbers them in its own order. The kernel has the first three.
        self.numbers, self.texts = {kind: Gap() for kind in (Factor, Term, Claim, Table, Law)}, {}

    def name(self, v):
        level, word = divmod(v.name, LEVEL)
        return level * LEVEL + self.words_seen.setdefault(word, len(self.words_seen))

    def text(self, x):
        if (words := self.texts.get(x)) is None:
            words = self.texts[x] = (
                " ".join([f"{x.c} {len(x.ms)}", *(f"{m} {self.text(v)}" for m, v in x.ms)])
                if type(x) is Aff
                else f"{x.top} {self.name(x)}"
            )
        return words

    def line(self, x):
        self.words = []
        self.put(x)
        self.file.write(" ".join(self.words) + "\n")

    def factor(self, key):
        if (n := (numbers := self.numbers[Factor]).get(key)) is None:
            self.words.append("+")
            self.put(THINGS[key >> 35], List(THINGS[key >> 3 & 0x1FFFFFFF]))
            numbers[key] = len(numbers)
        else:
            self.words.append(str(n))

    def term(self, coef, bound, fs):
        """By the numbers of its parts."""
        if (n := (numbers := self.numbers[Term]).get(key := digest(coef, *bound, -1, *fs))) is None:
            self.words += ("+", coef, str(len(bound)), *(self.text(THINGS[v >> 3]) for v in bound), str(len(fs)))
            for f in fs:
                self.factor(f)
            numbers[key] = len(numbers)
        else:
            self.words.append(str(n))

    def unpack(self, codes):
        codes, words = iter(codes.tolist()), self.words
        for code in codes:
            if (kind := code & 7) == WORD:
                words.append(THINGS[code >> 3])
            elif kind == NUMBER:
                words.append(str(code >> 3))
            elif kind == INDEX:
                words.append(self.text(THINGS[code >> 3]))
            elif kind == FACTOR:
                self.factor(code << 32 | next(codes))
            elif kind == TERM:
                self.term(
                    THINGS[next(codes) >> 3],
                    [next(codes) for _ in range(code >> 16)],
                    [next(codes) << 32 | next(codes) for _ in range(code >> 3 & 8191)],
                )
            elif kind == NAME:
                words.append(str(self.name(THINGS[code >> 3])))
            else:
                self.put(THINGS[code >> 3])

    def put(self, *things):
        words, text, put = self.words, self.text, self.put
        for x in things:
            if (kind := type(x)) is str:
                words.append(x)
            elif kind is Aff or kind is Variable:
                words.append(text(x))
            elif kind is int:
                words.append(str(x))
            elif kind is Factor:
                self.factor(x.key)
            elif kind is Term:
                self.term(*marks(x))
            elif kind is Packed:
                self.unpack(x.codes[x.first : x.end])
            elif (numbers := self.numbers.get(kind)) is not None:
                words.append("+" if (n := numbers.get(x)) is None else str(n))
                if n is None:
                    put(*(List(x.pending), List(x.terms)) if kind is Claim else x)
                    numbers[x] = len(numbers)
            elif kind is Label:
                words.append(str(x.final))
            elif kind is Name:
                words.append(str(self.name(x.of)))
            elif isinstance(x, (tuple, list)):
                if kind is List or kind is list:
                    words.append(str(len(x)))
                put(*x)
            elif isinstance(x, Leaf):
                n = self.ids.setdefault(x.of, self.skipped + len(self.ids)) + 2**32 * x.of.narrow
                words.append(str(8 * n + x.kind if isinstance(x, View) else n))
            else:
                words.append(str(int(x)))
