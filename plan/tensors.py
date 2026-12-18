# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tensors on named axes, as sums of products (PROTOCOL.md, section 2). README.md shows their use."""

import re
from collections import namedtuple
from fractions import Fraction
from functools import cached_property, reduce
from itertools import accumulate, chain, count
from math import inf, prod
from numbers import Integral, Rational
from operator import mul
from types import SimpleNamespace

import numpy as np

from plan.program import Buffer, round_up
from plan.rationals import Scalar, pieces, rational, times
from plan.rooms import Mask, Size, is_roomy, join, masks_of, meet, misplaced

# names of the planner's own axes, and words that its calls take beside axes
KEPT = re.compile(
    r"which|pad|j2|(run|draws?|abreast)\d+|drawn_.*|.*['^~].*|apart|digits|each|kind|label|least|name|self|single", re.S
)


class Axis(str):
    """A name with a size. Axes are also the variables of terms; base is the one that a variable stands for."""

    serial = count()
    named, cards = {}, {}  # by name, whether the planner made it, and whether it counts cards

    def __new__(cls, name, size, is_card=False, base=None, kept=False):
        if not base and (not kept and KEPT.fullmatch(name) or cls.named.setdefault(name, kept) != kept):
            raise ValueError(f"the planner keeps the name {name}")
        if not base and cls.cards.setdefault(name, is_card) != is_card:
            raise ValueError(f"{name} names a card and another axis")
        if is_card and masks_of(size):
            raise ValueError(f"{name} has a mask along the cards")
        if type(size) is Size and (size.parts is None or size.masks and size.parts[1:]):
            raise ValueError(f"{name} needs a room with masks on all of it")
        self = super().__new__(cls, name)
        self.size, self.is_card, self.base, self.kept = size, is_card, base or self, kept
        return self

    def prime(self, k):
        assert type(k) is int
        return Axis(f"{self.base}'{k}", self.size, self.is_card, self.base) if k else self.base

    def fresh(self):
        return Axis(f"{self.base}'_{next(Axis.serial)}", self.size, self.is_card, self.base)

    def sized(self, size):
        """The same axis, with other live entries."""
        return Axis(str(self), size, self.is_card, None if self.base is self else self.base.sized(size), self.kept)


def flat(axes):
    return (axes,) if isinstance(axes, Axis) else tuple(a for part in axes for a in flat(part))


def size(axes):
    return prod([a.size for a in axes])


def sizes(axes):
    return {a: a.size for a in axes}


def union(*lists):
    return tuple(dict.fromkeys(chain.from_iterable(lists)))


def aligned(data, axes, to):
    """A numpy array on axes, shaped to broadcast on the axes 'to'."""
    data = data.transpose([axes.index(a) for a in to if a in axes])
    return data.reshape([a.size if a in axes else 1 for a in to])


class Term(namedtuple("Term", "coef factors")):
    """coef x the product of the factors. A factor is (leaf, one variable for each of the leaf's axes)."""

    @property
    def variables(self):
        return union(*[variables for _, variables in self.factors])

    def renamed(self, names):
        return Term(self.coef, tuple([(leaf, tuple(map(names.get, vs, vs))) for leaf, vs in self.factors]))

    def refreshed(self, free, names=()):
        """With new names for the variables that aren't free, and the given ones for those that are."""
        return self.renamed({v: v.fresh() for v in self.variables if v not in free} | dict(names))

    def times(self, other):
        return Term(times(self.coef, other.coef), self.factors + other.factors)


def spread(term, axes):
    """The term, summed over axes that it lacks."""
    ones = tuple((Ones(a), (a,)) for a in axes if is_roomy(a.size))
    return Term(times(term.coef, size(a for a in axes if not is_roomy(a.size))), term.factors + ones)


def own_sizes(factors):
    """For each variable, where the product of the factors can differ from 0."""
    found = {}
    for leaf, variables in factors:
        for a, v in zip(leaf.axes, variables):
            found[v] = meet(found.get(v, int(a.size)), a.size)
    return found


def confined(term, axes, variables):
    """The term, times the masks of these axes that it lacks."""
    own = own_sizes(term.factors)
    ones = tuple((Ones(a), (v,)) for a, v in zip(axes, variables) if masks_of(a.size) - masks_of(own.get(v, 1)))
    return Term(term.coef, term.factors + ones)


def joined_axes(axes, terms, how=join):
    """The axes, with the live entries of all the terms (join) or of each (meet)."""
    roomy = any(is_roomy(a.size) for term in terms for leaf, _ in term.factors for a in leaf.axes)
    owns = [own_sizes(term.factors) for term in terms] if roomy or masks_of(size(axes)) else []
    if odd := [a for a in axes if owns and masks_of(a.size).difference(*(masks_of(own.get(a)) for own in owns))]:
        raise ValueError(f"no term has the mask on {odd[0]}")
    if not roomy:
        return axes
    found = {a: [own[a] for own in owns if a in own] for a in axes}
    return tuple(a.sized(reduce(how, found[a])) if found[a] and not a.is_card else a for a in axes)


def alike(axes, others):
    own = sizes(axes)
    if odd := [a for a in others if own.get(a, a.size) != a.size]:
        raise ValueError(f"{odd[0]} has two sizes")


def among(axes, others):
    alike(axes, others)
    if odd := [a for a in others if a not in axes]:
        raise ValueError(f"{odd[0]} isn't among {axes}")


def masked_alike(terms, axes, lost):
    """On each of these axes lost(a term's masks, the axis's) must be empty."""
    for own in (own_sizes(term.factors) for term in terms):
        if odd := [a for a in axes if lost(masks_of(own.get(a)), masks_of(a.size))]:
            raise ValueError(f"the mask on {odd[0]} would be lost")


def has_masks(terms, keys):
    if masked := [a for a in keys if masks_of(a.size)]:
        masked_alike(terms, masked, lambda own, key: key - own)


def implied(terms, axes):
    """A term that lacks an axis is live where the others are. By axis, the masks that this gives it."""
    found = {}
    for a in axes if Mask.made else ():
        own = [masks_of(own_sizes(term.factors)[a]) for term in terms if a in term.variables]
        if len(own) < len(terms) and own and all(own):
            found[a] = frozenset.intersection(*own) or frozenset.union(*own)
    return found


def names_masks(a, keys):
    """Whatever takes the tensor a on these axes must name the masks that its terms only imply."""
    owns = [own_sizes(term.factors) for term in a.terms] if a.owed else []
    for key in () if a.meant else keys:
        owed = {m for own in owns for m in a.owed.get(key, frozenset()) - masks_of(own.get(key))}
        if (owed | implied(a.terms, [key]).get(key, set())) - masks_of(key.size):
            raise ValueError(f"{key} must name the mask of a term that lacks it")


def uneven(terms, axes):
    """The axes on which terms differ in their masks."""
    owns = [own_sizes(term.factors) for term in terms] if Mask.made else []
    return [a for a in axes if len({masks_of(own[a]) for own in owns if a in own}) > 1]


class Tensor:
    """A sum of terms. Each is summed over its variables that aren't among the axes, and constant
    along the axes that it lacks. reads is the set of tables and weights on which it depends."""

    __array_ufunc__ = None
    owed = {}  # by axis, masks that a term lost when a product gave it the axis
    meant = False

    def __init__(self, axes, terms, *owed):
        for a, masks in (item for part in owed for item in part.items()):
            self.owed = self.owed | {a: self.owed.get(a, frozenset()) | masks}
        self.axes, self.terms = axes, [term for term in terms if rational(term.coef)]
        self.reads = frozenset().union(*(leaf.reads for term in self.terms for leaf, _ in term.factors))
        alike(axes, (v for term in self.terms for _, variables in term.factors for v in variables))

    def __add__(self, other):
        if hasattr(other, "banks"):  # It holds several tensors.
            return NotImplemented
        other = tensor(other)
        return Tensor(union(self.axes, other.axes), self.terms + other.terms, self.owed, other.owed)

    def __mul__(self, other):
        if hasattr(other, "banks"):
            return NotImplemented
        a, b = self, tensor(other)
        if a.reads and b.reads:  # A product of two secret sums stays one product.
            a, b = (Virtual("sum", x, summed_axes(x)) if len(x.terms) > 1 else x for x in (a, b))
            b = a if other is self else b
        terms, both = [s.times(t.refreshed(b.axes)) for s in a.terms for t in b.terms], {*a.axes} & {*b.axes}
        lost = (implied(x.terms, both) for x in (a, b) if not x.meant)
        made = Tensor(union(a.axes, b.axes), terms, a.owed, b.owed, *lost)
        return made.as_written() if a.meant and not b.axes or b.meant and not a.axes else made

    def __truediv__(self, other):
        return self * (other.inverse() if isinstance(other, Public) else Scalar(Fraction(1, rational(other))))

    def __neg__(self):
        return self * -1

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __radd__(self, other):
        return self + other

    def __rmul__(self, other):
        return self * other

    def sum(self, *axes):
        axes = flat(axes)
        assert set(axes) <= set(self.axes), f"a sum over {axes} of a tensor on {self.axes}"
        alike(self.axes, axes)
        names = {a: a.fresh() for a in axes}
        own = [a for a in summed_axes(self) if a in axes]
        terms = [spread(t, [a for a in own if a not in t.variables]) for t in self.terms]
        has_masks(terms, axes)
        if odd := not self.meant and uneven(self.terms, axes):
            raise ValueError(f"terms of a sum over {odd[0]} differ in their masks")
        names_masks(self, axes)
        owed = {a: masks for a, masks in self.owed.items() if a not in axes}
        return Tensor(tuple(a for a in self.axes if a not in axes), [t.renamed(names) for t in terms], owed)

    def as_written(self):
        """The same, by an author who means each term to count wherever its own factors are live."""
        a = Tensor(self.axes, self.terms)
        a.meant = True
        return a

    def becomes_rule(self, on=()):
        """Equal forms are one object, which has one place where it holds."""
        if hasattr(self, "holds"):
            raise ValueError(f"a rule on {self.axes} came twice")
        among(self.axes, on)
        others = tuple(a.sized(int(a.size)) for a in self.axes if a not in on)
        names_masks(self, on + others if on else joined_axes(others, self.terms, meet))
        self.holds = on

    def at(self, index):
        """Renames the axes that index sends to axes, and fixes those that it sends to numbers."""
        names = {}
        for axes, to in index.items():
            if isinstance(to, Integral):
                self = (Map((), flat(axes), to) * self).sum(axes)
            else:
                names.update(zip(flat(axes), flat(to), strict=True))
        assert all(a in self.axes and a.size == b.size for a, b in names.items()), f"{names} on {self.axes}"
        alike(self.axes, names)
        terms = [term.renamed(names) for term in self.terms]
        has_masks(self.terms, names)
        has_masks(terms, names.values())
        if cards := [b for a, b in names.items() if b.is_card and not a.is_card]:
            masked_alike(terms, cards, lambda own, key: own)
        assert all(len(set(vs)) == len(vs) for term in terms for _, vs in term.factors), "a diagonal needs a map"
        owed = {names.get(a, a): masks for a, masks in self.owed.items()}
        return Tensor(union(names.get(a, a) for a in self.axes), terms, owed)


def summed_axes(a):
    """A term that lacks an axis is live where the others are."""
    return joined_axes(a.axes, a.terms)


def tensor(x):
    assert isinstance(x, (Tensor, Rational)), f"{x!r} is neither a tensor nor a rational number"
    return x if isinstance(x, Tensor) else Tensor((), [Term(times(x, 1), ())])


def holds_draws(factors):
    return any(leaf.holds_draws for leaf, _ in factors)


class Leaf(Tensor):
    """What terms are products of. It is secret if it reads anything. If it has an array, that is a
    program's, on the leaf's axes but for card, the one along which the cards hold it (or None)."""

    sparse = False  # whether it is public and mostly 0
    where = None  # a one-hot's axes, and the prover's list of where its ones lie on them
    at_once = False  # see Folder.at_once
    lazy = False  # whether it is a form that the prover reads from its planes
    paired = False  # the same, but moves are chosen as if it were written out
    pair = ()  # two paired forms whose product it is, and which folds read in its place
    folded_by = None  # see Table.fold_by
    cuts = {}  # by the number of a product's secret factors, if this is its first: the cut to take
    beside = None  # If set, a rule on it waits until the products of this tensor have no weights left, and shares their rounds.
    after = None  # If set, a rule on it waits until this stored tensor has no claims left, so that it can take the point of their terms.
    eager = False  # If set, its products wait for no other term.
    follows = (
        {}
    )  # by the name of a move's first tensor: the cut that waiting claims on this one take beside it. No other merges them.
    carried = False  # whether it is a stored bf16 tensor whose late claims wait for its table's tick (spec/PROTOCOL.md, section 8)
    draw_of = None  # the copy whose drawn places it lists, if the verifier lacks them (spec/PROTOCOL.md, section 10)
    collects = False  # If set, claims that wait on it are added up after each tick, so that their weights needn't last.
    one_hot = None  # if it lists a batch's layout, the same map as a product (large.py)
    weighed = False  # whether its definition holds late coins
    made_of = ()  # the terms whose sum it is, if the folder made it and it is public

    def __init__(self, name, axes, reads=(), array=None):
        assert len(set(axes)) == len(axes), f"{name} has an axis twice: {axes}"
        self.name, self.axes, self.reads, self.array = name, axes, frozenset(reads), array
        self.card = axes[0] if array and array.per_card else None
        if isinstance(self, (Weight, Implicit, Form)) and any(a.base is not a for a in axes):
            raise ValueError(f"{name} lies on variables of the planner")
        own = array.axes if array and isinstance(self, Virtual) else {}
        if any(masks_of(a.size) - masks_of(n) for a in axes if (n := own.get(a))):
            raise ValueError(f"{name} has a mask that its array lacks")
        if array and isinstance(self, (Public, Map)):
            Buffer.shut.add(array.buffer)
        if array and not reads and misplaced(array, sizes(axes)):
            raise ValueError(f"{name} has a mask that lies elsewhere in its buffer")
        self.terms = [Term(1, ((self, axes),))]

    def __repr__(self):
        return self.name

    @cached_property
    def holds_draws(self):
        return bool(self.draw_of) or holds_draws(f for term in self.made_of for f in term.factors)

    @cached_property
    def bulk(self):
        """The entries of the largest constant that it holds."""
        return inf if self.one_hot else max((leaf.bulk for term in self.made_of for leaf, _ in term.factors), default=0)

    def load(self, program):
        return self.array


def shaped(data, axes):
    """The array on these axes. Its own may be coarser or finer, but not cut otherwise."""
    own, wanted = ({*accumulate(map(int, shape), mul)} - {1} for shape in (data.shape, [a.size for a in axes]))
    if not (own <= wanted or wanted <= own):
        raise ValueError(f"numbers of shape {data.shape} don't lie on {axes}")
    return data.reshape([a.size for a in axes])


def numbers(data, axes):
    data = shaped(np.array(data, object), axes)
    if not all(
        kind is Fraction or issubclass(kind, (Integral, np.bool_)) and kind is not Size
        for kind in set(map(type, data.flat))
    ):
        raise ValueError("public numbers must be exact, and no sizes")
    return data


class Public(Leaf):
    """Integers that the planner knows (data), or a field array that both sides compute."""

    origin = None  # the tensor whose values the array holds, if any
    of_bits = False  # whether these are 0 or 1, so that exact rules may read it

    def __init__(self, axes, data=None, array=None):
        super().__init__("public", axes, array=array)
        self.data = None if data is None else numbers(data, axes)
        if data is not None:
            self.bulk = np.count_nonzero(self.data)

    @cached_property
    def pieces(self):
        return self.data is not None and pieces(self.data.flat)

    def load(self, program):
        if program.is_late and self.pieces:
            return program.residues(self.pieces).reshape(**sizes(self.axes))
        self.array = self.array or program.const(self.data.ravel()).reshape(**sizes(self.axes))
        return self.array

    def inverse(self):
        if isinstance(self, Told) or self.data is None:
            raise ValueError(f"the planner can't divide by {self}")
        inverses = {x: Scalar(Fraction(1, x)) for x in set(map(rational, self.data.flat))}
        return Public(self.axes, [inverses[rational(x)] for x in self.data.flat])


class Told(Public):
    """A model's words. Rules read them like public numbers of at most the size 'most'."""

    def __init__(self, name, axes, data, most):
        super().__init__(axes, data)
        if data is not None and any(type(x) is Fraction and x % 1 for x in self.data.flat):
            raise ValueError(f"{name} has a fraction")
        self.name, self.most, self.range, self.bulk = name, most, (-most, most), np.size(self.data)

    def load(self, program):
        self.array = self.array or program.words(
            self.name, self.data, self.most.bit_length(), self.range, **sizes(self.axes)
        )
        program.frozen.add(self.array.buffer)
        return self.array


class Masks(Public):
    """Ones on an axis, which stand for its masks. One object serves all programs."""

    def load(self, program):
        return program.const(self.data.ravel()).reshape(**sizes(self.axes))


def unmasked(term):
    """The term, without masks that its other factors have."""
    factors = list(term.factors)
    for f in [f for f in factors if isinstance(f[0], Masks)]:
        factors.remove(f)
        if (own := own_sizes(factors).get(f[1][0])) is None or masks_of(f[0].axes[0].size) - masks_of(own):
            factors.append(f)
    return Term(term.coef, tuple(factors))


def Ones(axis, made={}):
    key = str(axis.base), masks_of(axis.size), int(axis.size)
    if key not in made:
        made[key] = Masks((axis.base.sized(axis.size),), [1] * axis.size)
        made[key].bulk, made[key].name = 0, "masks alone"
    return made[key]


class Map(Leaf):
    """1 where the flat index on target is the entry at source of a list: data, or an array on source."""

    def __init__(self, source, target, data=None, array=None):
        super().__init__("map", source + target, array=array)
        self.source, self.target = source, target
        if data is not None and (
            np.asarray(data).dtype.kind not in "iub"
            or not isinstance(data, (np.ndarray, range))
            and Size in map(type, np.array(data, object).flat)
        ):
            raise ValueError("a map takes plain integers")
        self.data = None if data is None else shaped(np.array(data, np.int64), source)
        assert data is None or 0 <= self.data.min() <= self.data.max() < int(size(target))

    def as_vector(self):
        return Public(tuple(a.sized(int(a.size)) for a in self.target), np.arange(int(size(self.target))) == self.data)

    def indices(self):
        """The data as an index on each axis of the target."""
        return [self.data // int(size(self.target[i + 1 :])) % int(axis.size) for i, axis in enumerate(self.target)]

    def load(self, program):
        self.array = self.array or program.const(self.data.ravel(), "list").reshape(**sizes(self.source))
        return self.array


class Virtual(Leaf):
    """A tensor with a definition. With an array it is stored."""

    onward = (
        None  # If set, it turns a claim into equal terms, in place of the definition. Such claims are merged first.
    )
    jointly = None  # The same for all claims of a tick at once. They aren't merged, so its values are never needed.
    gathers = False  # If set, its claims become one before they go on.
    brief = False  # If set, a copy's claims go to its definition, so that the store needn't outlast its reader's tick.
    reach = None  # If set, a test of whole numbers must keep it within so many bits.
    opens = ()  # the tensors below it whose definitions jointly reads
    unpack = finish = None  # If set, Function.drop takes the first step in place of its own, and then the second.

    def __init__(self, name, definition, axes, array=None):
        assert set(definition.axes) <= set(axes), f"{name} is defined on {definition.axes}, not {axes}"
        alike(axes, definition.axes)
        names_masks(definition, axes)
        super().__init__(name, axes, definition.reads, array)
        self.definition = definition

    def expand(self, variables):
        """The terms of its definition, at these variables."""
        terms = [term.refreshed(self.definition.axes, zip(self.axes, variables)) for term in self.definition.terms]
        return (
            [confined(term, self.axes, variables) for term in terms]
            if any(is_roomy(a.size) for a in self.axes)
            else terms
        )


class Part(Virtual):
    """A stored tensor of residues. Before its first read under each prime, the step .make writes a new .array."""

    prime = 0

    def load(self, program):
        if self.prime != program.prime:
            assert program.is_late, f"only exact rules can read {self}"
            self.prime, self.array = program.prime, program.field(self.name, self.array.buffer.each, **self.array.axes)
            self.make()
        return self.array


class Weight(Leaf):
    """Part number 'part' of a commitment. A claim on it has one weight on the axes in .line, and one on those before them."""

    tiled = False  # whether it lies in tiles (tiles.py)
    on_limb = None  # the weights under which ordinary rules read a bf16 buffer's limbs

    def __init__(self, name, commitment, part, rows, columns, array):
        super().__init__(name, rows + columns, [commitment], array)
        self.commitment, self.part, self.rows, self.columns, self.line = commitment, part, rows, columns, columns

    def shorten_line(self, width, least):
        """A product's claim on a matrix parts best after the matrix's own rows, however many of these the columns hold."""
        ends = [self.columns[k:] for k in range(len(self.columns))]
        self.line = min(
            (axes for axes in ends if size(axes) >= least and size(axes) % width == 0), key=size, default=self.columns
        )


class Implicit(Leaf):
    """A stored tensor with no definition. take() ends a claim, given as one weight for each group of axes."""

    groups = take = bound = None  # bound is a tensor whose largest size bounds its own


class Form(Leaf):
    """c0 + the sum of coefs[plane] x plane, for each entry of a table. For a one-hot, where is (its axes, a secret
    list on the others). Equal forms are one object."""

    def __init__(self, table, coefs, c0, where=None):
        fields = [name for name, planes in table.fields.items() if not coefs.keys().isdisjoint(planes)]
        super().__init__(f"{table.name}.{'+'.join(fields)}", table.axes, [table])
        self.varying = min(coefs, default=0) < 0  # Plane ~i is the table's varying form i.
        if self.varying:
            self.reads |= table.varying.coefs.reads
        self.table, self.card, self.coefs, self.c0, self.where = table, table.card, coefs, c0, where
        self.long = (
            any(c % 1 for c in (c0, *coefs.values())) or abs(c0) + sum(map(abs, coefs.values())) >= 2**118
        )  # Then no int buffer holds it.

    def __add__(self, other):
        if isinstance(other, Rational) and not self.varying:
            return self.table.form(self.coefs, self.c0 + rational(other))
        if isinstance(other, Form) and other.table is self.table and not (self.varying or other.varying):
            coefs = {i: self.coefs.get(i, 0) + other.coefs.get(i, 0) for i in self.coefs | other.coefs}
            return self.table.form(coefs, self.c0 + other.c0)
        return super().__add__(other)

    def __mul__(self, other):
        if isinstance(other, Rational) and not self.varying:
            return self.table.form({i: c * rational(other) for i, c in self.coefs.items()}, self.c0 * rational(other))
        return super().__mul__(other)

    def __getitem__(self, i):
        if self is not self.table.number(self.coefs):
            raise ValueError(f"only a plain number has planes, not this form of {self.table}")
        planes = list(self.coefs)[i]
        return self.table.number(planes if isinstance(i, slice) else [planes])

    def hot(self, axes, buffer):
        among(self.axes, axes := flat(axes))
        has_masks(self.terms, axes)
        assert buffer.axes.keys() == set(self.axes[1:]) - set(axes), f"the list of {self} needs its other axes"
        self.table.one_hots.append(Form(self.table, self.coefs, self.c0, (axes, buffer)))
        return self.table.one_hots[-1]


class Table:
    """A table of bits, whose place is (j1, a, j2) with the chunk on the outside. Its fields are its attributes."""

    one_point = False  # README.md, "What is cheap"
    long_ticks = False  # whether its tick and its copy's have several sum-checks anyway
    copier = None  # If set, its drawn(copy, array) gives a stored tensor at a copy's places.
    aside = False  # whether it only serves the proof of other tables' rules

    def __init__(self, name, card, place, slots, lanes, fields, chunk=(), hashed=False, align=4):
        self.name, self.card, self.hashed, self.align = name, card, hashed, align
        self.place, self.slots, self.lanes, self.chunk = place, slots, lanes, chunk = tuple(
            map(flat, (place, slots, lanes, chunk))
        )
        self.axes = (card, *place, *slots, *lanes)
        self.along = tuple(a for a in place if a not in chunk)
        start = place.index(self.along[0]) if self.along else 0
        self.j1, self.j2 = place[:start], place[start + len(self.along) :]
        assert self.j1 + self.along + self.j2 == place, f"the chunk of {name} must begin or end its place"
        if any(masks_of(a.size) != masks_of(sizes(place)[a]) for a in chunk):
            raise ValueError(f"the chunk of {name} differs from its place")
        assert size(lanes) == 32, f"{name} needs 32 lanes"
        if masks_of(size(lanes)):
            raise ValueError(f"{name} has a mask along its lanes")
        self.fields, self.forms, self.one_hots = {}, {}, []
        self.entry_rules, self.rules, self.wholes, self.limits = [], [], [], []  # The last are for a safeguard.
        self.exact_rules, self.on_copy = (
            [],
            None,
        )  # Those may span places, so the step on_copy(copy) gives a copy its own.
        self.planes = self.handle = self.coded = None
        self.varying, self.secret_claims = None, []
        self.fixed = False
        self.width = self.add_fields(fields)
        self.abreast = size(slots)  # slots in a place of the engine's

    def __repr__(self):
        return self.name

    @property
    def shape(self):
        return size(self.j1), size(self.along), size(self.j2 + self.slots) // self.abreast

    def fill_places(self, rows):
        """Cuts j2 and the slots anew for the engine, into places of up to so many rows."""
        within, every = size(self.j2 + self.slots), size(self.place + self.slots)
        step = 4 if self.width == 1 else 1  # Plain words stay without gaps.
        self.abreast = max(
            self.abreast,
            *(k for k in range(step, rows // self.width + 1, step) if within % k == every // self.card.size % k == 0),
            0,
        )

    def on_slots(self, weights):
        """Weights on the chunk and the slots, as the engine has these."""
        return weights.reshape(**self.handle.chunks, slot=self.handle.slots)

    def add_fields(self, fields):
        end = sum(map(len, self.fields.values()))
        for name, n in fields.items():
            assert not hasattr(self, name) and name != "width", f"{self} can't have a field named {name}"
            self.fields[name], end = range(end, end + n), end + n
            setattr(self, name, self.number(self.fields[name]))
        return end

    def form(self, coefs, c0=0):
        key = tuple(sorted((i, rational(c)) for i, c in coefs.items() if rational(c))), (c0 := rational(c0))
        if not all(isinstance(i, Integral) for i in coefs):
            raise ValueError(f"{self} has no such plane")
        if min(coefs, default=0) < 0 and key != (((min(coefs), 1),), 0):
            raise ValueError(f"a varying form of {self} stands alone")
        if key not in self.forms:
            self.forms[key] = Form(self, dict(key[0]), c0)
        return self.forms[key]

    def number(self, planes):
        if len({*(planes := [*planes])}) < len(planes):
            raise ValueError(f"a number of {self} has a plane twice")
        return self.form({plane: 2**i for i, plane in enumerate(planes)})

    def never(self, *forms):
        """The product of two forms is 0, or with more forms the sum of such products."""
        forms = tuple(self.form({}) + f for f in forms)
        assert (
            all(isinstance(f, Form) for f in forms) and len(forms) % 2 == 0
        ), f"an entry rule of {self} takes pairs of its forms"
        if any(c % 1 for f in forms for c in (f.c0, *f.coefs.values())):
            raise ValueError(f"an entry rule of {self} has a fraction")
        assert not self.fixed, f"{self} is hashed, or a rule that reads it has joined"
        self.entry_rules.append(forms)

    def bit(self, f):
        self.never(f, f - 1)

    def product(self, f, g):
        """f g, for two forms that the prover needn't write out (README.md)."""
        f.lazy = g.lazy = True
        return f * g

    def varying_forms(self, coefs, form, plane, multiples={}, apart=False):
        """Forms whose coefficients are a tensor, public or of weights, on the axis form, perhaps the chunk, which must then begin
        the place, and the axis plane: the constant, then the first planes. They are never unpacked, so store those
        that a product reads. multiples tells plan.unique which are a plain form times a factor that is never 0.
        'apart' says that none of the table's own rules reads them."""
        if self.varying:
            raise ValueError(f"{self} has varying forms already")
        by_chunk = not set(self.chunk).isdisjoint(coefs.axes)
        assert not (by_chunk and self.j2)
        among(axes := (form, *self.j1 * by_chunk, plane), coefs.axes)
        masked_alike(coefs.terms, axes, lambda own, kept: own - kept)
        if masks_of(plane.size):
            raise ValueError(f"{plane} has a mask")
        self.varying = SimpleNamespace(coefs=coefs, axes=axes, multiples=multiples, apart=apart)
        return [self.form({~i: 1}) for i in range(form.size)]

    def rule(self, a):
        a.becomes_rule(tuple(x for x in self.axes if x in a.axes))
        self.rules.append(self.own(a))

    def whole(self, a, bits):
        assert isinstance(a, Virtual) and a.array, "only a stored tensor can be shown whole"
        self.wholes.append((self.own(a), bits))

    def own(self, a):
        assert not self.hashed, f"{self} is hashed, so it has no rules of its own"
        assert not self.fixed, f"a rule that reads {self} has joined already"
        assert {self.card, *self.place} <= set(a.axes), f"a rule of {self} must have all axes of its place"
        return a

    def sources(self):
        """What its own rules read besides itself."""
        return set().union(*(a.reads for a in self.rules + self.exact_rules), *(a.reads for a, _ in self.wholes)) - {
            self
        }

    def fold_by(self, fold, tensors):
        self.one_point, self.fold_call = True, fold
        for role, a in tensors.items():
            a.folded_by = self, role

    def pack(self, values):
        """The words [cards, n] of the table, or of a copy, from {field: unsigned array on (card, place, slots, lanes)}."""
        slots, width = self.abreast, max(self.width, *(self.fields[name].stop for name in values))
        values = {name: np.asarray(x).reshape(self.card.size, -1, slots, 32) for name, x in values.items()}
        places = max(x.shape[1] for x in values.values())
        words = np.zeros((self.card.size, places, round_up(slots * width, self.align)), np.uint32)
        for name, x in values.items():
            x = x if x.dtype == object else x.astype(np.int64)
            assert not (x >> len(self.fields[name])).any(), f"{self}.{name} doesn't fit its planes"
            for i, plane in enumerate(self.fields[name]):
                bits = np.ascontiguousarray(x >> i & 1, np.uint8)
                words[:, :, plane : slots * width : width] = np.packbits(bits, -1, "little").view(np.uint32)[..., 0]
        return words.reshape(self.card.size, -1)

    def bits_of(self, words, width=None):
        """The planes, as a 0/1 array on (plane, card, place, slots, lanes)."""
        slots, width = self.abreast, width or self.width
        rows = words.reshape(-1, round_up(slots * width, self.align))[:, : slots * width].reshape(-1, width)
        bits = np.unpackbits(np.ascontiguousarray(rows.T).view(np.uint8), -1, bitorder="little")
        return bits.reshape(width, *(a.size for a in self.axes))

    def unpack(self, words):
        bits = self.bits_of(words)
        return {
            name: sum(
                bits[plane].astype(np.int64 if len(planes) < 63 else object) << i for i, plane in enumerate(planes)
            )
            for name, planes in self.fields.items()
            if planes.stop <= self.width
        }
