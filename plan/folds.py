# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Evaluates terms with the instruction "sum", summing their variables away in the cheapest order. See spec/MACHINE.md, section 3.

A map, or a one-hot with its list, is never written out if it can steer addresses instead.
Times are our prices, for one card.
"""

from collections import namedtuple
from functools import cache, reduce
from math import inf, prod
from operator import or_

from plan.program import Array
from plan.rationals import rational
from plan.rooms import common, held_by, is_roomy, masks_of, meet, switches, told_apart, usual
from plan.tensors import (
    Axis,
    Form,
    Leaf,
    Map,
    Public,
    Term,
    Virtual,
    Weight,
    joined_axes,
    own_sizes,
    size,
    sizes,
    spread,
    union,
)

LAUNCH, EXCHANGE = 4e6, 3e7


def live(variables):
    return tuple([v for v in variables if v.size > 1 or v.is_card])


def variables_of(factors):
    return live(union(*[variables for _, variables in factors]))


def local_size(variables):
    return prod([usual(v.size) for v in variables if not v.is_card])


def local_room(variables):
    return size(v for v in variables if not v.is_card)


def substitute(term, i, free=()):
    """The terms that result when factor i gives way to its definition."""
    leaf, variables = term.factors[i]
    rest = Term(term.coef, term.factors[:i] + term.factors[i + 1 :])
    terms = [rest.times(part) for part in leaf.expand(variables)]
    return [spread(t, [v for v in variables if v not in t.variables and v not in free]) for t in terms]


def expanded(term, free=(), fully=False):
    """The same sum, with no virtual tensor but stored ones and, unless fully, those that go on jointly."""
    for i, (leaf, _) in enumerate(term.factors):
        if isinstance(leaf, Virtual) and not leaf.array and (fully or not leaf.jointly):
            return [t for part in substitute(term, i, free) for t in expanded(part, free, fully)]
    return [term]


def digits(leaf):
    """The bytes of an integer entry, or 0 for a field element."""
    if not isinstance(leaf, Form):
        return leaf.array and (2 if leaf.array.buffer.bf16 else leaf.array.buffer.digits) or 0
    if leaf.long:
        return 0
    low, high = (leaf.c0 + sum(pick(c, 0) for c in leaf.coefs.values()) for pick in (min, max))
    return next(d for d in range(1, 32) if max(-low * 127, high * 128) * 255 <= 127 * 128 * (256**d - 1))


@cache
def secret_map(form):
    axes, array = form.where
    leaf = Map((*[form.card] * bool(form.card), *array.axes), axes, array=array)
    leaf.reads = form.reads
    return leaf


def steering(factor):
    """A one-hot as a map, and any other factor as it is."""
    leaf, variables = factor
    if not leaf.where:
        return factor
    names = dict(zip(leaf.axes, variables))
    return secret_map(leaf), tuple(names[a] for a in secret_map(leaf).axes)


# The search knows a factor only by its shape, in which a variable is a bit. A map has a target.
Shape = namedtuple("Shape", "mask card digits order target sparse lazy", defaults=[False])


def shapes_of(factors, bit):
    shapes = []
    for leaf, variables in factors:
        order = tuple(bit[v] for v in live(variables))
        target = sum(bit[v] for v in live(variables[len(leaf.source) :])) if isinstance(leaf, Map) else None
        card = bit.get(variables[0], 0) if leaf.card else 0
        shapes.append(Shape(sum(order), card, digits(leaf), order, target, leaf.sparse, leaf.lazy))
    return shapes


def arrange(shapes, card=0):
    """One instruction has one card variable, and one map at most for each variable. Returns that variable,
    those that maps decide, and the numbers of the factors that must first become plain shared arrays."""
    if not card:
        card = max(((s.target is not None, s.digits, s.card) for s in shapes if s.card), default=(0,))[-1]
    decided = sources = 0
    misfits = []
    for i, s in enumerate(shapes):
        circle = s.target and s.target & sources and s.mask & decided
        if s.card not in (0, card) or circle or s.target and s.target & (decided | card):
            misfits.append(i)
        elif s.target:
            decided, sources = decided | s.target, sources | s.mask & ~s.target
    return card, decided, misfits


def step_time(shapes, gone, count):
    """The time of one instruction that multiplies these factors and sums over gone, and its result's shape."""
    card, decided, misfits = arrange(shapes)
    every = reduce(or_, (s.mask for s in shapes))
    loops, outputs = count(every & ~decided & ~card), count(every & ~gone & ~card)
    inputs = [s for i, s in enumerate(shapes) if s.target is None or i in misfits]
    time = LAUNCH + 10 * outputs + sum(5 * count(s.mask & ~card) for s in inputs if not s.digits)
    time += sum(LAUNCH + (100 if shapes[i].card else 10) * count(shapes[i].mask) for i in misfits)
    time += EXCHANGE + 50 * outputs if card & gone else 0
    sparse = any(s.sparse for s in inputs)
    each = sum(3 + 2.5 * s.digits for s in inputs) + (30 if decided & ~gone else 1)
    ints = sorted((s for s in inputs if s.digits), key=lambda s: -count(s.mask))
    if pair := [s.lazy for s in ints[:2]] == [
        True,
        True,
    ]:  # Their product reads like three digits, if its runs are kept.
        shapes, ints[:2] = [s for s in shapes if not s.lazy], [ints[0]._replace(digits=3)]
    if ints and all(16 * count(s.mask) <= count(ints[0].mask) for s in ints[1:]):
        # The low price, if the integers end in a long run that is all summed, or all kept and no other factor's.
        inner = any(v & gone for v in ints[0].order[-1:])
        taken = reduce(or_, (s.mask for s in shapes if s is not ints[0] and (s.target or not inner)), card)
        run = 1
        for v in reversed(ints[0].order):
            if v & taken or bool(v & gone) != inner:
                break
            run *= count(v)
        if run >= (16 if inner else 128) and not (pair and inner):
            each = ints[0].digits * (0.04 if sparse and not inner else 0.38) + 25 / run
        elif ints[0].digits == 3 and not (inner or decided or ints[0].lazy) and gone & sum(ints[0].order[1:2]):
            if (
                outputs >= 2**19 and 8 <= loops / outputs <= 256 and count(taken) <= 2**17
            ):  # A few long slots go with the heads (prover/varying.cu).
                each = 2
    sparse = not ints and (8 * loops < outputs or sparse and loops < 4 * outputs)
    return time + each * loops, Shape(every & ~gone, card & ~gone, 0, (), None, sparse)


@cache
def route(shapes, keep, lengths, cards):
    """The least time to sum all variables but keep, and the steps. A step lists classes of like variables."""

    @cache
    def count(mask):
        return prod(n for i, n in enumerate(lengths) if mask >> i & 1)

    @cache
    def best(shapes, todo):
        found = (inf if todo else 0), ()
        every = (
            2 ** len(todo) - 1
        )  # With many classes the search takes too long: all of them, or one at a time, until few are left.
        for choice in (
            range(every, 0, -1) if len(classes) < 10 or len(todo) < 6 else (every, *(1 << i for i in range(len(todo))))
        ):
            step = tuple(c for i, c in enumerate(todo) if choice >> i & 1)
            gone = sum(step)
            time, result = step_time([s for s in shapes if s.mask & gone], gone, count)
            if time < found[0]:
                rest = best((*(s for s in shapes if not s.mask & gone), result), tuple(c for c in todo if not c & gone))
                found = min(found, (time + rest[0], (step, *rest[1])))
        return found

    def role(v, s):
        far = s.digits and v in s.order and count(sum(s.order[s.order.index(v) + 1 :])) >= 1024
        return bool(v & s.mask), bool(v & (s.target or 0)), far

    classes = {}
    for v in (1 << i for i in range(len(lengths))):
        if not v & keep:
            key = v & cards, *(role(v, s) for s in shapes)
            classes[key] = classes.get(key, 0) | v
    return best(shapes, tuple(classes.values()))


def is_vector(factor):
    leaf, variables = factor
    return len(live(variables)) < 2 and not isinstance(leaf, Map) and not leaf.reads


def plan(factors, keep):
    """The time and the steps that leave only the variables in keep. Public vectors count as free."""
    large = [steering(f) for f in factors if not is_vector(f)]
    bit = {v: 1 << i for i, v in enumerate(variables_of(large))}
    time, steps = route(
        tuple(shapes_of(large, bit)),
        sum(bit[v] for v in bit if v in keep),
        tuple(int(usual(v.size)) for v in bit),
        sum(bit[v] for v in bit if v.is_card),
    )
    alone = [[(v,)] for v in variables_of(factors) if v not in bit and v not in keep]
    return time, alone + [[tuple(v for v in bit if bit[v] & c) for c in step] for step in steps]


def fold_time(factors, keep):
    total = 0
    for term in expanded(Term(1, tuple(factors)), keep):
        forms = {leaf for leaf, _ in term.factors if isinstance(leaf, Form) and not leaf.where and not leaf.lazy}
        total += 1e15 * any(f.varying and not f.folded_by for f in forms)
        total += sum(
            LAUNCH + local_size(f.axes) * (20 * f.table.width if f.long else digits(f) + 1 + len(f.coefs) / 8) / 3
            for f in forms
        )
        total += plan(term.factors, keep)[0]
    return total


def pick(factor, axis, i):
    leaf, axes = factor[0], tuple(a for a in factor[1] if a != axis)
    return Leaf(leaf.name, axes, leaf.reads, leaf.array.at(**{axis: i})), axes


class Folder:
    """Writes the lines. Results are factors, and are remembered until forget()."""

    def __init__(self, program):
        self.p, self.known, self.folds = program, {}, {}
        self.asked = {}  # table -> role -> the weights and results of folds that its call has yet to make

    @property
    def masked(self):
        """Whether each mask must be met. A toy's one-time program may pass over some."""
        return self.p.nothing and not (self.p.toy and self.p.once)

    def forget(self):
        """Folds of weights stay, since a claim on them may wait for a later tick."""
        self.known, self.folds = {}, {leaf: folds for leaf, folds in self.folds.items() if isinstance(leaf, Weight)}

    def fold(self, factors, cut):
        """The product of the factors, summed over the variables outside the cut."""
        earlier = self.folds.setdefault(factors[0][0], {})
        axes = tuple(v for v in cut if v in variables_of(factors))
        if (factors, axes) not in earlier:
            result = (
                self.from_planes(factors, axes)
                or self.at_once(factors, axes)
                or self.evaluate([Term(1, self.reuse(factors, cut))], axes)
            )
            if digits(result[0]) and axes != cut:  # Beside an entrywise product, a row word must be a field array.
                result = self.write(self.new(axes, result[0].card and axes[0], [result]), [result])
            earlier[factors, axes] = result
        return earlier[factors, axes]

    def at_once(self, factors, axes):
        """If the tensor asks for it, one instruction folds it, with the product of all its weights."""
        weights = [f for f in factors[1:] if not isinstance(f[0], Map)]
        others, on = [f for f in factors if f not in weights], variables_of(weights)
        if factors[0][0].at_once and 32 * size(on) <= size(factors[0][1]) and self.reuse(factors, axes) is factors:
            views = [(self.view(f, card := f[0].card and f[1][0]), card) for f in weights]
            key = axes, *others, told_apart([(a.view(sizes(on)), a.axes, on, card) for a, card in views])
            if key not in self.known:
                self.known[key] = self.multiply([*others, self.multiply(weights, on)], axes)
            return self.known[key]

    def from_planes(self, factors, axes):
        """The fold of a form over its table's chunks and slots, if the table asks for one point."""
        (leaf, variables), *weights = factors
        form = leaf.definition if isinstance(leaf, Virtual) else leaf
        t, role = leaf.folded_by or (
            isinstance(form, Form) and not (form.varying or self.p.is_late) and form.table,
            None,
        )
        few = role and (axes == live(variables) or any(isinstance(x, Map) for x, _ in weights))
        if t and t.one_point and not few and variables == t.axes and axes == live((t.card, *t.along, *t.lanes)):
            on = live((t.card, *t.j1, *t.j2, *t.slots))
            w, result = self.write(
                self.new(on, t.card, weights, [Term(1, factors)]), self.reduce(weights, on)
            ), self.new(axes, t.card, factors)
            if role:
                self.asked.setdefault(t, {}).setdefault(role, []).append((w[0].array, result[0].array))
            else:

                def fold(out, c0, *coefs):
                    self.p.lanefolds(out, t.handle.planes, t.handle.shape, t.abreast, coefs, c0, w[0].array)
                    return out

                def in_parts(out, coefs):
                    wide = self.p.thrifty and sum(map(abs, coefs)) >= 2**31  # Then its heavy planes go separately.
                    high = [0 if c % 2**24 and abs(c) < 2**29 else wide * c >> 24 for c in coefs]
                    fold(out, *(c - (h << 24) for c, h in zip(coefs, high)))
                    return (
                        self.p.sum(out, in_parts(self.new(axes, t.card, factors)[0].array, high), scale=2**24, add=True)
                        if wide
                        else out
                    )

                in_parts(result[0].array, [form.c0] + [form.coefs.get(i, 0) for i in range(t.width)])
            return result

    def call_for_folds(self):
        for t, roles in self.asked.items():
            while some := {role: folds.pop() for role, folds in roles.items() if folds}:
                t.fold_call(some)
        self.asked = {}

    def read_together(self, folds):
        """These folds (factors, cut) are of one stored tensor. Those that sum over its last axes begin with one read.
        Returns the axes that are left, if there is such a read."""

        def start(factors, cut, k):
            """The tensor, and the weights on its last k axes if nothing else has these."""
            variables = factors[0][1]
            last = set(live(variables[-k:]))
            inside = [f for f in factors[1:] if last.intersection(f[1])]
            plain = not any(isinstance(leaf, Map) or leaf.sparse or leaf.reads for leaf, _ in factors[1:])
            if plain and last.isdisjoint(cut) and last.issuperset(variables_of(inside)) and size(last) >= 64:
                return Term(1, (factors[0], *inside)).renamed(dict(zip(variables, tensor.axes))).factors

        tensor = folds[0][0][0][0]
        folds = [(factors, cut) for factors, cut in folds if self.reuse(factors, cut) is factors]
        options = [
            (union(filter(None, (start(*fold, k) for fold in folds))), k) for k in range(len(tensor.axes) - 1, 0, -1)
        ]
        starts, k = max(options, key=lambda option: len(option[0]), default=((), 0))
        if starts and size(tensor.axes[-k:]) >= 2**23:  # Such weights aren't laid.
            starts, k = next((option for option in options if size(tensor.axes[-option[1] :]) <= 2**13), ((), 0))
        if len(starts) > 1:
            which, rest, last = Axis("which", len(starts), kept=True), live(tensor.axes[:-k]), live(tensor.axes[-k:])
            weights = self.new((which, *last), None, [])
            for i, factors in enumerate(starts):
                self.write(pick(weights, which, i), factors[1:])
            result = self.write(self.new((which, *rest), tensor.card, starts[0]), [starts[0][0], weights])
            self.folds.setdefault(tensor, {}).update(
                {(fs, rest): pick(result, which, i) for i, fs in enumerate(starts)}
            )
            return rest

    def add_together(self, folds):
        """These folds are of one stored tensor too. Those that keep its last axes, and differ only in public weights on the others, take one read."""
        tensor, groups = folds[0][0][0][0], {}
        for factors, cut in folds:
            axes, summed = tuple(v for v in cut if v in variables_of(factors)), tuple(
                v for v in live(factors[0][1]) if v not in cut
            )
            shared = tuple(f for f in factors if f[0].reads)
            plain = all(
                not (isinstance(leaf, Map) or leaf.sparse) and set(live(vs)) <= set(summed)
                for leaf, vs in factors[len(shared) :]
            )
            if (
                plain
                and summed
                and 1024 * local_size(summed) <= local_size(tensor.axes)
                and factors[0][1][-1] in cut
                and self.reuse(factors, cut) is factors
            ):
                groups.setdefault((shared, summed, axes), {})[factors] = None
        for (shared, summed, axes), some in groups.items():
            if len(some) > 1:
                which = Axis("which", len(some), kept=True)
                on, out = (union((v for v in vs[:1] if v.is_card), [which], vs) for vs in (summed, axes))
                weights = self.new(on, on[0] if on[0].is_card else None, [])
                for i, factors in enumerate(some):
                    self.write(pick(weights, which, i), self.reduce(factors[len(shared) :], summed))
                result = self.evaluate([Term(1, (*shared, weights))], out)
                self.folds.setdefault(tensor, {}).update(
                    {(factors, axes): pick(result, which, i) for i, factors in enumerate(some)}
                )

    def reuse(self, factors, cut):
        """The factors, with an earlier fold in place of some if there is one."""
        now = dict(factors)
        for (old, axes), (leaf, variables) in self.folds.get(factors[0][0], {}).items():
            if len(now) == len(factors) and len(dict(old)) == len(old) and now.keys() >= dict(old).keys():
                pairs = {pair for x, vs in old for pair in zip(vs, now[x])}
                names, rest = dict(pairs), tuple(f for f in factors if f[0] not in dict(old))
                gone = {names[v] for v in variables_of(old) if v not in axes}
                if len(pairs) == len(set(names.values())) and gone and gone.isdisjoint((*cut, *variables_of(rest))):
                    return ((leaf, tuple(names[v] for v in variables)), *rest)
        return factors

    def evaluate(self, terms, axes):
        """The sum of the terms, as one factor that is laid out on these axes."""
        axes, terms = live(axes), [t for term in terms for t in expanded(term, axes, fully=True)]
        if len(terms) == 1:
            return self.multiply(self.reduce(terms[0].factors, axes, terms[0].coef), axes)
        result = self.new(
            axes, next((v for v in axes[:1] if v.is_card), None), [f for t in terms for f in t.factors], terms
        )
        for i, (coef, factors) in enumerate(terms or [(0, ())]):
            self.write(result, self.reduce(factors, axes), coef, add=i > 0)
        return result

    def reduce(self, factors, keep, coef=1):
        """Factors on the variables in keep, whose product is coef x that of the given ones with all others summed."""
        factors = [self.unpacked(steering(f)) for f in factors] + [(Public((), coef), ())] * (
            (rational(coef) if self.p.is_late else coef) != 1
        )
        for target in [
            vs[len(x.source) :] for x, vs in factors if self.p.waiting and hasattr(x, "per_block")
        ]:  # One gather keeps its strides.
            if len(vectors := [f for f in factors if is_vector(f) and set(live(f[1])) & set(target)]) > 1:
                factors = [f for f in factors if f not in vectors] + [self.multiply(vectors, target)]
        for step in plan(factors, keep)[1]:
            gone = set(union(*step))
            inputs = [f for f in factors if gone.intersection(f[1]) and not is_vector(f)]
            for variables in step:
                vectors = [f for f in factors if is_vector(f) and set(variables).intersection(f[1])]
                joint = tuple(v for v in variables if v in variables_of(vectors))
                inputs += [self.multiply(vectors, joint)] if vectors and size(joint) <= 2**18 else vectors
            factors = [f for f in factors if not gone.intersection(f[1])]
            left = [v for v in variables_of(inputs) if v not in gone]
            ints = max((vs for leaf, vs in inputs if digits(leaf)), key=size, default=())
            rank = {v: i for i, v in enumerate((*left, *keep, *ints))} | {self.arrange(inputs)[0]: -1}
            factors.append(self.multiply(inputs, tuple(sorted(left, key=lambda v: (not v.is_card, rank[v])))))
        return factors

    def unpacked(self, factor):
        form, variables = factor
        if not isinstance(form, Form):
            return factor
        assert not form.varying, f"a fold reads a varying form of {form.table}"
        if form not in self.known and form.long:
            t = form.table
            bits = self.p.ints("bits", 1, **sizes(t.place + t.slots), **{"plane ": t.width}, **sizes(t.lanes))
            self.p.values(bits, t.planes or t.handle.planes, t.abreast * t.width, [1])
            out = self.p.sum(
                form.axes[1:], bits, self.p.const([form.coefs.get(i, 0) for i in range(t.width)], **{"plane ": t.width})
            )
            self.known[form] = Leaf(form.name, form.axes, form.reads, self.p.sum(out, scale=form.c0, add=True))
        elif form not in self.known:
            self.known[form] = self.values(form, self.p.ints("values", digits(form), **sizes(form.axes[1:])))
        return self.known[form], variables

    def values(self, form, out):
        t = form.table
        coefs = [form.coefs.get(i, 0) for i in range(t.width)]
        self.p.values(out, t.planes or t.handle.planes, t.abreast, coefs, form.c0, form.lazy or form.paired)
        leaf = Leaf(form.name, form.axes, form.reads, out)
        leaf.lazy = form.lazy
        return leaf

    def pair_of(self, leaf):
        if leaf.pair not in self.known:
            self.known[leaf.pair] = [
                self.values(
                    form,
                    self.p.companion(leaf.array, "int", f"factor{len(self.p.lines)}", digits(form), **leaf.array.axes),
                )
                for form in leaf.pair
            ]
        return self.known[leaf.pair]

    def new(self, axes, card, inputs, terms=None):
        """A field array on the axes, held along card (or shared). It is secret if one of the inputs is."""
        if self.p.nothing:
            axes = joined_axes(tuple(v.sized(int(v.size)) for v in axes), terms or [Term(1, tuple(inputs))])
        others = tuple(v for v in axes if v != card)
        axes = (card, *others) if card else others
        reads = frozenset().union(*(leaf.reads for leaf, _ in inputs))
        return Leaf("fold", axes, reads, self.p.field("fold", bool(card), **sizes(others))), axes

    def multiply(self, factors, axes):
        """The product of the factors on the axes, with other variables summed, in one instruction."""
        if len(factors) == 1 and live(factors[0][1]) == axes and not isinstance(factors[0][0], Map):
            if not factors[0][0].card or factors[0][1][0].is_card:  # Else the cards must share it first.
                return factors[0]
        key = tuple(sorted(factors, key=lambda f: (id(f[0]), f[1]))), axes, size(axes)
        if key not in self.known:
            card, decided, _ = self.arrange(factors)
            cards = [v for v in axes[:1] if v.is_card]
            if not card and size(axes) >= 2**14 and axes[0].is_card and axes[0] not in decided:
                card = axes[0]
            if card and cards and card not in axes:  # Each card gets the totals for its own share.
                partial = self.write(self.new((card, *union(cards[:1], axes)), card, factors), factors)
                self.known[key] = self.new(axes, cards[0], factors)
                self.p.spread(self.known[key][0].array, partial[0].array)
                self.known[key][0].made_of = partial[0].made_of
            else:
                self.known[key] = self.write(self.new(axes, cards[0] if card and cards else None, factors), factors)
        return self.known[key]

    def arrange(self, factors, card=None):
        bit = {v: 1 << i for i, v in enumerate(union(variables_of(factors), [card] if card else []))}
        card, decided, misfits = arrange(shapes_of(factors, bit), bit.get(card, 0))
        return next((v for v in bit if bit[v] == card), None), [v for v in bit if bit[v] & decided], misfits

    def write(self, result, factors, scale=1, add=False):
        if not result[0].reads:
            result[0].made_of += (Term(scale, tuple(factors)),)
        factors = [(part, variables) for leaf, variables in factors for part in self.pair_of(leaf) or [leaf]]
        if self.p.nothing:  # A fixed entry may lie past what is live.
            own = own_sizes([*factors, result])
            factors = [
                (
                    (f[0].as_vector(), f[1])
                    if isinstance(f[0], Map) and not f[0].source and any(is_roomy(own[v]) for v in f[1])
                    else f
                )
                for f in factors
            ]
        card, decided, misfits = self.arrange(factors, result[0].card)
        factors = [
            self.write(self.new(live(f[1]), None, [f]), [f]) if i in misfits else f for i, f in enumerate(factors)
        ]
        maps = [f for f in factors if isinstance(f[0], Map)]
        inputs = sorted((f for f in factors if f not in maps), key=lambda f: size(f[1]))
        loops = sizes(v for v in variables_of([*factors, result]) if v != card and v not in decided)
        out = self.view(result, card, maps)
        if self.p.nothing:
            own = own_sizes(factors)
            loops = {v: out.axes[v] if out.strides.get(v) else own.get(v, int(n)) for v, n in loops.items()}
        while len(inputs) > 6 - (self.p.is_late and scale != 1):
            inputs = inputs[2:] + [self.multiply(inputs[:2], variables_of(inputs[:2]))]
        if out.picks or decided:  # Some entries may not be reached.
            add = add or bool(self.p.zero(result[0].array))
        fields = [leaf for leaf, _ in inputs if not digits(leaf)]
        sparse = any(leaf.sparse for leaf in fields) and not any(leaf.reads for leaf in fields)
        views = [self.view(f, card, maps) for f in inputs]
        if card and card.size > 1 and not any(a.per_card for a in (out, *views)):
            raise ValueError(f"a sum over {card} would count one card")
        for v in own.keys() - loops.keys() if self.masked and not result[0].reads else ():
            held = [masks_of(own_sizes([f]).get(v)) & held_by(a.buffer) for a, f in zip(views, inputs)]
            on = switches([*loops.values(), *(a.buffer.n for a in views)])
            if any((m.unit or m) not in on for m in masks_of(own[v]).difference(*held)):
                raise ValueError(f"a sum would pass over the mask on {v}")
            wanted = {m.unit or m for m in masks_of(own[v])}
            self.p.trusted.update((a.buffer, m) for a in views for m in masks_of(a.buffer.n) if (m.unit or m) in wanted)
        for v, n in loops.items() if self.masked and not result[0].reads else ():
            if masks_of(own.get(v)).difference(masks_of(n), *(masks_of(a.axes.get(v)) for a in views)):
                raise ValueError(f"no loop meets the mask on {v}")
        self.p.sum(out.but(axes=loops), *views, scale=scale, add=add, sparse=sparse)
        share = prod(loops.values()) / result[0].array.size
        result[0].sparse = not result[0].reads and (share < 1 / 8 or sparse and share < 4)
        return result

    def view(self, factor, card, maps=()):
        """The factor's array on the variables of the loops, with a list for those that the maps decide."""
        leaf, variables = factor
        if not size(variables):
            raise ValueError(f"{leaf} has an empty axis")
        if leaf.card and variables[0] != card and variables[0].size > 1:
            raise ValueError(f"the cards hold {leaf} along {variables[0]}, not {card}")
        array, names = leaf.load(self.p), dict(zip(leaf.axes, variables))
        if self.p.nothing and any(v == card and masks_of(a.size) for a, v in names.items()):
            raise ValueError(f"{leaf} has a mask along the cards")
        if array.picks or maps and min(array.strides.values(), default=0) < 0:
            raise ValueError(f"{leaf} isn't laid out plainly")
        strides = {names[a]: array.strides[a] for a in array.axes if live([names[a]])}
        offset, card_stride = array.offset, array.card + strides.pop(card, 0)
        pieces, own_name, by_room = (
            [],
            {v: a for a, v in names.items()},
            False,
        )  # (map, div, mod, mul), as for the instruction "index"
        for link in maps:
            div, follows = 1, None  # The stride with which a variable would continue the last piece.
            for v, a in reversed([*zip(link[1][len(link[0].source) :], link[0].target)]):
                mul, n = strides.pop(v, 0), (
                    a.size if link[0].data is None else int(a.size)
                )  # The planner's lists count by rooms.
                if not link[0].source:
                    offset += mul * (int(link[0].data) // div % int(v.size))
                elif (
                    mul
                    and mul == follows
                    and is_roomy(mul) == is_roomy(follows)
                    and not (by_room and masks_of(mul) != masks_of(follows))
                ):
                    pieces[-1][2] *= n
                elif mul:
                    pieces.append([link, div, n, mul])
                by_room = (
                    link[0].data is None and not is_roomy(n) and bool(masks_of(array.axes.get(own_name.get(v), 0)))
                )  # The list counts spare entries too.
                div, follows = div * n, mul * n if live([v]) else follows
        own = {names[a]: array.axes[a] for a in array.axes}
        if not pieces:
            return Array(array.buffer, {v: own[v] for v in strides}, strides, offset, card_stride)
        unit = common(*(mul for *_, mul in pieces))
        lists = [(self.view(link, card, maps), div, mod, mul // unit) for link, div, mod, mul in pieces]
        picks = lists[0][0]
        if len(pieces) > 1 or pieces[0][2] < size(pieces[0][0][0].target):
            key = told_apart(
                [
                    (a.view(a.axes), a.axes, div, mod, int(mul), is_roomy(whole) and whole)
                    for (a, div, mod, mul), (*_, whole) in zip(lists, pieces)
                ]
            )
            if key not in self.known:
                self.known[key] = self.p.index(union(*(a.axes for a, *_ in lists)), terms=lists)
            picks = self.known[key]
        strides = dict.fromkeys(picks.axes, 0) | strides
        return Array(
            array.buffer,
            {v: meet(picks.axes.get(v, own.get(v)), own.get(v, picks.axes.get(v))) for v in strides},
            strides,
            offset,
            card_stride,
            picks,
            unit,
        )
