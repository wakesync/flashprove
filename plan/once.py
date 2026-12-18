# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof that the weights have their format (spec/PROTOCOL.md, section 13). It has no tables and no ticks.

once = Once(F)
...                      # fetch some weights, and state their facts by these methods or by F.rule
once.prove()
F.finish(path)
"""

from collections import defaultdict
from functools import cache, partial
from numbers import Integral
from types import SimpleNamespace

from plan.commitments import PlainWords, Sheet
from plan.cuts import below, classes
from plan.equation import Summand
from plan.function import new_array
from plan.limbs import limbs as limbs_of
from plan.order import leaves
from plan.program import LIMBS, PRIME, ceil_div, log2
from plan.tenants import join_vacancies  # hybrid
from plan.tensors import Axis, Weight, size
from plan.tie import Tie

LIMB = 7  # bits
DEEPEST, SMALL = 12, 2**15  # a tensor's own tree ends after so many levels, or at so many nodes
AT_ONCE = 1_600_000_000  # elements in one sum-check, unless one tensor has more
LARGEST = 2_200_000_000  # entries of a tree on a card


def limbs_for(most):
    return ceil_div(max(most.bit_length(), 1), LIMB)


class Advice(dict):
    """Tensors that are read like weights, but committed in the proof."""

    __hash__, __eq__, name = object.__hash__, object.__eq__, "advice"

    def __init__(self):
        self.handle = SimpleNamespace(keep="advice", claims=[], parts=[])

    def __repr__(self):
        return "advice"


def limb_weights(points):
    """In a set of bf16 numbers, four more coins follow each point."""
    return points.but(
        axes=points.axes | {"limb": LIMBS}, strides=points.strides | {"limb": 1}, offset=points.offset + 1
    )


@cache
def bf16_words(least, most, unit):
    values = (sum(x << 64 * i for i, x in enumerate(limbs_of(word))) for word in range(2**16))
    return frozenset(
        word for word, x in enumerate(values) if least << 133 <= x <= most << 133 and x % 2 ** (133 - unit) == 0
    )


class Set:
    """Values, and how often each occurs on a card."""

    def __init__(self, p, values):
        self.values, self.size = sorted(values, key=lambda x: x % PRIME), min(PRIME - 1, max(map(abs, values)))
        if not all(isinstance(x, Integral) for x in values) or self.size > PRIME // 2:
            raise ValueError("a set has whole numbers under half the prime")
        assert len({x % PRIME for x in values}) == len(values), "two values are one element"
        self.listed, self.counts = p.const(self.values, value=len(values)), p.zero(
            p.field("counts", True, value=len(values))
        )

    def draw(self, e):
        """Two points, and the factors of what is taken from them."""
        return e.coins(point=2), [self.listed]


class Numbers(Set):
    """Its values are the words of bf16 numbers, which stand for their limbs."""

    def draw(self, e):
        points = e.coins(point=2, coin=1 + LIMBS).at(coin=0)
        return points, [
            limb_weights(points),
            e.p.const([x for word in self.values for x in limbs_of(word)], **self.listed.axes, limb=LIMBS),
        ]


class Tree:
    """Products of (point - entry) over runs of 2^depth entries of a row. The equation has the term weights x these."""

    def __init__(self, array, points, depth, weights=(), first=0):
        self.array, self.points, self.depth, self.weights, self.first = (
            array,
            points,
            depth,
            weights,
            first,
        )  # the number of its first row

    def axes(self):
        return {"row": self.array.axes["row"], "col": self.array.axes["col"] >> self.depth}

    def apart(self):
        """A large tree is taken one point at a time, and a larger one also by halves of its rows."""
        if self.array.size > LARGEST:
            n = self.array.axes["row"] // 2
            halves = [
                Tree(
                    self.array.slice("row", i, m),
                    self.points,
                    self.depth,
                    [x.slice("row", i, m) if "row" in x.axes else x for x in self.weights],
                    self.first + i,
                )
                for i, m in ((0, n), (n, self.array.axes["row"] - n))
            ]
            return [tree for half in halves for tree in half.apart()]
        if self.points.size * self.array.size <= 1.5 * AT_ONCE:
            return [self]
        on_point, *others = self.weights
        return [
            Tree(
                self.array,
                self.points.slice("point", i, 1),
                self.depth,
                [on_point.slice("point", i, 1), *others],
                self.first,
            )
            for i in range(2)
        ]

    def nodes(self, p, out=None):
        out = out or p.field("products", True, **self.points.axes, **self.axes())
        for i in range(self.points.size):
            p.emit(
                "products",
                {
                    "out": out.at(point=i).spot(),
                    "in": self.array.spot(),
                    "n": self.array.size >> self.depth,
                    "run": 2**self.depth,
                    "x": self.points.at(point=i).spot(),
                },
                [self.array, self.points],
                [out],
                can="p",
            )
        return out

    top = nodes

    def take(self, e, weights):
        self.weights = weights

    def on_rows(self, p, s):
        return s.eq("row")

    def claim(self, p, e):
        on_point, on_row, on_col = self.weights
        e.constant(on_point, self.points, p.sum("", on_row), p.sum("", on_col))
        if self.array.buffer.exact:
            on_point, on_card = self.last
            return (
                p.sum("row", on_card, on_row, scale=-1),
                on_col,
                None,
                p.sum("limb", on_point, limb_weights(self.points)),
            )
        return p.sum("row", p.sum("", on_point), on_row, scale=-1), on_col


def on_part(a, b, part):
    return [a.rename(row="point"), part.at(point=0).but(buffer=b.buffer)]


class Horner:
    """The counts' side with one product for each bit, so that the verifier raises no value to a power (spec/PROTOCOL.md, section 13)."""

    def __init__(self, e, sheet, sets, width):
        self.e, self.runs, p, n = e, {}, e.p, 0
        for own in sets:
            self.runs[own], n = ("value", n, own.listed.size), n + own.listed.size
        self.bits = p.zero(sheet.add(bit=width, value=2 ** log2(max(n, 2))))
        for own, run in self.runs.items():
            p.copy(self.bits.slice(*run), p.binary(p.field("bits", True, **own.counts.axes, bit=width), own.counts, 0))

    def join(self, left, points, values, descend, note):
        """Joins that the products of left are those of the counts. Returns the weights on left."""
        e, p, bits, (width, n) = self.e, self.e.p, self.bits, self.bits.axes.values()
        loss = p.zero(p.field("losses", point=2, value=n))  # A bit gives the factor 1 - bit x loss.
        for own, run in self.runs.items():
            p.sum(p.sum(p.sum(loss.slice(*run)), *values[own], add=True), points[own], scale=-1, add=True)
        right = Tree(p.sum("point bit value", bits, loss).reshape(row=2 * width, col=n), p.const([1], point=1), log2(n))
        T, R = right.nodes(p).reshape(point=2, bit=width), p.sum(
            (sheet := Sheet(p, "powers")).add(point=2, bit=width + 1)
        )
        for k in reversed(range(width)):
            p.copy(R.at(bit=k), p.sum("point", R.at(bit=k + 1), R.at(bit=k + 1), T.at(bit=k)))
        if not e.pool:
            e.add_pool(sheet)
        e.commit_sheet(sheet)

        first, steps, last = e.coins(each=True, point=2), e.coins(each=True, **T.axes), e.coins(each=True, point=2)
        on_bits = e.eq_coins(value=n), e.coins(each=True, bit=width)
        e.term(bits, *on_bits, power=2)
        e.term(bits, *on_bits, scale=-1)
        e.constant(first)
        for words, coins in (R.at(bit=width), first), (R.slice("bit", 0, width), steps), (R.at(bit=0), last):
            e.term(words, coins, scale=-1)
        s = Summand([steps], [before := R.slice("bit", 1, width), before, T])
        left = Tree(left.rename(point="row"), p.const([0], point=1), log2(left.axes["col"]), [last.rename(point="row")])
        note(
            bits={own: bits.slice(*run) for own, run in self.runs.items()},
            coins=left.weights[0],
            sides=[left, right],
            horner=(bits, R, first, steps, on_bits, s),
        )
        e.sumcheck([s])
        at = s.eq_card, s.eq("point"), s.eq("bit")
        e.term(before, s.coefs[0], *at)
        right.weights = [p.sum("point bit", s.coefs[1], *at).reshape(row=2 * width)]
        on_left, (a, b) = descend([left, right])
        for i in range(2):
            e.term(bits, a.reshape(**T.axes).at(point=i), p.sum("value", b.rename(col="value"), loss.at(point=i)))
        return on_left


class Once:
    digits = 1  # of all advice
    shut = False
    apart = False  # whether each card has its own advice, also where they could share it

    def __init__(self, F):
        if F.once:
            raise ValueError("a function has one list of facts")
        self.F, self.p, self.e, F.once = F, F.program, F.engine, self
        self.advice = Advice()
        self.sets = {}
        self.members = defaultdict(dict)  # commitment -> {tensor: its set}
        self.stores = defaultdict(list)  # commitment -> the steps that store tensors made from it
        self.remade = {}  # bf16 weights that rules read -> that step
        self.sizes = {}  # tensor -> the size that is proved
        self.zero_unless = defaultdict(
            list
        )  # commitment -> (tensor, bits, the number of one, a value at which the tensor is 0)

    # Facts

    def still_open(self):
        if self.shut:
            raise ValueError("a fact came after the proof")

    def member(self, w, values, name=None):
        """Every entry of these weights is one of the values. Returns their set; those with other names are counted apart."""
        self.still_open()
        if w in self.members.get(w.commitment, ()):
            raise ValueError(f"{w} has a set already")
        if (values, name := (name, w.file.buffer.exact)) not in self.sets:
            self.sets[values, name] = (Numbers if w.file.buffer.exact else Set)(self.p, values)
        array, own = self.held(w), self.sets[values, name]
        self.p.emit(
            "count",
            {
                "out": own.counts.spot(),
                "in": array.spot(),
                "n": array.size,
                "values": own.listed.spot(),
                "m": len(own.values),
            },
            [array, own.listed],
            [own.counts],
            can="p",
        )
        self.members[w.commitment][w], self.sizes[w] = own, own.size
        return own

    def bf16(self, w, least=1 - 2**128, most=2**128 - 1, unit=None):
        """The limbs of each entry are those of a number in this range, a multiple of 2^-unit. Given a unit, rules may read that multiple."""

        def make():
            w.array = new_array(p, "field", w.name, w.axes)
            points = p.const([0, *(-x for x in w.on_limb)], point=1, coin=1 + LIMBS).at(coin=0)
            Tree(w.file, points, 0).nodes(p, w.array.repeat(point=1))

        read, unit = unit is not None, 133 if unit is None else unit
        self.member(w, bf16_words(least, most, unit), "bf16")
        p, self.sizes[w] = self.p, max(-least, most) << unit
        if read:
            w.on_limb = [pow(2, 64 * i + unit - 133, PRIME) for i in range(LIMBS)]
            self.stores[w.commitment].append(make)
            self.remade[w] = make
            make()
        return w

    def within(self, a, least, most, room=0):
        if isinstance(a, Weight):
            if a.file.buffer.exact:
                raise ValueError(f"{a} has bf16 numbers")
            self.sizes[a] = max(-least, most)
            if (
                most - least < 2**16
                and a not in self.members[a.commitment]
                and self.can_list(a, range(least, most + 1))
            ):
                return self.member(a, range(least, most + 1))
        self.room(a - least, max(most - least, room))
        self.room(most - a, max(most - least, room))

    def can_list(self, w, values):
        return True

    def room(self, a, most):
        """No entry of the tensor is negative. Honest ones are at most so large. Returns the most that passes."""
        assert most >= 0
        self.F.rule(a - self.size(a, most))
        return 2 ** (LIMB * limbs_for(most)) - 1

    def size(self, a, most):
        """Advice that an honest prover sets to the sizes of the tensor's entries. The caller's rule must say so."""
        return self.number(self.values(a), self.ordered(a), most)

    def number(self, array, axes, most):
        return self.spelled(self.limbs(array, axes, limbs_for(most), LIMB), LIMB)

    def stored(self, w, a, axes, digits, call, args):
        """A tensor that this call makes from the weights w, whenever it is needed."""

        def make():
            x.array = new_array(self.p, "int", x.name, x.axes, digits)
            self.F.call(call, args, {"in": w}, {"out": x})

        x = self.F.stored(f"{w.name}/{call}", a, axes, digits)
        self.stores[w.commitment].append(make)
        make()
        return x

    # Advice

    def ordered(self, a):
        return tuple(sorted(a.axes, key=lambda axis: not axis.is_card))

    def values(self, a):
        return self.F.terms.evaluate(a, self.ordered(a), True, True)

    def limbs(self, array, axes, count, width):
        """Like weights, advice without a card axis lies whole on every card, and each commits a share of its rows."""
        limb, cards = Axis(f"limb{count}", count, kept=True), self.p.cards
        card = [a for a in axes[:1] if a.is_card] or [self.F.card] * bool(count * size(axes) % cards or self.apart)
        on = (*card, limb, *(a for a in axes if not a.is_card))
        k = next(k for k in range(1, len(on) + 1) if size(on[:k]) % cards == 0 and size(on[k:]) <= 2**13)
        w = Weight(
            f"advice{len(self.advice)}",
            self.advice,
            len(self.advice),
            on[:k],
            on[k:],
            new_array(self.p, "int", "limbs", on, 1),
        )
        self.p.emit(
            "limbs",
            {"out": w.array.buffer.name, "in": array.spot(), "n": array.size, "width": width},
            [array],
            [w.array],
            can="p",
        )
        self.advice[w.name], w.limb, w.file = w, limb, w.array
        self.member(w, range(2**width))
        return w

    def spelled(self, limbs, width):
        return (self.F.public(limbs.limb, [1 << width * i for i in range(limbs.limb.size)]) * limbs).sum(limbs.limb)

    def held(self, w):
        """The rows that a card commits."""
        array = w.file.reshape(row=w.file.size // size(w.columns), col=size(w.columns))
        return array if array.per_card else array.share("row", self.p.cards)

    def entries(self):
        return sum(self.held(w).size for members in self.members.values() for w in members)

    def commit_advice(self):
        p, arrays = self.p, [self.held(w) for w in self.advice.values()]
        self.words = [PlainWords(*array.axes.values()) for array in arrays]
        code = self.e.cut_words(self.words)
        part = p.ints("advice", self.digits, row=self.words[0].rows, col=sum(x.run * x.width for x in self.words))
        for x, array in zip(self.words, arrays):
            x.array = p.zero(p.ints("advice", self.digits, row=x.rows, place=x.run, word=x.width))
            p.copy(x.array.reshape(i=x.array.size).slice("i", 0, array.size), array.reshape(i=array.size))
            p.copy(part.slice("col", x.first, x.run * x.width), x.array.reshape(row=x.rows, col=x.run * x.width))
        self.e.packed.append(self.e.commit("advice", [part], code))
        p.note("words", self.e.packed[-1]).words = self.words
        p.note("advice", self)

    # The proof

    def prove(self):
        F, p, e = self.F, self.p, self.e
        if loose := [
            w
            for c in F.commitments
            for w in c.values()
            if (w not in self.sizes if w.file.buffer.exact else self.sizes.get(w, PRIME) > F.weight_size(w))
        ]:
            raise ValueError(f"the sizes of {loose} aren't proved")
        if any(self.members.get(c) for c in F.closed):
            raise ValueError("weights with a set have closed")
        assert all(
            {*self.members[c][w].values} <= bf16_words(0, 1, 0)
            for c in F.commitments
            for w in c.values()
            if w.name.endswith(F.bit_weights)
        ), "a bit may be another number"
        F.weight_size = self.sizes.get
        F.terms.folder.forget()
        with p.tag("sets"):
            self.shut = True
            self.commit_advice()
            self.join_sets()
        Tie(e, e.all_makers(F.makers()))

        own = {c.handle: c for c in F.commitments if c not in F.closed}
        for handle in sorted(
            (c for c in e.given.values() if c.stack != "index"), key=lambda c: -c.code.length
        ):  # Rules on large weights may read small ones.
            with p.tag(handle.keep):
                if handle in own:
                    own[handle].fetch_again()
                    self.close(own[handle])
                    e.open_weights(handle)
                e.open_due_weights()
                e.flush(words_only=True)
        assert not any(self.zero_unless.values())
        with p.tag("advice"):
            self.close(self.advice)
            for part, a, b in self.advice.handle.claims:
                p.copy(
                    e.word_term(self.words[part], p.const(1), b.rename(col="word"), each=True), a.rename(row="place")
                )
            for words in self.words:
                words.done = True

    def join_sets(self):
        """Joins that the product over all entries is that over the counts, and moves it down to the tensors' own trees."""
        p, e, sheet, width = self.p, self.e, Sheet(self.p, "counts"), self.entries().bit_length()
        horner = e.settings.thin and Horner(e, sheet, self.sets.values(), width)
        bits = (
            horner.runs
            if horner
            else {own: p.binary(sheet.add(**own.counts.axes, bit=width), own.counts, 0) for own in self.sets.values()}
        )
        if not (horner or e.pool):
            e.add_pool(sheet)
        e.commit_sheet(sheet)
        points, values = (dict(zip(bits, x)) for x in zip(*(own.draw(e) for own in bits)))
        e.risk("sets", (sum(len(own.values) for own in bits) * 2**width / PRIME) ** 2)

        self.trees = {}
        for w, own in (pair for members in self.members.values() for pair in members.items()):
            tree = self.trees[w] = self.tree(w, own, points)
            while (
                tree.depth < DEEPEST
                and tree.axes()["col"] % 2 == 0
                and tree.array.size >> tree.depth > SMALL * (own is not None or tree.depth > 0)
            ):
                tree.depth += 1
        left, tops, unused = self.side_by_side({w: tree.axes() for w, tree in self.trees.items()})
        if unused.size:
            p.sum(unused)
        for commitment, members in self.members.items():
            if commitment is not self.advice:
                commitment.fetch_again()
            for w in members:
                self.trees[w].array = self.held(w)
                rows, columns = map(int, self.trees[w].axes().values())
                if (
                    horner and columns & columns - 1 and rows > columns
                ):  # A tape can't cheaply divide a long index by an odd number.
                    tops[w] = p.copy(
                        tops[w].but(strides=tops[w].strides | {"row": 1, "col": rows}), self.trees[w].nodes(p)
                    )
                else:
                    self.trees[w].top(p, tops[w])
        note = partial(
            p.note,
            "sets",
            self,
            points=points,
            depths={w: self.trees[w].depth for w in tops},
            turned=[w for w, x in tops.items() if x.strides["col"] > 1],
        )
        if horner:
            return self.take_tops(horner.join(left, points, values, self.descend, note), tops, unused)

        # A count's bit k gives the factor 1 - bit x loss, with loss = 1 - (point - value)^(2^k).
        right, factors, _ = self.side_by_side({own: {"bit": width} | x.axes for own, x in bits.items()})
        losses = {own: p.sum(p.field("losses", **x.axes)) for own, x in factors.items()}
        for own, loss in losses.items():
            power = p.sum(
                p.copy("point value", points[own].repeat(**own.listed.axes)), *values[own], scale=-1, add=True
            )
            for k in range(width):
                p.sum(loss.at(bit=k), power, scale=-1, add=True)
                power = p.sum("point value", power, power)
            p.sum(factors[own], bits[own], loss)

        p.work(e.settings.work)  # What the next coins weigh reads the points.
        e.count_round(e.settings.work)
        coins = e.coins(each=True, row=2)
        sides = [
            Tree(
                x.rename(point="row"), p.const([point], point=1), log2(x.axes["col"]), [p.sum("row", coins, scale=sign)]
            )
            for x, point, sign in [(left, 0, 1), (right, 1, -1)]
        ]
        note(bits=bits, coins=coins, sides=sides)
        on_left, on_right = self.descend(sides)
        self.take_tops(on_left, tops, unused)
        for own, x in bits.items():
            e.term(x, *on_part(*on_right, factors[own]), losses[own])
            on_value, on_bit = e.coins(**own.counts.axes), e.coins(each=True, bit=width)
            p.note("count", own, on_value=on_value, on_bit=on_bit)
            e.term(x, on_value, on_bit, power=2)
            e.term(x, on_value, on_bit, scale=-1)

    def take_tops(self, weights, tops, unused):
        self.p.note("tops", self)
        if unused.size:
            self.e.constant(*on_part(*weights, unused))
        for w, tree in self.trees.items():
            tree.take(self.e, on_part(*weights, tops[w]))

    def side_by_side(self, shapes):
        """Zeros on (point, col), a power of two long. Returns them, a view for each of the shapes, and the rest."""
        p, first, views = self.p, 0, {}
        lengths = {key: int(a * b) for key, (a, b) in ((key, axes.values()) for key, axes in shapes.items())}
        array = p.zero(p.field("factors", True, point=2, col=2 ** log2(max(2, sum(lengths.values())))))
        for key, axes in shapes.items():
            views[key], first = array.slice("col", first, lengths[key]).split("col", **axes), first + lengths[key]
        return array, views, array.slice("col", first, array.axes["col"] - first)

    def descend(self, trees):
        """Takes the trees' terms. Returns (a, b) for each; the caller then holds a x b x its array.
        For limbs, their weights follow as in claim_rows."""
        p, e = self.p, self.e
        for depth in range(max((max(tree.depth, 1) for tree in trees), default=0), 0, -1):
            due = sorted((tree for tree in trees if max(tree.depth, 1) == depth), key=lambda tree: -tree.array.size)
            while due:
                summands, room = {}, AT_ONCE
                for tree in due:
                    if (needed := tree.points.size * tree.array.size >> depth - 1) <= room or not summands:
                        halves, tree.depth, room = 1 + bool(tree.depth), depth - 1, room - needed
                        nodes = tree.nodes(p).split("col", col=tree.axes()["col"] // halves, half=halves)
                        summands[tree] = Summand(tree.weights, [nodes.at(half=i) for i in range(halves)])
                e.sumcheck(list(p.note("level", summands, depth=depth - 1).values()))
                for tree, s in summands.items():
                    on_col = p.sum(
                        "col half", s.eq("col"), s.coefs[0].but(axes={"half": len(s.coefs)}, strides={"half": 1})
                    )
                    tree.last = s.eq("point"), s.eq_card
                    tree.weights = [p.sum("point", *tree.last), tree.on_rows(p, s), on_col.reshape(col=on_col.size)]
                due = [tree for tree in due if tree not in summands]
        return [tree.claim(p, e) for tree in trees]

    def tree(self, w, own, points):
        return Tree(self.held(w), points[own], 0)

    def hand_over(self, commitment, w, tree, claim):
        on_row, *claim = claim
        if hasattr(tree, "first") and (rows := self.held(w).axes["row"]) > on_row.size:
            part, on_row = on_row, self.p.zero(self.p.field("on rows", on_row.per_card, row=rows))
            self.p.copy(on_row.slice("row", tree.first, part.size), part)
        self.e.claim_rows(commitment.handle, w.part, on_row, *claim)

    def close(self, commitment):
        """Brings all terms that read a commitment down to claims on it."""
        F, members = self.F, self.members[commitment]
        with self.p.tag("rules"):
            for make in self.stores[commitment]:
                make()
            due = [a for a, _ in F.take_rules({commitment})]
            reached = {x for y in leaves(term for a in due for term in a.terms) for x in (y, *below(y))}
            for w, make in self.remade.items():
                if w in reached and w.commitment is not commitment:
                    make()
            F.terms.settle([], [commitment], self.p.note("rules", due), [])
            for own in classes(self.zero_unless.pop(commitment, []), lambda vacancy: vacancy[1].name):  # hybrid
                join_vacancies(self.e, self.held, own)  # hybrid
        with self.p.tag("sets"):
            for w in members:
                self.trees[w].array = self.held(w)
            trees = {tree: w for w in members for tree in self.trees[w].apart()}
            for (tree, w), claim in zip(trees.items(), self.descend(self.p.note("members", trees))):
                self.hand_over(commitment, w, tree, claim)
            self.p.note("descended", trees)
        F.closed.add(commitment)
