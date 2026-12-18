# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes programs for the machine of spec/MACHINE.md.

    p = Program("example", cards=2)
    x = p.random(each=True, row=3, col=5)
    p.work(10)
    y = p.sum("row", x, p.coins(col=5), each=False)   # over the columns and the cards
    p.send(y)
    p.write("example.jsonl")

Axes match by name. Nobody says who runs a line: write() gives each side the lines
that it needs and drops the others.
"""

import json
from itertools import accumulate, combinations, count
from collections import Counter
from contextlib import contextmanager
from fractions import Fraction
from hashlib import blake2b
from math import prod
from numbers import Integral
from pathlib import Path

import numpy as np

from plan import rooms, slopes
from plan.remake import with_recipes
from plan.extra import extra
from plan.named import plan_of
from plan.rationals import POWERS, PRIME, pieces, rational, residue
from plan.early_rows import fetch_sooner, start_sooner
from plan.words import Words

LATE = (
    "sum",
    "clear",
    "at",
    "eq",
    "spread",
    "spell",
    "coins",
    "sumcheck",
    "call",
)  # the lines that can work modulo a drawn prime
WOVEN_BLOCK = 2**22  # positions that a card encodes at a time; woven codes have many rows
TRIES = 8  # of a check matrix


def log2(n):
    """The number of bits that count to n."""
    return (n - 1).bit_length()


def ceil_div(n, k):
    return -(-n // k)


def round_up(n, k):
    if rooms.is_roomy(n) and n.parts and (n // k).parts is not None:
        return n
    return ceil_div(n, k) * k


def number(x):
    assert not rooms.is_roomy(x), "a number depends on a live size"
    if x % 1:
        raise ValueError(f"{x} is no whole number")
    x = int(x)
    return x if abs(x) < 2**53 else str(x)


def named_label(name):
    """The same at setup and in every proof."""
    return 2**52 + int.from_bytes(blake2b(name.removeprefix("master/").encode()).digest()[:6], "little")


EXACT, LIMBS = [133], 4  # a bf16 buffer's mark, and the limbs of its numbers (spec/MACHINE.md, section 14)


class Buffer:
    shut = set()  # those that public tensors lie in

    def __init__(self, name, kind, n=None, each=False, digits=None, bf16=None):
        self.name, self.kind, self.n, self.each, self.digits, self.bf16 = name, kind, n, each, digits, bf16

    def buffers(self):
        return [self]

    @property
    def exact(self):
        return self.bf16 == EXACT

    def declaration(self):
        return {"op": "buf", **{k: v for k, v in vars(self).items() if v is not None}}


def row_major(axes):
    strides, stride = {}, 1
    for axis in reversed(axes):
        strides[axis] = stride
        stride *= axes[axis]
    return strides


class Array:
    """Entries of a buffer, on named axes. Its methods make views and write no line."""

    def __init__(self, buffer, axes, strides=None, offset=0, card=0, picks=None, pick_stride=0):
        self.buffer = buffer
        self.axes = axes  # name -> size, slowest first
        self.strides = row_major(axes) if strides is None else strides
        self.offset = offset
        self.card = card  # the card's stride
        self.picks, self.pick_stride = picks, pick_stride  # a list, see take()
        if type(getattr(buffer, "n", None)) is int:  # Then it is laid out by rooms.
            self.strides, self.offset, self.card = {a: int(s) for a, s in self.strides.items()}, int(offset), int(card)
            self.pick_stride = int(pick_stride)

    def __repr__(self):
        return f"{self.buffer.name}{self.axes}"

    def but(self, **changes):
        return Array(**{**vars(self), **changes})

    @property
    def size(self):
        return prod(self.axes.values())

    @property
    def per_card(self):
        """Whether it depends on the card."""
        return bool(self.buffer.each or self.card or (self.picks and self.picks.per_card))

    @property
    def is_run(self):
        """Whether its entries follow one another."""
        run = row_major(self.axes)
        return not self.picks and all(n == 1 or self.strides[a] == run[a] for a, n in self.axes.items())

    def by_live(self, n):
        """What counts in a buffer that only the model's program lays out."""
        return rooms.alive(n) if isinstance(self.buffer.n, rooms.Size) else n

    def substitute(self, axis, start=0, card=0, /, **steps):
        """Puts axis = start + card x (the card) + the sum of step x name, for name=(size, step)."""
        if axis not in self.axes:
            return self
        stride = self.strides[axis]
        axes, strides = {}, {}
        for old, size in self.axes.items():
            new = steps.items() if old == axis else [(old, (size, 1))]
            for name, (n, step) in new:
                assert axes.setdefault(name, n) == n, f"two sizes for {name}"
                strides[name] = strides.get(name, 0) + step * self.strides[old]
        picks = self.picks and self.picks.substitute(axis, start, card, **steps)
        return Array(
            self.buffer, axes, strides, self.offset + start * stride, self.card + card * stride, picks, self.pick_stride
        )

    def at(self, /, **index):
        for axis, i in index.items():
            assert 0 <= i < self.axes[axis], f"{self} has no {axis} {i}"
            self = self.substitute(axis, i)
        return self

    def slice(self, axis, start, n):
        assert 0 <= start and start + n <= self.axes[axis], f"{self} has no {axis} {start}+{n}"
        return self.substitute(axis, start, **{axis: (n, 1)})

    def split(self, axis, /, **sizes):
        """Cuts the start of an axis into several, slowest first."""
        assert prod(sizes.values()) <= self.axes[axis] or self.by_live(prod(sizes.values())) <= rooms.alive(
            self.axes[axis]
        ), f"{self} is too short for {sizes}"
        steps = row_major(sizes)
        return self.substitute(axis, **{name: (n, steps[name]) for name, n in sizes.items()})

    def by_card(self, axis):
        """Gives index k of the axis to card k."""
        assert axis in self.axes
        return self.substitute(axis, 0, 1)

    def share(self, axis, cards):
        """Gives each card an equal run of the axis."""
        n, rest = divmod(self.axes[axis], cards)
        assert rest == 0, f"{axis} of {self} doesn't divide among the cards"
        return self.substitute(axis, 0, n, **{axis: (n, 1)})

    def rename(self, /, **names):
        axes = {names.get(a, a): n for a, n in self.axes.items()}
        assert len(axes) == len(self.axes), f"{names} would join two axes of {self}"
        return self.but(
            axes=axes,
            strides={names.get(a, a): s for a, s in self.strides.items()},
            picks=self.picks and self.picks.rename(**names),
        )

    def repeat(self, /, **sizes):
        """Adds axes along which it is constant."""
        assert not sizes.keys() & self.axes.keys()
        return self.but(axes=sizes | self.axes, strides=dict.fromkeys(sizes, 0) | self.strides)

    def reshape(self, /, **sizes):
        assert self.is_run and (
            prod(sizes.values()) == self.size or self.by_live(prod(sizes.values())) == rooms.alive(self.size)
        ), f"{self} can't become {sizes}"
        return Array(self.buffer, sizes, None, self.offset, self.card)

    def take(self, axis, picks):
        """Indexes an axis by the entries of a list, whose axes take its place."""
        assert not self.picks, "a view has one list"
        out = self.substitute(axis, **{name: (n, 0) for name, n in picks.axes.items()})
        return out.but(picks=picks, pick_stride=self.strides[axis])

    def buffers(self):
        return [self.buffer] + (self.picks.buffers() if self.picks else [])

    def start(self):
        return {"b": self.buffer.name, **{k: v for k, v in (("o", self.offset), ("c", self.card)) if v}}

    def spot(self):
        assert self.is_run, f"{self} isn't a run of entries"
        return self.start()

    def view(self, dims):
        view = self.start() | {"s": [self.strides.get(d, 0) for d in dims]}
        return view | {"l": self.picks.view(dims), "ls": self.pick_stride} if self.picks else view

    def part(self):
        """As rows of a commitment."""
        assert self.axes.keys() == {"row", "col"} and self.strides["col"] == 1 and not self.picks
        return self.start() | {"rows": self.axes["row"], "len": self.axes["col"], "stride": self.strides["row"]}


def cut_place(S, narrow):
    """At most so many narrow cuts follow the wide one. Each counts as three words more."""
    ways = (x for n in range(narrow + 1) for x in combinations(range(6, 0, -1), n) if sum(2**u for u in x) >= S % 64)
    if (widths := min(ways, key=lambda x: sum(2**u + 3 for u in x), default=(6,))) == (6,):
        return [(0, S, 6)]
    ends = [*accumulate((2**u for u in widths), initial=S - S % 64)]
    return [(first, min(end, S), u) for first, end, u in zip([0, *ends], ends, (6, *widths)) if end > first]


def lay_slices(tails, pieces, bits, narrow=False):
    """A piece is (buffer, A, J2, R). Returns its cuts, the stream's end and the largest block, in columns. A cut is (piece, first word of
    the long place, end, bits of a slice's width, the first word of its blocks of each size)."""
    cuts = []
    for piece in pieces:
        S = piece[2] * piece[3] // 2
        cuts += [(piece, *cut, [0] * (bits + 1)) for cut in cut_place(S, narrow)]
    count = (
        lambda piece, A, J2, R, first, end, u, i: piece.n
        * (4 if piece.kind == "g127" else 1)
        // (A * J2 * R)
        * ceil_div(end - first, 2**u)
        * (A >> i if i == bits else int(A >> i) & 1)
    )
    blocks = sorted(
        ((i + cut[3], k, i) for k, cut in enumerate(cuts) for i in range(bits + 1) if count(*cut[0], *cut[1:4], i)),
        key=lambda x: -x[0],
    )
    largest = max([64] + [2**size // 64 for size, *_ in blocks])
    end = 64 * round_up(tails, largest)
    for size, k, i in blocks:
        cuts[k][4][i], end = end, end + (count(*cuts[k][0], *cuts[k][1:4], i) << size)
    return cuts, round_up(end, 4096) // 64, largest


def lay_islands(tails, end, grain, folded):
    """Places the two halves of each folded row at multiples of a power of two. Returns these islands and the message's length."""
    islands, taken = [], [(0, tails)]
    for root in sorted(folded, key=lambda root: -root.length):
        step, room, at = max(2 ** log2(root.length) // 64, grain), round_up(root.length // 64, grain), []
        for _ in range(2):
            at.append(
                next(x for x in count(step, step) if all(x >= stop or x + room <= start for start, stop in taken))
            )
            taken.append((at[-1], at[-1] + room))
        islands.append({"tree": root.tree.name, "at": at, "room": room})
    for start, stop in sorted(taken[1:]):
        end = end + stop - start if end > start else end
    return islands, max(end, *(stop for _, stop in taken))


class Root:
    """A binary root over some buffers (spec/MACHINE.md, section 11), with the terms on its words."""

    def __init__(self, program, pieces, code, nested):
        """The pieces are as for lay_slices. nested has the folded roots, the bits of a block, and the stream's end and grain."""
        self.tree, self.code, self.terms, self.reads, self.nested = program.opaque("tree"), code, [], [], nested
        self.late, self.late_reads = [], []
        self.own_reads = []  # Only the prover reads these.
        folded, bits, narrow, *stream = nested
        cuts, *_ = lay_slices(round_up(code.tails, stream[1]), pieces, bits, narrow)
        islands, self.length = lay_islands(code.tails, *stream, folded)
        self.at = {piece: [] for piece, *_ in pieces}
        for (piece, A, J2, _), first, end, u, at in cuts:
            self.at[piece].append(
                {"at": at, "shape": [A, J2], "words": [first, end], "bits": u}
                if narrow
                else {"at": [x // 64 for x in at], "shape": [A, J2]}
            )
        self.at |= {
            root.folded.buffer: {"at": x["at"]} for x in islands for root in folded if root.tree.name == x["tree"]
        }
        number = {piece: k for k, (piece, *_) in enumerate(pieces)}
        more = {
            "cuts": [
                [number[piece], J2 * R // 2, A, first, end, u, *at] for (piece, A, J2, R), first, end, u, at in cuts
            ],
            "islands": islands,
        }
        pieces = list(self.at)
        self.pieces = pieces
        self.message = {
            "tree": self.tree.name,
            "len": self.length,
            "tails": code.tails,
            "label": program.label(),
            "pieces": [b.name for b in pieces],
        } | more
        self.folded, self.weights = (
            program.new("ext", name, True, i=self.length) for name in ("folded_row", "weights")
        )

    def runs(self):
        """The stream between rooms: (first column in the stream, where it lies, how many)."""
        out, at, shift = [], 0, 0
        for start, room in sorted((x, island["room"]) for island in self.message["islands"] for x in island["at"]) + [
            (self.length, 0)
        ]:
            out += [(at, at + shift, start - shift - at)] * (start - shift > at)
            at, shift = start - shift, shift + room
        return out

    def blocks(self, piece, cut=0):
        """By rising a: (first a, how many, size, first column in the stream, or first word if cuts may be narrow)."""
        at, (A, _) = self.at[piece][cut]["at"], self.at[piece][cut]["shape"]
        sizes = [i for i in reversed(range(len(at))) if (A >> i if i + 1 == len(at) else A >> i & 1)]
        return [
            (0 if i + 1 == len(at) else A >> i + 1 << i + 1, A >> i if i + 1 == len(at) else 1, 2**i, at[i])
            for i in sizes
        ]

    def weigh_fold(self, other):
        """Takes the terms on an earlier root's folded row."""
        self.terms.append(self.at[other.folded.buffer] | {"w": other.weights.buffer.name})
        self.reads.append(other.weights)

    def weigh_table(self, planes, *weights, c1=None):
        for cut in self.at[planes.buffer]:
            self.weigh_cut(cut, planes, *weights, c1=c1)

    def weigh_cut(self, cut, planes, scale, bs, c, d, shape, first=0, places=None, draw=None, c1=None):
        """Takes the fingerprint of all places of a table, or of the listed ones. They count as those of the shape from 'first' on."""
        self.terms.append(
            {
                **cut,
                "R": planes.axes["row"],
                "scale": scale.spot(),
                **on_a(*bs),
                **on_chunk(c, c1),
                **on_card(c1),
                "d": d.buffer.name,
                "A": shape[1],
                "J2": shape[2],
                "from": first,
                "count": (places or planes).axes["place"],
            }
            | ({"places": places.spot()} if places else {})
        )
        self.reads += filter(None, [scale, *bs, c, c1, d, places])
        term = self.terms[-1]
        if draw:  # The verifier finds the places in a view of the draw's bytes.
            view, g = draw
            term = {key: x for key, x in term.items() if key != "places"} | {
                "draw": {
                    "bytes": view.buffer.name,
                    "first": view.offset,
                    "steps": [view.strides.get(axis, 0) for axis in ("chunk", "again", "group")],
                    "times": view.axes["again"],
                    "sides": view.axes["side"],
                    "g": g,
                }
            }
        self.late.append(term)
        self.late_reads += [scale, *bs, c, d, *filter(None, [c1, draw[0] if draw else places])]


def on_a(b, b2):
    """The keys of a fingerprint's polynomials on a: b within each run of places, and b2 by the run."""
    return {"b": b.buffer.name, "b2": b2.buffer.name, "run": b.size}


def on_chunk(c, c1):
    """Those on chunks. With polynomials c1 on the cards, c is a part of a shared buffer."""
    return {"c": c.buffer.name} | ({"c0": c.offset} if c1 else {})


def on_card(c1):
    return {"c1": c1.buffer.name} if c1 else {}


def sizes_of(arrays):
    """All their axes. Those of the largest array come last, in its order."""
    sizes = {}
    for array in sorted(arrays, key=lambda a: a.size):
        for axis, n in array.axes.items():
            assert (known := sizes.pop(axis, n)) == n, f"two sizes for {axis} in {arrays}"
            sizes[axis] = rooms.meet(known, n)
    return sizes


def dims_of(arrays):
    return {axis: n for axis, n in sizes_of(arrays).items() if n != 1} or {None: 1}


STRINGS = "coins", "coinbits", "bytes", "draw", "matrix", "open", "bitopen", "prime"


def strings(line):
    """How many of a toss's strings the line reads, from its "first" on. With an "each" output every card reads so many."""
    fields, out = line.fields, line.writes[0]
    if line.op in ("open", "bitopen"):
        return fields["t"]
    if line.op == "bytes":
        return 3 * ceil_div(out.n, 128) if "packed" in fields else ceil_div(out.n, 32)
    if line.op == "prime":
        return 209 * 16384
    if line.op == "matrix":
        S = fields["slots"]
        return TRIES * sum(S + 5 * round_up((d["k"] + 1) * S >> d["k"], d["block"]) for d in fields["dealings"]) // 4
    return out.n if line.op != "coinbits" else ceil_div(out.n, 256) if out.kind == "list" else out.n // 2


def for_fetching(config):
    return (
        list(map(for_fetching, config))
        if isinstance(config, list)
        else {key: config[key] for key in ("private", "padding") if key in config}
    )


class Line:
    __slots__ = (
        "op",
        "fields",
        "tag",
        "reads",
        "writes",
        "can",
        "must",
        "client",
        "who",
        "optional",
        "then",
        "whole",
        "berth",
        "ahead",
        "side",
    )


def other_points(points):
    return {"points": points} if points != 2 else {}


class Program:
    last_apart = True  # whether a sum-check's last round has its own degree
    side = None
    waiting = None  # see waiting.py
    block = 0  # the setting of that name
    prime, modulus, is_late = (
        0,
        None,
        False,
    )  # the count of drawn primes, the newest one's array, and whether lines work modulo it

    def __init__(self, name, cards=1, toy=True, config=None):
        self.header = {"format": 4, "name": name, "cards": cards, "toy": toy, "config": config or {}}
        self.cards, self.toy = cards, toy
        self.lines = []
        self.laid = {}  # by frame, the text of its layout
        self.log = None  # the planner's steps, for plan/moves
        self.tags = []
        self.count = 0
        self.consts = {}
        self.beginning = self.laid_out = None
        self.sealed = {}
        self.frozen = set()  # buffers that no further line may write
        self.dropped = set()  # trees without their code words
        self.woven = set()  # trees over one code across the cards
        self.shortened = {}
        self.salts = {}  # by tree
        self.stacks, self.stacked = (
            {},
            {},
        )  # a stack's rows on a card, by commitment; what a kept tree's lines say of its stack
        self.opened = Counter()  # by stack
        self.recipes = {}  # buffer -> a line that makes it again, and its cost (plan/remake.py)
        self.coded = {}  # buffer -> its codes, and what its call says of it
        self.lean = ()  # may hold another price for plan/remake.py's LEAN
        self.long_read = 2**63  # the words from which a table's read has a track to itself
        self.sooner = set()  # lines of row values that may start early (plan/early_rows.py)
        self.nearest = self.stubborn = False  # see plan/remake.py
        self.away = False  # whether trees that are opened at the end wait in the host's memory
        self.owned, self.packed_sizes = False, None  # whether memory is planned only in write_own()
        self.room = 0  # the bytes of a card that recipes may count on
        self.thrifty = False  # the setting of that name
        self.twins = {}  # Lines that write a buffer also write its twin, for the prover. A sum then reads twins too.
        self.for_client = False
        self.trusted = set()  # (buffer, mask): all that writes the buffer must have applied the mask there
        self.told, self.nothing = Words(), None  # a model's words, and with rooms a buffer that holds 0 (rooms.py)
        self.once = False  # whether it serves batches of all sizes, so that its config only tells how to fetch

    def label(self):
        """A number that is used once. Label 0 belongs to the machine."""
        self.count += 1
        return self.count

    def first(self, label=None):
        """Where a line's strings begin in their toss, far from those of other labels."""
        return number((label or self.label()) << 32)

    @contextmanager
    def beside(self, line, after=False):
        """The lines written here run just before that one, or just after."""
        start = len(self.lines)
        yield
        moved, at = self.lines[start:], self.lines.index(line) + after
        self.lines[start:] = []
        self.lines[at:at] = moved

    @contextmanager
    def tag(self, name):
        self.tags.append(name)
        yield
        self.tags.pop()

    @contextmanager
    def clear_lines(self):
        """For lines that the thin program runs (spec/MACHINE.md, section 17)."""
        start = len(self.lines)
        yield
        for line in (line for line in self.lines[start:] if "v" in line.can):
            line.fields["clear"], line.must = True, line.must.strip("v") + "v"

    @contextmanager
    def only(self, side):
        """For lines that only the "class" program or the "model" program has (rooms.py)."""
        before, self.side = self.side, side or self.side
        yield
        self.side = before

    @contextmanager
    def client(self):
        """For the lines that the verifier runs once for each request."""
        self.for_client = True
        yield
        self.for_client = False

    def emit(self, op, fields, reads=(), writes=(), can="pv", must="", p_reads=(), v_reads=()):
        """Adds a line that the sides in 'can' are able to run and those in 'must' always do."""
        if (writes := list(writes)) and (twin := self.twins.get(writes[0].buffers()[0])):
            own = {"out": twin.name if op == "zero" else fields["out"] | {"b": twin.name}}
            inputs = [a.but(buffer=self.twins.get(a.buffer, a.buffer)) for a in reads] if op == "sum" else reads
            own |= {"in": [view | {"b": a.buffer.name} for view, a in zip(fields["in"], inputs)]} if op == "sum" else {}
            spare = [self.field("constant") for _ in writes[1:]]
            self.emit(
                op,
                fields | own | {"constant": x.spot() for x in spare},
                inputs,
                [writes[0].but(buffer=twin), *spare],
                "p",
            )
        if self.is_late and op in LATE:
            fields, reads = fields | {"prime": self.modulus.buffer.name}, [*reads, self.modulus]
        line = Line()
        line.op, line.fields, line.tag = op, fields, "/".join(self.tags)
        line.reads = {
            side: [b for a in (*reads, *own) for b in a.buffers()] for side, own in (("p", p_reads), ("v", v_reads))
        }
        if codes := [self.coded[b][0] for b in line.reads["p"] if b in self.coded and op != "call"]:
            assert op in ("sum", "sumcheck"), f"{op} reads a coded buffer"
            line.reads["p"] += codes
        line.writes = [a.buffers()[0] for a in writes]
        for b in (b for b in line.writes if op != "zero" and rooms.masks_of(b.n)):
            rooms.written(op, fields, reads, b)
        if not (self.frozen.isdisjoint(line.writes) and ("v" not in can or Buffer.shut.isdisjoint(line.writes))):
            raise ValueError(f"{op} writes what was already used")
        for side in "pv":
            line.reads[side] += [b for a in writes for b in a.buffers()[1:]]
        line.can, line.must, line.client = can, must, self.for_client
        line.side = None if op in ("const", "eq", "words") else self.side
        self.lines.append(line)
        if op in ("work", "coins", "coinbits", "bytes", "draw", "matrix", "open", "bitopen", "turns", "prime"):
            self.note("line", line)

    def note(self, event, thing=None, /, **fields):
        if self.log is not None:
            self.log.append((event, "/".join(self.tags), thing, fields))
        return thing

    @contextmanager
    def recipe(self, cost=1, further=0):
        """The one line written here isn't run now. It may make its output again, so that this holds no memory for a while.
        A call with several outputs may be asked for some. The cost is its time for a byte, against that of a plain pass over memory.
        So many further lines then change that output in place."""
        start = len(self.lines)
        yield
        assert len(self.lines) > start + further, "a recipe would take a line of the program"
        line, *line.then = reversed([self.lines.pop() for _ in range(1 + further)])
        self.recipes |= dict.fromkeys(line.writes, (line, cost))

    def repeatable(self, cost, outputs):
        """The last line is a call, and also the recipe for these of its outputs."""
        self.lines[-1].whole = True
        self.recipes |= {a.buffer: (self.lines[-1], cost) for a in outputs}

    def drop(self, array):
        """It has a recipe, and holds no memory from its last use to its next."""
        self.emit("drop", {"buffer": array.buffer}, must="p")

    def optional(self):
        """The last line is a call that may lack any output that has a recipe."""
        self.lines[-1].optional = True

    @contextmanager
    def aside(self, track):
        """The lines written here may run beside the later ones, until join(track). They mustn't wait for the host."""
        self.emit("aside", {"track": track}, must="p")
        yield
        self.emit("aside", {"track": 0}, must="p")

    def join(self, track):
        self.emit("join", {"track": track}, must="p")

    def keep(self, *arrays, who="p"):
        """Has arrays computed although nothing reads them, for a test's trace."""
        self.emit(None, None, arrays, must=who)

    # Buffers

    def new(self, kind, name, /, each=False, digits=None, **axes):
        return Array(
            Buffer(
                f"{name}.{self.label()}",
                kind,
                prod(axes.values()),
                each,
                *((15, EXACT) if digits == "bf16" else (digits,)),
            ),
            axes,
        )

    def companion(self, other, kind, name, /, digits=None, **axes):
        """A prover's buffer with another's label. Labels also number the coins, which thus stay as they are without it."""
        return Array(
            Buffer(f"{name}.{other.buffer.name.split('.')[-1]}", kind, prod(axes.values()), True, digits), axes
        )

    def field(self, name, /, each=False, **axes):
        return self.new("field", name, each, **axes)

    def ints(self, name, digits, /, each=True, **axes):
        return self.new("int", name, each, digits, **axes)

    def planes(self, name, places, R):
        assert R % 4 == 0 and R <= 384
        return self.new("planes", name, True, place=places, row=R)

    def opaque(self, kind):
        return Buffer(f"{kind}.{self.label()}", kind)

    def output(self, out, inputs, kind="field", digits=None, each=None):
        """An output is an array, or the axes of a new one ("row col", or a tuple)."""
        if isinstance(out, Array):
            return out
        sizes = sizes_of(inputs)
        axes = {a: sizes[a] for a in (out.split() if isinstance(out, str) else out)}
        each = any(a.per_card for a in inputs) if each is None else each
        return Array(Buffer(f"t.{self.label()}", kind, prod(axes.values()), each, digits), axes)

    # Arithmetic

    def const(self, data, /, kind="field", **axes):
        """One integer, or a sequence on the given axes (by default "i"). Equal ones share a buffer."""
        data, axes = ((data,), {}) if isinstance(data, (int, Fraction)) else (data, axes or {"i": len(data)})
        if self.is_late and kind == "field" and (cut := pieces(data)):
            return self.residues(cut).reshape(**axes)
        kinds = set(map(type, data := tuple(data))) - {Fraction if kind == "field" else int}
        if not all(issubclass(x, (Integral, np.bool_)) and x is not rooms.Size for x in kinds):
            raise ValueError("constants must be exact")
        data = tuple(map(residue if kind == "field" and Fraction in map(type, data) else int, data))
        key = kind, data, self.for_client
        if key not in self.consts:
            out = self.consts[key] = self.new(kind, "const", i=len(data))
            self.emit("const", {"out": out.buffer.name, "data": [number(x % PRIME) for x in data]}, (), [out])
            self.frozen.add(out.buffer)
        return self.consts[key].reshape(**axes)

    def zero(self, out):
        assert out.size == out.buffer.n or rooms.alive(out.size) == rooms.alive(out.buffer.n)
        self.emit("zero", {"out": out.buffer.name}, (), [out])
        return out

    def clear(self, out):
        """The same for a part of a field buffer."""
        return self.sum(out, scale=0) if out.size else out

    def sum(self, out, *inputs, scale=1, add=False, sparse=False, each=None):
        """out (+)= scale x the product of the inputs, summed over the axes that out lacks."""
        if self.is_late and (type(scale := rational(scale)) is Fraction or abs(scale) >= 2**53):
            inputs, scale = (*inputs, self.const(scale)), 1
        assert len(inputs) <= 6
        out = self.output(out, inputs, each=each)
        out = self.waiting.record(out, inputs, scale) if self.waiting else out
        dims = dims_of([*inputs, out])
        fields = {
            "dims": list(dims.values()),
            "out": out.view(dims),
            "in": [a.view(dims) for a in inputs],
            "scale": number(scale if abs(scale) < 2**53 else scale % PRIME),
            "add": add,
        } | self.own(out, dims)
        self.emit("sum", fields | {"sparse": True} if sparse else fields, inputs, [out])
        return out

    def copy(self, out, source):
        if not isinstance(out, Array):
            out = self.output(out, [source], source.buffer.kind, source.buffer.digits)
            out.buffer.bf16 = source.buffer.bf16
        out = self.waiting.record(out, [source]) if self.waiting else out
        dims = dims_of([source, out])
        self.emit(
            "copy",
            {"dims": list(dims.values()), "out": out.view(dims), "in": source.view(dims)} | self.own(out, dims),
            [source],
            [out],
        )
        return out

    def index(self, out, offset=0, steps=None, terms=()):
        """out = offset + the sum of steps[axis] x axis + mul x (list div div mod mod), for terms (list, div, mod, mul)."""
        lists = [term[0] for term in terms]
        out = self.output(out, lists, "list")
        dims = dims_of([*lists, out])
        self.emit(
            "index",
            {
                "dims": list(dims.values()),
                "out": out.view(dims),
                "o": offset,
                "s": [(steps or {}).get(d, 0) for d in dims],
                "in": [{"view": a.view(dims), "div": d, "mod": m, "mul": k} for a, d, m, k in terms],
            },
            lists,
            [out],
        )
        return out

    def own(self, out, dims):
        """The output's own sizes, where its inputs may have less that is live."""
        roomy = any(map(rooms.is_roomy, dims.values()))
        return {"own": [out.axes.get(d, 0) if out.strides.get(d) else 0 for d in dims]} if roomy else {}

    def whole(self, kind, name, each, axes):
        """A buffer that is laid out by rooms."""
        return self.new(kind, name, each, i=int(prod(axes.values()))).reshape(**axes)

    def filled(self, array):
        """The same with plain axes, and zeros past what is live."""
        out = self.zero(self.whole("field", "filled", array.per_card, {a: int(n) for a, n in array.axes.items()}))
        self.sum(out, array, add=True)
        return out

    def words(self, name, data, bits=62, limits=None, /, **axes):
        """A model's words (spec/HIDING.md, section 6), laid out by rooms. Without a name, all of them."""
        out = self.whole("field", name or "words", False, axes)
        self.emit(
            "words",
            {
                "out": out.spot(),
                "first": self.told.add(name, data, limits) if name else 0,
                "n": out.buffer.n,
                "bits": bits,
            },
            (),
            [out],
        )
        assert out.buffer.n == (self.told.at[name][1] if name else self.told.room)
        out.buffer.words = self.lines[-1].fields["first"], out.buffer.n
        return out

    def eq(self, r, out=None, /, **axes):
        given, out = out, out or self.whole("field", "eq", False, axes)
        assert r.size >= log2(out.size)
        self.emit("eq", {"out": out.spot(), "n": out.size if given else out.buffer.n, "r": r.spot()}, [r], [out])
        return out

    def bitweights(self, bits, w, /, **axes):
        """With axes, the columns repeat under further weights."""
        out = self.field("bitweights", bits.per_card, **axes or bits.axes)
        self.emit(
            "bitweights",
            {"out": out.spot(), "n": out.size, "bits": bits.spot(), "w": w.spot()}
            | ({"period": bits.size} if axes else {}),
            [bits, w],
            [out],
        )
        return out

    def powers(self, out, w, x=None, pos=None, n=None, add=False, share=False, woven=False):
        x = x or pos.buffer.kind == "field" and pos
        points = ({"x": x.spot()} if x else {"pos": pos.spot(), "n": n}) | ({"share": share} if share else {})
        points |= {"woven": True} if woven else {}
        self.emit(
            "powers",
            {"out": out.spot(), "len": out.size, "t": w.size, "w": w.spot(), "add": add, **points},
            [w, x or pos],
            [out],
        )
        return out

    def spread(self, out, source):
        assert source.size == out.size * self.cards and source.buffer.each and out.buffer.each
        self.emit("spread", {"out": out.spot(), "in": source.spot(), "n": out.size}, [source], [out])
        return out

    # Lists of addresses (spec/MACHINE.md, section 17)

    def hot(self, addresses, shift, bits, out=None):
        """On (row, col): 1 where this digit of the address is the row."""
        out = out or self.ints("hot", 1, addresses.per_card, row=2**bits, col=addresses.size)
        self.emit(
            "hot",
            {
                "out": out.start(),
                "stride": out.part()["stride"],
                "in": addresses.spot(),
                "n": addresses.size,
                "shift": shift,
                "bits": bits,
            },
            [addresses],
            [out],
            can="p",
        )
        return out

    def pick(self, table, addresses, shift=0):
        """The table's entry at a digit of each address."""
        out, bits = self.field("picked", addresses.per_card or table.per_card, **addresses.axes), log2(table.size)
        assert table.size == 2**bits
        self.emit(
            "pick",
            {
                "out": out.spot(),
                "table": table.spot(),
                "in": addresses.spot(),
                "n": out.size,
                "shift": shift,
                "bits": bits,
            },
            [table, addresses],
            [out],
            can="p",
        )
        return out

    def scatter(self, out, addresses, high, low, busy=0):
        """Each card's out gets the totals of high x low by address. All three are shared."""
        assert (
            addresses.size == high.size * low.size
            and out.buffer.each
            and not any(a.per_card for a in (addresses, high, low))
        )
        self.emit(
            "scatter",
            {
                "out": out.spot(),
                "len": out.size,
                "in": addresses.spot(),
                "n": addresses.size,
                "high": high.spot(),
                "low": low.spot(),
                "run": low.size,
                "busy": busy,
            },
            [addresses, high, low],
            [out],
            can="p",
        )
        return out

    # Drawn primes (spec/MACHINE.md, section 14)

    def draw_prime(self):
        self.prime, self.modulus = self.prime + 1, self.field("prime", i=4097)
        self.emit("prime", {"out": self.modulus.buffer.name, "first": self.first()}, (), [self.modulus])
        return self.modulus.at(i=4096)

    @contextmanager
    def late(self):
        """The lines written here work modulo the newest prime. A few lines at their start make all of their constants."""
        self.is_late, self.piles, self.piled = True, {}, {}
        powers = self.field("powers of two", quarter=4, i=4096)  # the negative ones last
        for k, scale in enumerate([1, 2, -1, -2]):
            self.sum(
                powers.at(quarter=k), self.modulus.slice("i", 0, 4096), self.modulus.at(i=k % 2 * 4095), scale=scale
            )
        start, older = self.lines[-1], self.consts.copy()
        yield
        newer, self.consts = self.consts, older
        with self.beside(start, after=True):
            for out, factors, numbers in self.piles.values():
                axes = {"j": out.n, "piece": len(factors) // out.n}
                self.sum(
                    Array(out, {"j": out.n}),
                    self.const(factors, **axes),
                    powers.reshape(i=2 * POWERS).take("i", self.const(numbers, "list", **axes)),
                )
        self.is_late, self.consts = False, newer | self.consts

    def residues(self, cut):
        """Late constants, from their pieces."""
        if cut not in self.piled:
            count, factors, numbers = cut
            out, *pile = self.piles.setdefault(
                count if len(factors) <= 2**10 else cut, (self.field("residues", i=0).buffer, [], [])
            )
            self.piled[cut] = Array(out, {"i": len(factors) // count}, offset=out.n)
            pile[0] += factors
            pile[1] += numbers
            out.n = len(pile[0]) // count
        return self.piled[cut]

    def spell(self, source, w, signed=False):
        """Weighs each number's digits by w, which has 2, 4, 8 or 16 entries."""
        out = self.field("spelled", source.per_card, **source.axes)
        self.emit(
            "spell",
            {
                "out": out.spot(),
                "in": source.spot(),
                "w": w.spot(),
                "n": out.size,
                "width": 128 // w.size,
                "signed": signed,
            },
            [source, w],
            [out],
        )
        return out

    def tobits(self, source):
        out = self.new("bits", "bits", source.per_card, i=round_up(source.size, 32))
        self.emit("tobits", {"out": out.buffer.name, "in": source.spot(), "n": source.size}, [source], [out], can="p")
        return out.split("i", **source.axes)

    def divide(self, source, by, width):
        """source is on (number, power of 256). Returns the quotients, on (number, bit), and the remainders."""
        count, n = source.axes.values()
        out, rest = self.field("quotients", number=count, bit=width), self.field("remainders", number=count)
        self.emit(
            "divide",
            {
                "out": out.spot(),
                "rest": rest.spot(),
                "in": source.spot(),
                "by": by.spot(),
                "count": count,
                "n": n,
                "width": width,
            },
            [source, by],
            [out, rest],
            can="p",
        )
        return out, rest

    # Coins and messages

    def work(self, bits):
        self.emit("work", {"bits": bits}, must="pv")

    def coins(self, /, each=False, kind="field", **axes):
        out = self.whole(kind, "coins", each, axes)
        self.emit("coins", {"out": out.buffer.name, "first": self.first()}, (), [out])
        return out

    def coinbits(self, /, each=False, label=None, **axes):
        """A 0/1 matrix of 128 rows, with a column for each entry of the axes."""
        out = self.new("bits", "coinbits", each, i=round_up(prod(axes.values()), 32))
        self.emit("coinbits", {"out": out.buffer.name, "first": self.first(label)}, (), [out])
        return out.split("i", **axes)

    def bytes(self, n, label=None, packed=False):
        out = self.new("raw", "bytes", i=n)
        self.emit(
            "bytes",
            {"out": out.buffer.name, "first": self.first(label)} | ({"packed": True} if packed else {}),
            (),
            [out],
        )
        return out

    def unroll(self, out, source):
        """Writes bytes to a list, or their bits to integers."""
        width = 8 if out.buffer.kind == "list" else 1
        assert out.size * width == 8 * source.size
        self.emit(
            "unroll",
            {"out": out.spot(), "in": source.spot(), "n": out.size, "width": width},
            [source],
            [out],
            can="pv" if width == 8 else "p",
        )
        return out

    def weigh(self, source, w, /, **axes):
        """For each run of bytes, the sum of w over its set bits."""
        out = self.field("weighed", **axes)
        assert 8 * source.size == w.size * out.size and w.size % 8 == 0
        self.emit(
            "weigh",
            {"out": out.spot(), "in": source.spot(), "n": out.size, "len": w.size // 8, "w": w.spot()},
            [source, w],
            [out],
        )
        return out

    def at_point(self, segments, r, y):
        out = self.field("clear", segment=len(segments))
        self.emit(
            "clear",
            {
                "out": out.spot(),
                "in": [
                    x.buffer.name if x.size == x.buffer.n else {"b": x.buffer.name, "o": x.offset, "n": x.size}
                    for x in segments
                ],
                "r": r.spot(),
                "rounds": r.size,
                "y": y.spot(),
                "bits": y.size,
            },
            [*segments, r, y],
            [out],
            can="v",
        )
        return out

    def value_at(self, array, at, r):
        """Of a public array, as an operand of the sum-check that gave r."""
        out, dims = self.field("value"), sorted(
            (axis for axis, n in array.axes.items() if n > 1), key=lambda axis: -at[axis]
        )
        summand = {"dims": [{"n": array.axes[d], "at": at[d]} for d in dims], "in": [array.view(dims)]}
        self.emit(
            "at",
            {"out": out.spot(), "r": r.spot(), "rounds": r.size, "summands": [summand]},
            [array, r],
            [out],
            can="v",
        )
        return out

    def random(self, /, each=False, key="proof", label=None, kind="field", **axes):
        out = self.new(kind, "random", each, **axes)
        self.emit("random", {"out": out.buffer.name, "label": label or self.label(), "key": key}, (), [out], can="p")
        return out

    def begin(self, stack=None, settings=None):
        """The proof is that of a batch, or the one-time proof or link of a stack."""
        if stack:
            self.header |= {"thin": True} if settings.thin else {}
            self.emit("once", {"stack": stack} | {"bound": True}, must="pv")
        else:
            self.emit("batch", {"count": 1, "salt": self.label(), "stacks": self.stack_names}, must="pv")
        self.beginning = self.lines[-1]

    def stack_names(self):
        return sorted(self.stacks, key=lambda name: (name == "index", name != "weights", name))

    def seal(self, role, /, **axes):
        """Masks for the clients ("masks") or their bits ("verdicts"), on (slot, client, number), which the batch begins by sealing."""
        if role not in self.sealed:
            with self.beside(self.beginning):
                masks = self.sealed[role] = self.random(**axes)
                if self.laid_out and role == "masks":  # A client gets the total of its spans'.
                    masks = self.field("totals", **axes)
                    self.sum(masks.by_card("client"), self.by_request(self.sealed[role].by_card("client")))
            self.beginning.fields |= {"count": masks.size, role: masks.spot()}
            self.beginning.reads["p"].append(masks.buffer)
        return self.sealed[role]

    def by_request(self, array, first=0):
        """Adds up the entries of each request's spans. The array is on (slot, number), from slot 'first' on."""
        slots, totals = array.axes["slot"], self.zero(self.field("totals", True, **array.rename(number="owner").axes))
        self.sum(
            totals.take("owner", self.laid_out[0].rename(span="number").slice("slot", first, slots)), array, add=True
        )
        return totals.rename(owner="number")

    def receipts(self, first, scores):
        self.emit(
            "receipts", {"first": first, "count": scores.size // 3, "in": scores.spot()}, [scores], can="p", must="p"
        )

    def layout(self, slots, least, nested):
        if not self.laid_out:
            lists = {
                key: self.new("list", "layout", True, slot=slots, span=len(least))
                for key in ["out"] + ["depth", "parent", "last"] * nested
            }
            self.laid_out = [*lists.values()]
            self.emit(
                "layout",
                {key: x.buffer.name for key, x in lists.items()} | {"spans": len(least), "least": least},
                writes=self.laid_out,
                must="pv",
            )
            self.lines.insert(0, self.lines.pop())
        return self.laid_out

    def send(self, array):
        """The lines that wrote its buffer so far are the prover's alone."""
        self.emit("send", {"in": array.spot(), "n": array.size}, (), [array], must="pv", p_reads=[array])
        return array

    def check(self, array):
        self.emit("check", {"in": array.spot(), "n": array.size}, [array], can="v", must="v")

    # Commitments. A part is an array on (row, col), and so is the tail.

    def commit(self, parts, tail, n, drop=False, used=None, woven=False, points=2, skip=0):
        """Returns the tree, z and the answers. With drop, the prover doesn't hold the code word, which may then use fewer positions than n."""
        tree, z = self.opaque("tree"), self.field("z", point=points)
        answers = self.field("answers", not woven, row=tail.axes["row"], point=points)
        fields = {
            "tree": tree.name,
            **self.rows(parts, tail, None),
            "n": n,
            "z": z.spot(),
            "answers": answers.spot(),
        } | other_points(points)
        fields |= {"skip": skip} if skip else {}
        fields |= self.weave(tree, woven) | self.salts.setdefault(tree, {"salt": self.label()} if self.once else {})
        if drop:
            fields["drop"] = True
            self.dropped.add(tree)
            self.shorten(tree, n, used).update({"block": WOVEN_BLOCK} if woven else {})
            fields |= self.shortened[tree]
        self.emit("commit", fields, (), [tree, z, answers], must="pv", p_reads=[*parts, tail])
        return tree, z, answers

    def shorten(self, tree, n, used):
        """What a commit and its open say of a code that uses only some of its positions."""
        return self.shortened.setdefault(tree, {"used": used} if used and used < n else {})

    def weave(self, tree, woven):
        """What they say of one code across the cards."""
        self.woven.update([tree] * woven)
        return {"woven": True} if woven else {}

    def deal(self, out, parts):
        self.emit(
            "deal",
            {"out": out.buffer.name, "parts": [a.part() for a in parts], "across": out.axes["col"] // self.cards},
            parts,
            [out],
            can="p",
        )
        return out

    def rows(self, parts, tail, keep, across=0):
        """The index has no tail."""
        assert across or not tail or sum(a.axes["row"] for a in parts) == tail.axes["row"]
        fields = (
            {"parts": [a.part() for a in parts]}
            | ({"tail": tail.spot(), "tails": tail.axes["col"]} if tail else {"tails": 0})
            | ({"across": across} if across else {})
        )
        return fields | {"keep": keep} if keep else fields

    def start_of(self, stack, keep):
        """A commitment's first row on a card. They lie in the order of their names, so this is known only when all are declared."""
        return sum(rows for name, rows in self.stacks[stack].items() if name < keep)

    def in_stack(self, stack, keep, rows):
        self.stacks.setdefault(stack, {})[keep] = rows
        return {
            "stack": stack,
            "start": lambda: self.start_of(stack, keep),
            "total": lambda: sum(self.stacks[stack].values()),
        } | ({} if stack == "index" else {"salt": named_label(stack + " salts")})

    def commit_stack(self, stack, members, code):
        """For a setup. members has, by name, the rows on a card and a function that makes the parts and the tail."""
        fields = {keep: self.in_stack(stack, keep, rows) for keep, (rows, _) in sorted(members.items())}
        state = self.new(
            "raw", "leaves", True, i=(64 if self.cards == 8 else 176) * ceil_div(code.n, code.cosets * self.cards)
        )
        z = self.field("z", point=2)
        for coset, keep in ((coset, keep) for coset in range(code.cosets) for keep in fields):
            with self.tag(keep):
                parts, tail = members[keep][1]()
                fields[keep] |= code.on_cosets | ({"coset": coset} if coset else {})
                self.emit(
                    "commit",
                    {
                        **self.rows(parts, tail, keep),
                        **fields[keep],
                        "n": code.n,
                        "len": code.length,
                        "z": z.spot(),
                        "leaves": state.buffer.name,
                    },
                    [*parts, *[tail] * bool(tail), state],
                    [z],
                    can="p",
                    must="p",
                )
        self.answer("save", stack, members, code, z)

    def answer(self, op, stack, members, code, z):
        """Evaluates all rows of a stack at z, for a "save" or a "tie". Returns the answers."""
        answers, start = self.field("answers", True, row=sum(rows for rows, _ in members.values()), point=z.size), 0
        for keep, (rows, make) in sorted(members.items()):
            with self.tag(keep):
                (parts, tail), own, start = make(), answers.slice("row", start, rows), start + rows
                if code.skip:
                    whole, tail = tail, self.zero(self.field("pad", True, **tail.axes))
                    self.copy(*(x.slice("col", code.skip, code.tails - code.skip) for x in (tail, whole)))
                self.emit(
                    "evaluate",
                    {**self.rows(parts, tail, None), "n": code.n, "z": z.spot(), "answers": own.spot()}
                    | other_points(z.size),
                    [*parts, *[tail] * bool(tail), z],
                    [own],
                    can="p",
                )
        self.emit(
            op,
            {"stack": stack, "total": start, "tails": code.tails, "z": z.spot(), "in": answers.spot()}
            | other_points(z.size)
            | ({"skip": code.skip} if code.skip else {}),
            [z],
            [answers],
            must="pv" if op == "tie" else "p",
            p_reads=[answers],
        )
        return answers

    def given(self, keep, stack, rows, code, points=2):
        tree, z, answers = (
            self.opaque("tree"),
            self.field("z", point=points),
            self.field("answers", True, row=rows, point=points),
        )
        self.stacked[tree] = self.in_stack(stack, keep, rows) | code.on_cosets
        self.emit(
            "given",
            {
                "tree": tree.name,
                "keep": keep,
                **self.stacked[tree],
                "rows": rows,
                "n": code.n,
                "tails": code.tails,
                "len": code.length,
                "z": z.spot(),
                "answers": answers.spot(),
            }
            | other_points(points),
            (),
            [tree, z, answers],
            must="pv",
        )
        return tree, z, answers

    def open(self, tree, rows, n, t, keep=None, parts=(), tail=None, across=0, label=None):
        """Returns the positions (on cosets, their points) and the columns."""
        kind = "field" if keep and "cosets" in self.stacked[tree] else "list"
        pos, cols = self.new(kind, "positions", point=t), self.field(
            "columns", tree not in self.woven, row=rows, point=t
        )
        again = keep or tree in self.dropped  # whether the prover computes the columns from the parts
        fields = {
            "tree": tree.name,
            "rows": rows,
            "n": n,
            "t": t,
            "first": self.first(label),
            "pos": pos.buffer.name,
            "cols": cols.spot(),
            **(self.rows(parts, tail, keep, across) if again else {}),
        }
        fields |= (
            self.shortened.get(tree, {})
            | self.weave(tree, tree in self.woven)
            | (self.stacked if keep else self.salts)[tree]
        )
        if stack := fields.get("stack"):
            self.opened[stack] += 1
            fields |= {"more": True} if self.opened[stack] % len(self.stacks[stack]) else {}
        self.emit("open", fields, [tree], [pos, cols], must="pv", p_reads=[*parts, *[tail] * bool(tail)] * bool(again))
        return pos, cols

    # Binary roots

    def bitcommit(self, pieces, code, block, nested):
        root = Root(self, pieces, code, nested)
        pieces = root.pieces
        self.emit(
            "bitcommit",
            root.message | {"n": code.n, "points": code.points} | ({"block": block} if 0 < block < code.n else {}),
            (),
            [root.tree],
            must="pv",
            p_reads=pieces,
        )
        return root

    def parities(self, planes, rows, out=None):
        """A table with the same places. Each of its rows is the XOR of some rows of this one."""
        out = out or self.planes("codes", planes.axes["place"], round_up(len(rows), 4))
        self.emit(
            "parities",
            {"out": out.buffer.name, **self.table(planes), "rows": rows + [[]] * (-len(rows) % 4)},
            [planes],
            [out],
            can="p",
        )
        return out

    def bitproduct(self, tables, bs, d, c1):
        """A table is (planes, shape, c), and then its slots and forms if it is coded. Returns N, on (y, x), and each table's L, on (j1, j2, row, k)."""
        factors, long = len(bs) + 3, lambda A: A > bs[0].size
        N = self.field("N", True, y=factors + 1, x=64 * factors + 64)
        Ls = [
            self.ints(
                "L",
                ((32 * 128 ** long(A) * A).bit_length() + 9) // 8,
                j1=J1,
                j2=J2,
                row=planes.axes["row"],
                k=480 if long(A) else 192,
            )
            for planes, (J1, A, J2), *_ in tables
        ]
        written = [
            self.table(planes, shape)
            | {"planes": planes.buffer.name, **on_chunk(c, c1), "L": L.buffer.name}
            | dict(zip(("slots", "forms"), coded))
            for (planes, shape, c, *coded), L in zip(tables, Ls)
        ]
        self.emit(
            "bitproduct",
            {"out": N.buffer.name, **on_a(*bs), **on_card(c1), "d": d.buffer.name, "tables": written},
            [*bs, c1, d, *(a for planes, _, c, *_ in tables for a in (planes, c))],
            [N, *Ls],
            can="p",
        )
        return N, Ls

    def bitfold(self, work, roots, masks, maskw, phi):
        assert masks.size == maskw.size == 54
        written = [
            root.message
            | {"terms": tuple(root.terms), "out": root.folded.buffer.name, "weights": root.weights.buffer.name}
            for root in roots
        ]
        reads = [a for root in roots for a in root.reads]
        self.emit(
            "bitfold",
            {
                "work": work,
                "masks": masks.spot(),
                "maskw": maskw.spot(),
                "phi": phi.spot(),
                "roots": written,
                "nested": True,
            },
            [root.tree for root in roots],
            [maskw, phi, *(a for root in roots for a in (root.folded, root.weights))],
            must="pv",
            p_reads=[masks, *(b for root in roots for b in root.pieces + root.own_reads), *reads],
            v_reads=[phi],
        )
        for root in roots:
            root.terms = None  # It takes no more.

    def bitopen(self, root, phi, work):
        self.emit(
            "bitopen",
            root.message
            | {
                "n": root.code.n,
                "t": root.code.t,
                "cell": root.code.cell,
                "first": self.first(),
                "weights": root.weights.buffer.name,
                "phi": phi.spot(),
                "work": work,
                "nested": True,
            },
            [root.tree, root.weights],
            [root.weights, phi],
            must="pv",
            p_reads=root.pieces,
            v_reads=[phi],
        )

    def bitend(self, work, last, roots, masks, maskw, phi):
        """Brings the weights on the last folded row to one point. The verifier finds their value there from all roots' terms."""
        self.emit(
            "bitend",
            {
                "work": work,
                "blocks": masks.size // 27,
                "masks": masks.spot(),
                "maskw": maskw.spot(),
                "phi": phi.spot(),
                "tree": last.tree.name,
                "trees": [root.tree.name for root in roots],
                "len": last.length,
                "out": last.folded.buffer.name,
                "weights": last.weights.buffer.name,
            },
            (),
            [maskw, phi, last.weights, last.tree],
            must="pv",
            p_reads=[masks, last.folded, last.weights],
            v_reads=[phi, *(root.tree for root in roots)],
        )
        terms = [{"tree": root.tree.name, "terms": root.late} for root in roots]
        with self.clear_lines():
            self.emit(
                "bitweigh",
                {"out": last.weights.buffer.name, "tree": last.tree.name, "roots": [x for x in terms if x["terms"]]},
                (),
                [last.weights],
                must="v",
                p_reads=[last.weights],  # The prover has them already.
                v_reads=[last.tree, *(a for root in roots for a in root.late_reads)],
            )

    def lift(self, source, w, out=None):
        """Each element's bits under the weights w."""
        out = out or self.field("lifted", source.per_card, **source.axes)
        self.emit("lift", {"out": out.spot(), "in": source.spot(), "n": source.size, "w": w.spot()}, [source, w], [out])
        return out

    def unpack(self, source, out=None):
        out = out or self.field("bits", source.per_card, **source.axes, bit=128)
        self.emit("unpack", {"out": out.spot(), "in": source.spot(), "n": source.size}, [source], [out])
        return out

    # Sum-checks

    def sumcheck(self, rounds, work, summands, masks, maskw, phi, sloped=()):
        """A summand is ({axis: its first round}, [(array, secret, pow)]). 'sloped' numbers some (slopes.py). Without masks it is bare.
        Returns r and coef."""
        bare = masks is None
        assert not (sloped or self.is_late) if bare else masks.size == maskw.size == self.mask_count(rounds, summands, sloped)
        written, public, secret = [], [], []
        for at, operands in summands:
            if any(e > 2 for *_, e in operands):
                raise ValueError("a factor has a power above 2")
            sizes = sizes_of([a for a, _, _ in operands])
            dims = sorted((axis for axis, n in sizes.items() if n > 1), key=lambda axis: -at[axis])
            written.append(
                {
                    "dims": [{"n": sizes[d], "at": at[d]} for d in dims],
                    "in": [a.view(dims) | {"secret": s, "pow": e} for a, s, e in operands],
                }
            )
            for a, s, _ in operands:
                assert not a.picks
                assert (
                    not (s and self.nothing)
                    or sum(e for _, s, e in operands if s) == 1
                    or all(rooms.masks_of(n) == rooms.masks_of(sizes[d]) for d, n in a.axes.items() if a.strides[d])
                ), f"{a} is live past {sizes}"
                (secret if s else public).append(a)
        for i in sloped:
            written[i]["slopes"] = True
        degree, _, last = self.degree(rounds, summands, bare)
        r, coef = self.field("r", round=rounds), self.field("coef", i=len(secret) + self.is_late)
        self.emit(
            "sumcheck",
            {
                "rounds": rounds,
                "work": work,
                "summands": written,
                **({} if bare else {"masks": masks.spot()}),
                **({"steep": slopes.DEGREE} if sloped else {}),
                **({"degree": degree} if self.nothing else {}),
                **({"last": last} if last > degree else {}),
                **({} if bare else {"maskw": maskw.spot()}),
                "phi": phi.spot(),
                "r": r.spot(),
                "coef": coef.spot(),
            },
            public,
            [*[maskw] * (not bare), phi, r, coef],
            must="pv",
            p_reads=[*secret, *[masks] * (not bare)],
            v_reads=[phi],
        )
        return r, coef

    def degree(self, rounds, summands, bare=False):
        """The degree, the number of masked operands, and the last round's degree."""
        degree, all_masked, final = 1, 0, 1
        for at, operands in summands:
            linear = sum(e for _, s, e in operands if s) == 1
            count, last = [0] * rounds, 0
            for a, s, e in operands:
                has = [at[axis] + b for axis, n in a.axes.items() if a.strides[axis] for b in range(log2(n))]
                has += range(rounds - log2(self.cards), rounds) if a.per_card else []
                assert len(set(has)) == len(has), f"axes of {a} share a round"
                for i in has:
                    count[i] += e
                masked = s and not linear
                all_masked += masked
                last += 2 * e if masked and not bare else e * (rounds - 1 in has)
            degree, final = max([degree, *count[:-1]]), max(final, last + (count[-1] == 0))
        return degree if self.last_apart and not bare else max(degree, final), all_masked, max(degree, final)

    def messages(self, rounds, summands, sloped, bare=False):
        """The length of each."""
        degree, masked, last = self.degree(rounds, summands, bare)
        return [
            int(not bare),
            *(slopes.DEGREE if sloped and a < slopes.ROUNDS else degree for a in range(rounds - 1)),
            last,
            masked,
        ]

    def mask_count(self, rounds, summands, sloped=()):
        degree, masked, last = self.degree(rounds, summands)
        return rounds * degree + last + bool(sloped) * (slopes.ROUNDS + 1) * (slopes.DEGREE - degree) + masked

    shared_places = False  # see tenants.py

    def lanes(self, work, tables, lam, cardw, out, masks, maskw, phi, sides=1, along=None):
        """A table is (planes, (J1, A, J2), k, omega, v, mix, [(wa, wl)]). It takes 12 + 2 log2(cards / sides) masks. Returns r and coef.
        along is (values, at, pads, told), on (sample, x), (sample, round), (round, sample) and the same."""
        keys = dict(zip(("values", "at", "pads", "told"), along or ()))
        more = {"along": along[0].axes["sample"], **{key: a.spot() for key, a in keys.items()}} if along else {}
        r, coef = self.field("r", round=5 + log2(self.cards // sides)), self.field("coef")
        assert masks.size == 2 * r.size + 2 and (
            self.shared_places
            or rooms.alive(out.size) * self.cards >= sides * sum(rooms.alive(prod(t[1])) for t in tables)
        )
        written = [
            {
                **self.table(planes, shape),
                "k": k.spot(),
                "omega": omega.spot(),
                "v": v.spot(),
                "mix": mix.spot(),
                "claims": [{"wa": wa.spot(), "wl": wl.spot()} for wa, wl in claims],
            }
            for planes, shape, k, omega, v, mix, claims in tables
        ]
        self.emit(
            "lanes",
            {
                "work": work,
                "tables": written,
                "lambda": lam.spot(),
                "cardw": cardw.spot(),
                "out": out.spot(),
                "masks": masks.spot(),
                "maskw": maskw.spot(),
                "phi": phi.spot(),
                "r": r.spot(),
                "coef": coef.spot(),
            }
            | ({"sides": 2} if sides > 1 else {})
            | more,
            [lam, cardw, *(a for t in tables for a in t[2:4] if not self.nothing)],
            [out, maskw, phi, r, coef, *(along or ())[3:]],
            must="pv",
            p_reads=[
                masks,
                *(along or ())[:3],
                *(a for t in tables for a in (t[0], *t[4 - 2 * bool(self.nothing) : 6], *sum(t[6], ()))),
            ],
            v_reads=[phi],
        )
        return r, coef

    # Tables. Planes are an array on (place, row).

    def table(self, planes, shape=None):
        assert shape is None or rooms.alive(prod(shape)) == rooms.alive(planes.axes["place"])
        places = dict(zip(("J1", "A", "J2"), shape)) if shape else {"places": planes.axes["place"]}
        return {"planes": planes.spot(), **places, "R": planes.axes["row"]}

    def call(self, name, args=None, reads=None, writes=None):
        """reads and writes map roles to arrays, of which the call gets the whole buffers."""
        reads, writes = (reads or {}) | ({"prime": self.modulus} if self.is_late else {}), writes or {}
        bufs, coded = reads | writes, {
            role: self.coded[a.buffer][1] for role, a in writes.items() if a.buffer in self.coded
        }
        self.emit(
            "call",
            {
                "name": name,
                "args": args or {},
                "bufs": {role: a.buffer.name for role, a in bufs.items()},
                "writes": list(writes),
            }
            | ({"coded": coded} if coded else {}),
            list(bufs.values()),
            list(writes.values()),
            can="p",
            must="p",
        )

    def codes(self, name, steps, **parts):
        """Two bytes an entry, which stand for these outputs of a call: step, factor, product and mark. The call writes them too."""
        assert (
            (len(steps) == 8 and steps[0] % 256 < 128 or 8 < len(steps) < 24)
            and 0 <= min(steps)
            and max(steps) < 2**15 - 128
        )
        codes = self.new("raw", name, True, i=2 * parts["step"].size)
        self.coded |= {
            a.buffer: (codes.buffer, {"codes": codes.buffer.name, "steps": steps, "part": part})
            for part, a in parts.items()
        }
        return codes

    def values(self, out, planes, slots, coefs, c0=0, lazy=False, gate=None):
        assert rooms.alive(out.size) == rooms.alive(planes.axes["place"]) * slots * 32
        form = {"coefs": [number(c) for c in coefs], "c0": number(c0)}
        form |= {"lazy": True} if lazy else {}
        form |= {"gate": gate[0].spot(), "from": gate[1], "on": int(gate[2])} if gate else {}
        self.emit(
            "values",
            {"out": out.spot(), **self.table(planes), "slots": slots, "width": len(coefs), **form},
            [planes, *gate[:1]] if gate else [planes],
            [out],
            can="p",
        )
        return out

    def formula(self, out, planes, slots, forms, factors, shift):
        """A form is (coefs, c0, digits)."""
        written = [
            {"coefs": [number(c) for c in coefs], "c0": number(c0), "digits": digits} for coefs, c0, digits in forms
        ]
        self.emit(
            "formula",
            {
                "out": out.spot(),
                **self.table(planes),
                "slots": slots,
                "width": len(forms[0][0]),
                "forms": written,
                "factors": factors,
                "shift": shift,
            },
            [planes],
            [out],
            can="p",
        )

    def lanefolds(self, out, planes, shape, slots, coefs, c0, w, **more):
        assert not self.thrifty or abs(c0) + sum(map(abs, coefs)) < 2**31
        self.emit(
            "lanefolds",
            {
                "out": out.spot(),
                **self.table(planes, shape),
                "slots": slots,
                "width": len(coefs),
                "coefs": coefs,
                "c0": c0,
                "w": w.spot(),
                **more,
            },
            [planes, w],
            [out],
            can="p",
        )

    def foldrows(self, out, w, parts, add=False, **more):
        """out, on (fold, col), is this card's run of the one or two folds of all cards' rows."""
        self.emit(
            "foldrows",
            {
                "out": out.spot(),
                "parts": [a.part() for a in parts],
                "w": w.spot(),
                "n": out.axes["col"] * self.cards,
                "add": add,
                **more,
            }
            | ({"folds": 1} if w.axes["fold"] == 1 else {}),
            [*parts, w],
            [out],
            can="p",
        )

    def digitfold(self, out, x, a, b, carried=False):
        """Adds to out the 64 coefficients of a x b, spelled, for bf16 numbers on (row, col). Unless carried, returns the rows'
        sums under a's digits, on (limb, digit, col)."""
        assert (out.size, a.size, b.size) == (64, x.axes["row"], x.axes["col"])
        sums = None if carried else self.field("digit sums", True, limb=LIMBS, digit=16, col=b.size)
        fields = {"out": out.spot(), "in": x.spot(), "a": a.spot(), "b": b.spot(), "rows": a.size, "len": b.size}
        self.emit(
            "digitfold",
            fields | ({"sums": sums.spot()} if sums else {}),
            [x, a, b],
            [*filter(None, [out, sums])],
            can="p",
        )
        return sums

    def limbsums(self, x, w):
        """The limbs of bf16 numbers on (row, col), under weights on (limb, col) or on row. The result is on the other."""
        down, rows, n = "limb" not in w.axes, x.axes["row"], x.axes["col"]
        out = self.field("limb sums", True, **({"limb": LIMBS, "col": n} if down else {"row": rows}))
        self.emit(
            "limbsums",
            {"out": out.spot(), "in": x.spot(), "w": w.spot(), "rows": rows, "len": n, "down": down},
            [x, w],
            [out],
            can="p",
        )
        return out

    def binary(self, out, source, offset):
        self.emit(
            "binary",
            {
                "out": out.spot(),
                "in": source.spot(),
                "n": source.size,
                "width": out.size // source.size,
                "offset": number(offset),
            },
            [source],
            [out],
            can="p",
        )
        return out

    def subsets(self, out, matrix, left, bits):
        """The matrix is an int array on (row, col)."""
        self.emit(
            "subsets",
            {
                "out": out.spot(),
                "in": matrix.spot(),
                "rows": matrix.axes["row"],
                "len": matrix.axes["col"],
                "left": left.spot(),
                "bits": bits.spot(),
            },
            [matrix, left, bits],
            [out],
            can="p",
        )

    def bitsum(self, out, source, bits):
        self.emit(
            "bitsum",
            {"out": out.spot(), "in": source.spot(), "rows": source.size // 128, "bits": bits.spot()},
            [source, bits],
            [out],
            can="p",
        )

    def row_subsets(self, planes, shape, psi, L=None, claims=(), mix=None):
        """Returns L, by default on (chunk, row, k). The same read gives the row values of claims, each (wa, wl, z)."""
        L = L or self.ints(
            "L", ((32 * shape[1]).bit_length() + 9) // 8, chunk=shape[0] * shape[2], row=planes.axes["row"], k=128
        )
        spots = [{"wa": wa.spot(), "wl": wl.spot(), "z": z.spot()} for wa, wl, z in claims]
        self.emit(
            "gram",
            {**self.table(planes, shape), "psi": psi.spot(), "L": L.spot(), "claims": spots}
            | ({"period": psi.size // 32, "mix": mix.spot()} if mix else {}),
            [planes, psi, *[mix] * bool(mix), *(w for claim in claims for w in claim[:2])],
            [L, *(claim[2] for claim in claims)],
            can="p",
        )
        return L

    def windows(self, out, source):
        self.emit("windows", {"out": out.buffer.name, "in": source.spot()}, [source], [out], can="p")
        return out

    def raise_sums(self, out, L, R, mix):
        self.emit(
            "raise",
            {
                "out": out.spot(),
                "in": L.spot(),
                "chunks": L.axes["chunk"],
                "R": R,
                "mix": mix.spot(),
                "pitch": mix.axes["row"],
            },
            [L, mix],
            [out],
            can="p",
        )

    def ring(self, out, matrix, run, *b, inner=None):
        self.emit(
            "ring",
            {
                "out": out.spot(),
                "in": matrix.spot(),
                "rows": matrix.axes["row"],
                "len": matrix.axes["col"],
                "run": run,
                **{f"b{i}": x.spot() for i, x in enumerate(b, 1)},
            }
            | ({"inner": inner} if inner else {}),
            [matrix, *b],
            [out],
            can="p",
        )

    def sums(self, out, matrices, tables, rows, hashed=16, held=None):
        """There is a matrix for each side. A table is its planes, its G and its J1."""
        fields = [self.table(planes) | {"G": G.spot(), "J1": J1} for planes, G, J1 in tables]
        upper = {"upper": matrices[1].name} if matrices[1:] else {}
        self.emit(
            "sums",
            {"matrix": matrices[0].name, "tables": fields, "rows": rows, "out": out.spot()}
            | upper
            | ({"hashed": hashed, "held": held.spot()} if held else {}),
            [matrices[0], matrices[-1], *(table[0] for table in tables)],
            [out, *[held] * bool(held), *(table[1] for table in tables)],
            can="p",
        )
        return out

    def transpose(self, out, matrix, zeta, places):
        """Returns the constant."""
        constant = self.field("constant")
        self.emit(
            "transpose",
            {
                "matrix": matrix.name,
                "zeta": zeta.spot(),
                "places": places,
                "out": out.spot(),
                "constant": constant.spot(),
            }
            | ({"block": self.block} if self.block else {}),
            [matrix, zeta],
            [out, constant],
        )
        return constant

    # The file

    def assign(self):
        """Goes backward through the lines and gives each to the sides that need what it writes."""
        needed = {"p": {}, "v": {}}  # buffer -> a later line that reads it
        for line in reversed(self.lines):
            line.who = ""
            for side, need in needed.items():
                reader = next((need[b] for b in line.writes if b in need), None)
                if reader or side in line.must:
                    assert side in line.can, (
                        f"side {side} runs {reader.op} at {reader.tag}, "
                        f"but can't run {line.op} at {line.tag}, which writes its input"
                    )
                    if line.op in ("send", "open", "tie") and side == "v":
                        need.pop(line.writes[0], None)
                    need.update(dict.fromkeys(line.reads[side], line))
                    line.who += side
        return [line for line in self.lines if line.who and line.op]

    def final_lines(self):
        for line in self.lines if not self.header.keys() & {"tape", "thin"} else ():
            (line.fields or {}).pop("clear", None)
        if self.packed_sizes is not None:
            return extra("plan.long.own").lines(self, self.packed_sizes)
        if self.owned:
            return [line for line in self.assign() if line.op != "drop"]
        lines = (
            with_recipes(
                self.assign(),
                self.recipes,
                self.cards,
                self.room,
                self.thrifty,
                *self.lean,
                nearest=self.nearest,
                stubborn=self.stubborn,
            )
            if self.recipes
            else self.assign()
        )
        return fetch_sooner(start_sooner(lines, self.sooner, self.long_read))

    def write_own(self, path, sizes=None):
        """After write(path), with 'owned' set: the same proof, as planned for the cards' memory."""
        extra("plan.long.own").write(self, path, sizes)

    def with_rooms(self):
        self.nothing = self.zero(self.field("nothing")).buffer

    def write(self, path):
        """With rooms, this is the model's program. The class's and the words go beside it, and the plan is used up."""
        if self.nothing:
            if self.beginning:
                self.showing = rooms.write_class(self, f"{path}.class", Line)
                assert self.toy or not self.showing, f"the class depends on the model: {[*self.showing][0]}"
                self.told.write(path)
                self.header["plan"] = plan_of(f"{path}.class")
            rooms.resolve(self, Line)
        declared = set()
        Path(f"{path}.own").unlink(missing_ok=True)
        for key, text in self.laid.items():
            with open(f"{path}.{key}.laid", "w") as file:
                file.write(text)
        with open(path, "w") as file:

            def put(item):
                file.write(json.dumps(item, separators=(",", ":"), default=lambda late: late()) + "\n")

            put(self.header | {"config": for_fetching(self.header["config"])} if self.once else self.header)
            for line in sorted(self.final_lines(), key=lambda line: line.client):
                for buffer in (*line.reads["p"], *line.reads["v"], *line.writes):
                    if buffer not in declared:
                        declared.add(buffer)
                        unfetched = line.fields.get("name") == "await" or buffer not in line.writes and "p" in line.who
                        assert not (
                            unfetched and self.header["name"] == "exact" and buffer.declaration().get("bf16")
                        ), f"{buffer.name} is never fetched"
                        put(buffer.declaration())
                assert (
                    line.who == "p" or "tenant" not in line.fields
                ), f"the verifier needs a tenant's {line.op} at {line.tag}"
                put(
                    {
                        "op": line.op,
                        "who": "c" if line.client else line.who,
                        "tag": line.tag,
                        **line.fields,
                        **self.uses(line),
                    }
                )

    def uses(self, line):
        """For plan/thin.py, which removes them."""
        if not self.header.keys() & {"tape", "thin"} or not (
            "v" in line.who or line.op in STRINGS and "first" in line.fields
        ):
            return {}
        return {"~r": [b.name for b in line.reads["v"]], "~w": [b.name for b in line.writes]}
