# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Axes with a public room and a model's live size (spec/HIDING.md, section 6). One plan gives the class's program and the model's."""

import json
from collections import Counter
from functools import cache, cached_property
from math import gcd, prod

from plan.named import tagged


class Mask:
    """The vector of 'live' ones on 'room' entries. 'words' gives its array in a program."""

    made = {}  # by the name of their words

    def __init__(self, name, room, live, unit=None, step=0):
        """With a unit, entry i is the unit's entry step x i."""
        assert 0 <= live <= room, f"{name} has room for {room}, not {live}"
        self.name, self.room, self.live, self.unit, self.step = name, room, live, unit, step
        self.made["mask/" + name] = self

    def __eq__(self, other):
        return vars(self) == vars(other)

    def __hash__(self):
        return hash(self.name)

    def form(self):
        return [self.name, self.room, self.unit and self.unit.form(), self.step]

    @staticmethod
    def of(told, name, room, unit, step):
        unit = unit and Mask.of(told, *unit)
        live = int(told.runs["mask/" + name].sum()) if not unit else -(-unit.live // step) if step else room * unit.live
        return Mask(name, room, live, unit, step)

    def words(self, program):
        if self.unit:
            return self.unit.words(program).substitute("i", i=(self.room, self.step))
        return program.words("mask/" + self.name, [1] * self.live + [0] * (self.room - self.live), 1, i=self.room)


class Size(int):
    """Its value is the room's, by which the planner decides. Arithmetic carries the live and the usual value along.
    A product of axes' sizes has parts, slowest first: (masks, room, live)."""

    def __new__(cls, room, live, usual=None, parts=None):
        self = super().__new__(cls, room)
        self.live, self.usual, self.parts = live, room if usual is None else usual, parts
        return self

    @cached_property
    def masks(self):
        return frozenset().union(*(masks for masks, *_ in self.parts or ()))

    @property
    def numerator(self):
        if is_roomy(self):
            raise ValueError("a size with a room is no number")
        return int(self)

    def __array_ufunc__(self, step, how, *inputs, **more):
        if is_roomy(self):
            raise ValueError("a size with a room is no number")
        return getattr(step, how)(*(int(x) if isinstance(x, Size) else x for x in inputs), **more)

    def __getnewargs__(self):
        return int(self), self.live, self.usual, self.parts

    def __mul__(self, other):
        if not isinstance(other, int):
            return NotImplemented
        return Size(
            int(self) * int(other),
            self.live * alive(other),
            self.usual * usual(other),
            joined(parts_of(self), parts_of(other)),
        )

    def __rmul__(self, other):
        if not isinstance(other, int):
            return NotImplemented
        return Size(
            int(other) * int(self),
            alive(other) * self.live,
            usual(other) * self.usual,
            joined(parts_of(other), parts_of(self)),
        )

    def __floordiv__(self, other):
        parts = None
        if not (is_roomy(self) or is_roomy(other)):
            return fixed(int(self) // int(other))
        if type(other) is int and self.parts and other > 0 and not self.parts[-1][0] and self.parts[-1][1] % other == 0:
            parts = joined(self.parts[:-1], parts_of(self.parts[-1][1] // other))
        elif type(other) is int and other == 1:
            parts = self.parts
        return Size(int(self) // int(other), self.live // (alive(other) or 1), self.usual // usual(other), parts)

    def __neg__(self):
        return Size(-int(self), -self.live, -self.usual) if is_roomy(self) else fixed(-int(self))

    def __divmod__(self, other):
        return self // other, self % other


def carried(name):
    def forward(a, b):
        if not isinstance(b, int):
            return NotImplemented
        f = getattr(int, name)
        if not (is_roomy(a) or is_roomy(b)) and (alive(a), alive(b)) == (a, b):
            return fixed(f(int(a), int(b)))
        return Size(
            f(int(a), int(b)), f(alive(a), alive(b) or name in ("__mod__", "__floordiv__")), f(usual(a), usual(b))
        )

    return forward, lambda a, b: forward(b, a)


for name in "add", "sub", "mod", "lshift", "rshift":
    forward, backward = carried(f"__{name}__")
    setattr(Size, f"__{name}__", forward)
    setattr(Size, f"__r{name}__", backward)
Size.__rfloordiv__ = carried("__floordiv__")[1]


def plain(name):
    def only(a, *others):
        if is_roomy(a):
            raise ValueError("a size with a room is no number")
        return getattr(int, name)(a, *others)

    return only


for name in "pow abs pos and or xor invert round trunc floor ceil rpow rand ror rxor".split():
    setattr(Size, f"__{name}__", plain(f"__{name}__"))
Size.real = Size.numerator
Size.conjugate = plain("conjugate")


def alive(n):
    return n.live if isinstance(n, Size) else n


def usual(n):
    return n.usual if isinstance(n, Size) else n


def parts_of(n):
    return n.parts if isinstance(n, Size) else ((frozenset(), int(n), int(n)),) * (n != 1)


def joined(a, b):
    if a is None or b is None:
        return None
    if a and b and not a[-1][0] and not b[0][0]:
        n = a[-1][1] * b[0][1]
        return (*a[:-1], (frozenset(), n, n), *b[1:])
    return (*a, *b)


def roomy(name, room, live=None, usual=None, like=None):
    """The size of an axis with a room. If it is like a size with room 1, all of it is live or none."""
    (unit,) = masks_of(like) if like else [None]
    assert not unit or unit.room == 1, f"{name} can only be like a switch"
    live = room * unit.live if unit else live
    return Size(room, live, usual, ((frozenset([Mask(name, room, live, unit)]), room, live),))


@cache
def coarser(mask, k):
    return Mask(f"{mask.name}/{k}", -(-mask.room // k), -(-mask.live // k), mask, k)


def coarse(n, k):
    """The size of the axis that counts runs of k entries."""
    if not is_roomy(n):
        return -(-n // k)
    [(masks, *_)], sizes = n.parts, [-(-x // k) for x in (int(n), n.live, n.usual)]
    return Size(*sizes, ((frozenset(coarser(mask, k) for mask in masks), *sizes[:2]),))


def solid(n):
    """A size that both programs share, of a buffer that the model's program lays out by live sizes."""
    return Size(alive(n), alive(n))


def fixed(n):
    """A size without a room. Live sizes may index a buffer that has it."""
    return Size(n, n, n, parts_of(int(n)))


def piece_of(part):
    return Size(part[1], part[2], parts=(part,)) if part[0] else part[1]


def solid_axes(array):
    return array.but(axes={a: solid(n) if is_roomy(n) else n for a, n in array.axes.items()})


def flat(program, array, axis):
    """Its live entries on one axis, for layouts that go by live sizes."""
    if not is_roomy(array.size):
        return array.reshape(**{axis: array.size})
    made = program.copy(tuple(array.axes), array)
    return made.but(axes={axis: solid(made.size)}, strides={axis: 1})


def common(*numbers):
    """The greatest common divisor."""
    if not any(isinstance(n, Size) for n in numbers):
        return gcd(*numbers)
    return Size(gcd(*map(int, numbers)), gcd(*map(alive, numbers)) or 1)


def masks_of(n):
    return n.masks if isinstance(n, Size) else frozenset()


spoiled = {}  # by buffer, the masks past which a line may have written


def held_by(buffer):
    """The masks past which it is 0."""
    return masks_of(buffer.n) - spoiled.get(buffer, frozenset())


def written(op, fields, reads, buffer):
    had = set().union(*(held_by(a.buffers()[0]) for a in reads)) if op in ("sum", "copy") else set()
    kept = had if op == "copy" else set().union(*map(masks_of, fields["dims"])) if op == "sum" else set()
    off = {m.unit or m for m in had | kept if (m.unit or m).room == 1}
    if lost := {m for m in held_by(buffer) - kept if (m.unit or m) not in off}:
        spoiled[buffer] = spoiled.get(buffer, frozenset()) | lost


def misplaced(array, sizes):
    """Whether one of these axes has a mask that the array's buffer has along another."""
    if not (held := masks_of(array.buffer.n)):
        return False
    at, step = set(), 1
    for masks, room, _ in reversed(array.buffer.n.parts):
        at, step = (
            at | {(m, step, room) for m in masks if not (array.offset // step % room or array.card // step % room)},
            step * room,
        )
    return any(
        (m.unit or m).room > 1 and (m, int(array.strides.get(a, 0)), int(n)) not in at
        for a, n in sizes.items()
        for m in masks_of(n) & held
    )


def switches(sizes):
    """The masks with room 1 that switch these sizes off."""
    return {m.unit or m for n in sizes for m in masks_of(n) if (m.unit or m).room == 1}


def switched_by(unit, room):
    return Size(
        room,
        room * unit.live,
        room,
        ((frozenset([Mask(f"{unit.name}/{room}", room, room * unit.live, unit)]), room, room * unit.live),),
    )


def told_apart(x):
    """A key that also names the masks of all sizes."""
    if isinstance(x, dict):
        return repr([(key, told_apart(value)) for key, value in x.items()])
    if isinstance(x, (list, tuple)):
        return repr(list(map(told_apart, x)))
    return repr((int(x), sorted(m.name for m in masks_of(x)), x.parts is None and id(x))) if is_roomy(x) else repr(x)


def is_roomy(n):
    return isinstance(n, Size) and (int(n) != n.live if n.parts is None else bool(masks_of(n)))


def partwise(a, b, masks, live):
    assert int(a) == int(b), f"two sizes, {a} and {b}"
    if not (isinstance(a, Size) and isinstance(b, Size)) and type(a) is type(b) or a is b:
        return a
    x, y = parts_of(a), parts_of(b)
    if x is None or y is None or [r for _, r, _ in x] != [r for _, r, _ in y]:
        plain = [n for n in (a, b) if not is_roomy(n)]
        if not plain and (alive(a) != alive(b) or masks_of(a) != masks_of(b)):
            raise ValueError("sizes of unlike make")
        return (plain[0] if live is max else b if plain[0] is a else a) if plain else a
    parts = []
    for (m, room, n), (m2, _, n2) in zip(x, y):
        both = masks(m, m2)
        parts.append((both, room, min((mask.live for mask in both), default=room)))
    return Size(int(a), prod(n for *_, n in parts), min(usual(a), usual(b)), tuple(parts))


def meet(a, b):
    """Where a product can differ from 0."""
    return partwise(a, b, frozenset.union, min)


def join(a, b):
    """Where a sum can."""
    return partwise(a, b, frozenset.intersection, max)


# The model's program


def resolved(x):
    if isinstance(x, Size):
        return x.live
    if isinstance(x, dict):
        return {key: resolved(value) for key, value in x.items()}
    if isinstance(x, (list, tuple)):
        return type(x)(map(resolved, x))
    return (lambda: resolved(x())) if callable(x) else x


def buffers_in(x):
    if isinstance(x, dict):
        return set().union({x["b"]} if isinstance(x.get("b"), str) else set(), *map(buffers_in, x.values()))
    return set().union(*map(buffers_in, x)) if isinstance(x, (list, tuple)) else set()


def empty_summand(summand, zero, empty):
    """It is 0, but its masked operands still have their values."""
    dims, inputs = summand["dims"], summand["in"]
    linear = sum(x["pow"] for x in inputs if x["secret"]) == 1
    kept = [
        x
        for x in inputs
        if x["secret"]
        and not linear
        and x["b"] not in empty
        and all(alive(dim["n"]) for dim, s in zip(dims, x["s"]) if s)
    ]
    had = [d for d in range(len(dims)) if any(x["s"][d] for x in kept)]
    nothing = {"b": zero, "s": [0] * len(had), "secret": False, "pow": 1}
    secrets = [
        (
            x | {"s": [x["s"][d] for d in had]}
            if any(x is y for y in kept)
            else nothing | {"secret": True, "pow": x["pow"]}
        )
        for x in inputs
        if x["secret"]
    ]
    return {"dims": [dims[d] for d in had], "in": [nothing, *secrets]}


def places(table):
    return prod(alive(table.get(key, 1)) for key in ("places", "J1", "A", "J2"))


def without_empty_claims(program, line, make):
    """A claim whose weights on a are empty has row values 0. Returns the lines that must go before."""
    empty, before, named = (
        {b.name for b in line.reads["p"] if b.n is not None and not alive(b.n)},
        [],
        {b.name: b for b in line.reads["p"] + line.writes},
    )
    for table in line.fields.get("tables", [line.fields]):
        kept = [i for i, claim in enumerate(table["claims"]) if claim["wa"]["b"] not in empty]
        if len(kept) == len(table["claims"]):
            continue
        if line.op == "gram":
            n = alive(table["J1"]) * alive(table["J2"]) * table["R"]
            before += [
                make(
                    "sum",
                    {"dims": [n], "out": claim["z"] | {"s": [1]}, "in": [], "scale": 0, "add": False},
                    [],
                    [named[claim["z"]["b"]]],
                )
                for i, claim in enumerate(table["claims"])
                if i not in kept
            ]
        else:
            mix, old = program.field("mix", i=1 + len(kept)), table["mix"]
            before += [
                make(
                    "copy",
                    {
                        "dims": [1],
                        "out": {"b": mix.buffer.name, "o": k, "s": [1]},
                        "in": old | {"o": old.get("o", 0) + i, "s": [1]},
                    },
                    [named[old["b"]]],
                    [mix.buffer],
                )
                for k, i in enumerate([0, *(i + 1 for i in kept)])
            ]
            table["mix"] = mix.start()
            line.reads["p"].append(mix.buffer)
        table["claims"] = [table["claims"][i] for i in kept]
    names = buffers_in(line.fields)
    line.reads = {side: [b for b in reads if b.name in names] for side, reads in line.reads.items()}
    return before


def for_model(program, line, make):
    """The lines that take this one's place. make(op, fields, reads, writes) makes another like it."""
    op, fields = line.op, line.fields
    if op in ("sum", "copy", "index"):
        dims, own, before = fields["dims"], fields.pop("own", None), []
        if any(b.n is not None and not alive(b.n) for b in line.reads["p"]):
            if op == "index" and prod(map(int, dims)) == int(
                line.writes[0].n
            ):  # It is as empty as the list that it reads.
                line.writes[0].n = Size(int(line.writes[0].n), 0)
            own, dims = own or [d if s else 0 for d, s in zip(dims, fields["out"]["s"])], [0] * len(dims)
        if own and any(n and not alive(n) for n in own) or not any(alive(b.n) for b in line.writes):
            return []
        if (
            own
            and not fields.get("add")
            and any(alive(n) > alive(d) for n, d in zip(own, dims) if n)
            or op == "sum"
            and not fields["add"]
            and 0 in map(alive, dims)
        ):
            own = own or [0] * len(dims)
            kept = [d for d, n in enumerate(own) if n]
            if all(alive(own[d]) for d in kept) and (op == "sum" or all(map(alive, dims))):
                assert op == "sum", f"a {op} at {line.tag} leaves entries undefined"
                out = {**fields["out"], "s": [fields["out"]["s"][d] for d in kept] or [0]}
                assert "l" not in out
                before = [
                    make(
                        "sum",
                        {"dims": [own[d] for d in kept] or [1], "out": out, "in": [], "scale": 0, "add": False},
                        [],
                        line.writes,
                    )
                ]
            fields |= {"add": True} if op == "sum" else {}
        return before + [line] * all(map(alive, dims))
    if op == "sumcheck":
        empty = {b.name for b in line.reads["p"] if not alive(b.n)}
        for i, summand in enumerate(fields["summands"]):
            if not all(alive(dim["n"]) for dim in summand["dims"]) or empty & buffers_in(summand):
                summand = fields["summands"][i] = empty_summand(summand, program.nothing.name, empty)
            for dim in (
                dim for dim in summand["dims"] if (dim["n"] - 1).bit_length() != (alive(dim["n"]) - 1).bit_length()
            ):
                dim["bits"] = (dim["n"] - 1).bit_length()
        names = buffers_in(fields)
        line.reads = {
            side: [b for b in [*reads, program.nothing] if b.name in names] for side, reads in line.reads.items()
        }
        return [line]
    if op in ("sums", "lanes", "bitproduct"):
        gone = {b.name for b in line.reads["p"] if b.kind == "planes" and not alive(b.n)}
        fields["tables"] = [
            t
            for t in fields["tables"]
            if (t["planes"] if op == "bitproduct" else t["planes"]["b"]) not in gone and places(t)
        ]
        if op == "lanes":
            return [*without_empty_claims(program, line, make), line]
    elif op == "call" and fields["name"] not in ("fetch", "await"):
        if alive(fields["args"].get("slots")) == 0:
            return []
        gone = {b.name for b in line.reads["p"] + line.writes if b.n is not None and not alive(b.n)}
        fields["bufs"] = {role: name for role, name in fields["bufs"].items() if name not in gone}
        fields["writes"] = [role for role in fields["writes"] if role in fields["bufs"]]
        if "coded" in fields:
            fields["coded"] = {role: x for role, x in fields["coded"].items() if role in fields["bufs"]}
    if (
        line.writes
        and all(b.n is not None and not alive(b.n) for b in line.writes)
        or op == "drop"
        and not alive(fields["buffer"].n)
    ):
        return []
    if (
        op in ("bitsum", "subsets", "count", "raise", "ring")
        and any(not alive(b.n) for b in line.reads["p"])
        or op in ("gram", "values", "formula", "lanefolds")
        and not places(fields)
    ):
        return []
    if op == "ring" and not alive(fields["rows"]):
        return []
    if op == "gram":
        return [*without_empty_claims(program, line, make), line]
    line.reads = {side: [b for b in reads if b.n is None or alive(b.n)] for side, reads in line.reads.items()}
    line.writes = [b for b in line.writes if b.n is None or alive(b.n)]
    return [line]


# The class's program


def widened(view, d, sizes):
    """The view, once dim d is cut into dims of these sizes."""
    steps = [view["s"][d] * prod(sizes[i + 1 :]) for i in range(len(sizes))]
    return (
        view
        | {"s": [*view["s"][:d], *steps, *view["s"][d + 1 :]]}
        | ({"l": widened(view["l"], d, sizes)} if "l" in view else {})
    )


def shows(x):
    if isinstance(x, dict):
        return any(shows(value) for key, value in x.items() if key not in ("s", "o", "c", "ls", "secret"))
    return any(map(shows, x)) if isinstance(x, (list, tuple)) else is_roomy(x) and int(x) != x.live


def spot(mask, view, step):
    """The mask along this stride, from where the view starts."""
    return mask, step, *(step and int(view.get(key, 0)) // step % mask.room for key in "oc")


def apart(view, dims, d, mask, cards):
    """Whether the view moves along dim d, and nothing else moves it there. Lists and cards can't pass a switch."""
    step, steps = int(view["s"][d]), [(int(s), int(n)) for e, (s, n) in enumerate(zip(view["s"], dims)) if e != d]
    if step > 0 and (mask.unit or mask).room > 1:
        steps.append((int(view.get("c", 0)) % step, cards))
        if int(view.get("ls", 0)) % (step * int(dims[d])):
            return False
    return step > 0 and int(view.get("o", 0)) % step + sum(s % (step * int(dims[d])) * (n - 1) for s, n in steps) < step


class ClassWriter:
    """Puts the masks in. A buffer is clean of a mask along a stride if all its writers had the mask there."""

    def __init__(self, program, make):
        self.p, self.make, self.clean, self.lines, self.arrays = program, make, {}, [], {}
        self.named = {}
        self.open = Counter()  # what still depends on the model

    def array(self, mask):
        assert self.named.setdefault(mask.name, mask) == mask, f"two masks are named {mask.name}"
        if mask not in self.arrays and mask.unit:
            unit, out = self.array(mask.unit), self.p.field("mask", i=mask.room)
            self.lines.append(
                self.make(
                    "sum",
                    {
                        "dims": [mask.room],
                        "out": out.start() | {"s": [1]},
                        "in": [unit.start() | {"s": [mask.step]}],
                        "scale": 1,
                        "add": False,
                    },
                    [unit.buffer],
                    [out.buffer],
                )
            )
            self.arrays[mask] = out
        if mask not in self.arrays:
            self.arrays[mask] = mask.words(self.p)
            words = self.p.lines.pop()
            self.lines.append(self.make("words", words.fields, [], words.writes))
        return self.arrays[mask]

    def is_clean(self, view, d, mask, within=1):
        """The dim may count so many entries within each of the mask's."""
        return spot(mask, view, int(view["s"][d]) * within) in self.clean.get(view["b"], ())

    def masked(self, line, dims, out, inputs, fields):
        masks = []
        for d in reversed(range(len(dims))):
            if is_roomy(n := dims[d]):
                if not n.parts:
                    self.open[f"{line.op} at {line.tag}: a dim depends on the model"] += 1
                    continue
                sizes = [room for _, room, _ in n.parts]
                out, inputs = widened(out, d, sizes), [widened(x, d, sizes) for x in inputs]
                masks = [(mask, e + len(sizes) - 1) for mask, e in masks] + [
                    (mask, d + i) for i, (own, *_) in enumerate(n.parts) for mask in own
                ]
                dims = [*dims[:d], *sizes, *dims[d + 1 :]]
        kept, reads = {
            spot(mask, out, int(out["s"][d])) for mask, d in masks if apart(out, dims, d, mask, self.p.cards)
        }, []
        for mask, d in sorted(masks, key=lambda x: (x[0].name, x[1])):
            if not any(self.is_clean(x, d, mask) and apart(x, dims, d, mask, self.p.cards) for x in inputs):
                reads.append(array := self.array(mask))
                inputs.append(array.start() | {"s": [int(e == d) for e in range(len(dims))]})
        while len(inputs) > 6:  # The last two become one input.
            a, b, each = (
                inputs.pop(),
                inputs.pop(),
                {x.name for x in (*line.reads["v"], *(y.buffer for y in reads)) if x.each},
            )
            if "l" in a | b:
                raise ValueError(f"a sum at {line.tag} has too many inputs for its list")
            on = [d for d in range(len(dims)) if a["s"][d] or b["s"][d]]
            both = self.p.field("masks", any(x.get("c") or x["b"] in each for x in (a, b)), i=prod(dims[d] for d in on))
            steps = {d: prod(dims[e] for e in on if e > d) for d in on}
            pick = lambda x: x | {"s": [x["s"][d] for d in on]}
            self.lines.append(
                self.make(
                    "sum",
                    {
                        "dims": [dims[d] for d in on],
                        "out": both.start() | {"s": list(steps.values())},
                        "in": [pick(a), pick(b)],
                        "scale": 1,
                        "add": False,
                    },
                    [*(a.buffer for a in reads), *line.reads["v"]],
                    [both.buffer],
                )
            )
            inputs.append(both.start() | {"s": [steps.get(d, 0) for d in range(len(dims))]})
            reads.append(both)
        self.clean[out["b"]] = self.clean[out["b"]] & kept if out["b"] in self.clean else kept
        return fields | {"dims": dims, "out": out, "in": inputs}, [a.buffer for a in reads]

    def summand(self, line, summand):
        dims, reads = [dim["n"] for dim in summand["dims"]], []
        for n in filter(is_roomy, dims):
            if not n.parts or masks_of(Size(0, 0, 0, n.parts[1:])):
                self.open[f"sumcheck at {line.tag}: a dim's live part isn't a run"] += 1
        missing = {mask for n in dims for mask in masks_of(n)}
        missing |= {mask for name in buffers_in(summand) for mask in masks_of(self.read[name].n) if mask.room == 1}
        for i, x in enumerate(summand["in"]):
            on = [d for d in range(len(dims)) if x["s"][d]]
            if not x["secret"] and (masks := {mask for d in on for mask in masks_of(dims[d])}):
                missing -= masks
                if not all(
                    self.is_clean(x, d, mask, int(dims[d]) // mask.room)
                    and ((mask.unit or mask).room == 1 or apart(x, dims, d, mask, self.p.cards))
                    for d in on
                    for mask in masks_of(dims[d])
                ):
                    summand["in"][i], made = self.cleaned(line, x, on, dims)
                    reads.append(made)
        if missing and sum(x["pow"] for x in summand["in"] if x["secret"]) > 1:  # An empty product's weight must be 0.
            switch = self.p.field("switch")
            firsts = [self.array(mask) for mask in sorted(missing, key=lambda mask: mask.name)]
            self.lines.append(
                self.make(
                    "sum",
                    {
                        "dims": [1],
                        "out": switch.start() | {"s": [0]},
                        "in": [a.start() | {"s": [0]} for a in firsts],
                        "scale": 1,
                        "add": False,
                    },
                    [a.buffer for a in firsts],
                    [switch.buffer],
                )
            )
            summand["in"].insert(0, switch.start() | {"s": [0] * len(dims), "secret": False, "pow": 1})
            reads.append(switch.buffer)
        return reads

    def cleaned(self, line, x, on, dims):
        source = self.read[x["b"]]
        each = bool(source.each or x.get("c"))
        made = self.p.field("masked", each, i=prod(int(dims[d]) for d in on))
        steps = {d: prod(int(dims[e]) for e in on if e > d) for d in on}
        plain = {key: x[key] for key in "boc" if key in x} | {"s": [x["s"][d] for d in on]}
        fields, reads = self.masked(
            line, [dims[d] for d in on], made.start() | {"s": list(steps.values())}, [plain], {"scale": 1, "add": False}
        )
        self.lines.append(self.make("sum", fields, [source, *reads], [made.buffer]))
        return (
            made.start() | {"s": [steps.get(d, 0) for d in range(len(dims))], "secret": False, "pow": x["pow"]},
            made.buffer,
        )

    def take(self, line):
        self.read = {b.name: b for reads in line.reads.values() for b in reads}
        fields, reads = {key: x for key, x in line.fields.items() if key != "own"}, []
        if line.op == "sum":
            fields, reads = self.masked(line, fields["dims"], fields["out"], list(fields["in"]), fields)
        elif line.op == "sumcheck":
            fields["summands"] = [s | {"in": list(s["in"])} for s in fields["summands"]]
            reads = [b for s in fields["summands"] for b in self.summand(line, s)] + line.reads["p"]
            del fields["degree"]
        elif line.op != "zero":
            if line.op == "lanes":
                fields["tables"] = []
            if "parts" in fields:
                fields["parts"] = [{key: x for key, x in part.items() if key != "blocks"} for part in fields["parts"]]
            if shows(fields) and not (
                line.op in ("copy", "index")
                and all(n.parts for n in fields["dims"] if is_roomy(n))
                and not shows([(x["div"], x["mod"]) for x in fields["in"] if line.op == "index"])
            ):
                self.open[f"{line.op} at {line.tag}: a size depends on the model"] += 1
            self.clean |= {b.name: set() for b in line.writes}
        self.lines.append(self.make(line.op, fields, [*line.reads["v"], *reads], line.writes))


def maker(kind, like):
    def make(op, fields, reads, writes):
        line = kind()
        line.op, line.fields, line.tag, line.reads, line.writes = (
            op,
            fields,
            like.tag,
            {"p": list(reads), "v": list(reads)},
            list(writes),
        )
        line.who = "v" if "v" in getattr(like, "who", "v") or op != like.op else "p"
        line.can, line.must, line.client = (
            like.can if op == like.op else "pv",
            like.must if op == like.op else "",
            like.client,
        )
        return line

    return make


def write_class(program, path, kind):
    writer, declared = ClassWriter(program, None), set()
    for line in program.lines if not program.header.keys() & {"tape", "thin"} else ():
        (line.fields or {}).pop("clear", None)
    every, program.lines = program.lines, [line for line in program.lines if getattr(line, "side", None) != "model"]
    for line in sorted(
        (line for line in program.assign() if "v" in line.who or program.uses(line)), key=lambda line: line.client
    ):
        writer.make = maker(kind, line)
        writer.take(line)
    program.lines = every
    for buffer, mask in program.trusted:
        clean, step = writer.clean.get(buffer.name), 1
        for masks, room, _ in reversed(buffer.n.parts) if clean is not None else ():
            off = (mask.unit or mask).room == 1 and (mask.unit or mask) in {m.unit or m for m, *_ in clean}
            if mask in masks and not off and (mask, step, 0, 0) not in clean:
                raise ValueError(f"{buffer.name} isn't 0 past its mask {mask.name}")
            step *= room
    assert program.told.framed or program.toy or not program.told.room, "the frame must name the words"
    if program.told.framed:
        header, words = program.header, program.told.numbering(program.once)
        header["form"] = f"{header.get('form', '')}, words {words}"
        if not program.laid:  # The kernel's layout has the words' places.
            header["model"] = header["model"][:-64] + tagged((header["model"][-64:] + words).encode())
    with open(path, "w") as file:

        def put(item):
            file.write(json.dumps(item, separators=(",", ":"), default=lambda late: late()) + "\n")

        put(
            {key: x for key, x in program.header.items() if key != "config"}
            | {"config": program.header.get("public", {})}
        )
        for line in writer.lines:
            for buffer in (*line.reads["v"], *line.writes):
                if buffer not in declared:
                    declared.add(buffer)
                    put(buffer.declaration())
            put(
                {
                    "op": line.op,
                    "who": "c" if line.client else line.who,
                    "tag": line.tag,
                    **line.fields,
                    **program.uses(line),
                }
            )
    return writer.open


def deal_rows(program, sumcheck, weights, mine, total, share, width, cards):
    """Card k holds and fills the k-th share of both tables' rows."""
    for line in program.lines:
        if line.op in ("sum", "copy") and line.writes[0] in (weights, mine):
            fields, (k, at) = line.fields, divmod(line.fields["out"].get("o", 0), share * width)
            given = [fields["in"]] if line.op == "copy" else fields["in"][: -1 if line.writes[0] is mine else None]
            line.op, fields["out"]["o"] = "sum", at
            fields |= {"in": [*given, cards[k].view(fields["dims"])], "scale": fields.get("scale", 1), "add": True}
            for reads in line.reads.values():
                reads.append(cards[k].buffer)
    [summand] = sumcheck.fields["summands"]
    summand["dims"][0]["n"], summand["in"][1]["b"] = share, mine.name
    sumcheck.reads["p"] = [mine if b is total else b for b in sumcheck.reads["p"]]
    weights.n = mine.n = share * width
    weights.each = True


def resolve(program, kind):
    """Turns the plan into the model's program."""

    def live(line):
        made = for_model(program, line, maker(kind, line)) if line.op else [line]
        for x in (x for x in made if x.fields):
            x.fields = resolved({key: value for key, value in x.fields.items() if key != "own"})
        return made

    recipes, buffers = {id(line): line for line, _ in program.recipes.values()}, set()
    outside = recipes.keys() - set(map(id, program.lines))
    program.lines = [x for line in program.lines if getattr(line, "side", None) != "class" for x in live(line)]
    kept = {key for key in outside if live(recipes[key])} | set(map(id, program.lines))
    program.recipes = {b: x for b, x in program.recipes.items() if id(x[0]) in kept and alive(b.n)}
    for line in [*program.lines, *recipes.values()]:
        line.then = [x for other in getattr(line, "then", ()) for x in live(other)]
        buffers.update(*line.reads.values(), line.writes)
    for buffer in buffers:
        buffer.n, buffer.digits = alive(buffer.n), alive(buffer.digits)
    for buffer, n in (getattr(program, "short", None) or {}).items():
        buffer.whole, buffer.n = alive(buffer.n), n
    program.header["config"] = resolved(program.header["config"])
    hasattr(program, "dealt_rows") and deal_rows(program, *program.dealt_rows)
    from plan.zeros import without_zeros

    without_zeros(program)
    program.nothing = None
