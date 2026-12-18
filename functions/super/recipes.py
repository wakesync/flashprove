# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A Function that notes, beside its rules, how each table and stored tensor is filled. model.py follows these recipes."""

import math
from bisect import bisect_right
from contextlib import contextmanager
from functools import cache
from types import SimpleNamespace

import numpy as np

from functions.ends.rules import largest_divisor
from plan.cuts import canonical
from plan.folds import substitute
from plan.function import Function, axes
from plan.rooms import masks_of
from plan.tensors import Leaf, Term, Virtual, flat, size, tensor

isqrt = np.frompyfunc(math.isqrt, 1, 1)


def split(name, n, *limits):
    """Axes that multiply to n. All but the first are as large as their limits allow."""
    parts = []
    for limit in reversed(limits):
        parts.insert(0, largest_divisor(n // math.prod(parts), limit))
    return flat(axes(**{f"{name}{i}": part for i, part in enumerate([n // math.prod(parts), *parts])}))


def piece_of(starts, values):
    return np.frompyfunc(lambda v: bisect_right(starts, v) - 1, 1, 1)(values)


def listed(values, index):
    return np.array(list(values), object)[index.astype(np.int64)]


def planes_of(fields, prefix=""):
    """{name: planes} for fields that may be gadgets."""
    planes = {}
    for name, field in getattr(fields, "fields", fields).items():
        planes |= {prefix + name: field} if isinstance(field, int) else planes_of(field, f"{prefix}{name}_")
    return planes


class Recorded(Function):
    def __init__(self, *args, **options):
        super().__init__(*args, **options)
        final_lines = self.program.final_lines
        self.program.final_lines = lambda: self.place_late_calls() or final_lines()
        self.recipes = []  # For each call: its roles, and steps (array, whether it is a table's, axes, inputs, fill).
        self.late_calls, self.tick_ends = [], set()  # The late calls' lines, with their roles; each tick's last line.
        self.whole_calls = (
            {}
        )  # Late calls that write all their roles in one run, and whether they may lack those with recipes.
        self.derived = (
            set()
        )  # Stored tensors that a copy works out for itself, so that they needn't last until the draw.

    @contextmanager
    def calling(self, name, scope, args=None, late=False, family="super", **reads):
        """All that is declared inside is written by one call, each under its own name as the role.
        A late call writes each role only when it is wanted, so it may run several times with some of its roles."""
        self.scope, self.writes, self.steps, self.afterwards = scope, {}, [], []
        yield
        with self.tag(scope.split("/")[-1]):
            self.call(f"{family}_{name}", {"recipe": len(self.recipes)} | (args or {}), reads, self.writes)
            for step in self.afterwards:
                step()
        if late:
            self.late_calls.append((self.program.lines[-1], self.calls[-1]))
        self.recipes.append((self.arrays(reads), self.arrays(self.writes), self.steps))

    def gate(self, t, first, a):
        """The call notes where a is negative, a word for each slot. No rule reads this. It only lets the prover read a tensor
        with a given definition from the table: as a form in which the planes from 'first' on count only where a has the given sign.
        """
        p, slots, made = self.program, size(t.slots), {}
        self.writes["signs"] = signs = p.planes(f"{self.scope}/signs", size(t.place), slots)
        self.steps.append((signs, True, t.axes, [a], lambda a: np.packbits(a < 0, -1, "little").view(np.uint32)))

        def values(out, planes, signs, width, form, negative, lazy=False):
            return p.values(
                out,
                planes,
                slots,
                [form.coefs.get(i, 0) for i in range(width)],
                form.c0,
                lazy,
                gate=(signs, first, negative),
            )

        def gated(name, definition, form, negative=False):
            x = Virtual(
                f"{self.scope}/{name}",
                definition,
                t.axes,
                self.plan and self.buffer(f"{self.scope}/{name}", "int", t.axes, digits=2),
            )
            if self.plan:
                x.lazy, made[x.array.buffer] = True, (form, negative)
                self.afterwards.append(lambda: values(x.array, t.planes, signs, t.width, form, negative, True))
            return x

        @cache
        def drawn_signs(copy):
            return p.copy(p.planes("signs", copy.places, slots), signs.take("place", copy.drawn))

        def drawn(copy, array):
            if array.buffer in made:
                return values(
                    p.ints("t", 2, i=copy.places * slots * 32),
                    copy.planes,
                    drawn_signs(copy),
                    copy.width,
                    *made[array.buffer],
                )

        t.copier = SimpleNamespace(fill=None, drawn=drawn)
        return gated

    def apart(self, roles, **reads):
        """These roles of the last late call get a run of their own, which reads only these things."""
        line, (name, args, others, writes) = self.late_calls.pop()
        for own, things in (False, others), (True, self.arrays(reads)):
            self.late_calls.append(
                (line, (name, args, things, {role: a for role, a in writes.items() if (role in roles) == own}))
            )

    def tick(self, *tables, **more):
        p, start = self.program, len(self.program.lines)
        super().tick(*tables, **more)
        for a in [
            a
            for copy in self.copies
            for (leaf, _), a in copy.leaves.items()
            if leaf in self.derived and copy.source in leaf.reads
        ]:
            p.lines[start:] = [line for line in p.lines[start:] if a.array.buffer not in line.writes]
            p.call(
                "super_digits",
                {},
                {"elements": self.evaluated(a.definition, a.axes, self.program.nothing)},
                {"out": a.array},
            )
        if self.plan:
            self.shrink_claims()
        self.tick_ends.add(self.program.lines[-1])

    def evaluated(self, a, axes, whole=True):
        """In a buffer of its own, which has just the entries that are live on these axes."""
        array = self.terms.evaluate(a, axes, unmet=whole)
        plain = (
            array.buffer.each == axes[0].is_card
            and array.buffer.n == array.size
            and masks_of(array.buffer.n) == masks_of(size(axes))
        )
        return array if plain or not whole else self.program.sum(self.buffer("scan/fold", "field", axes), array)

    def shrink_claims(self):
        """Small weights open last. A claim on a large tensor that reads only one of them goes on now, so that no large array waits."""
        for ((a, _), *others), claims in list(self.terms.terms.items()):
            if isinstance(a, Virtual) and not others and not a.reads.difference(self.commitments):
                for claim in self.terms.take(list(claims)):
                    self.terms.add(
                        self.program.note(
                            "shrunk", [self.shrunk(canonical(term)) for term in substitute(claim, 0)], claim=claim
                        )
                    )

    def shrunk(self, term):
        (w, on), *public = term.factors
        small = size(on) <= 2**12 and not any(x.reads for x, _ in public)
        return Term(1, ((w, on), self.terms.folder.evaluate([Term(term.coef, tuple(public))], on))) if small else term

    def place_late_calls(self):
        """From one tick's end to the next, a late call runs at most once: just before a role is first read there.
        It then writes all the roles that are first read in this stretch."""
        p, placed, first, stretch, late = self.program, [], {}, 0, dict(self.late_calls)

        def place(where, line):
            placed.append((where, line))
            for buffer in line.reads["p"]:
                first[buffer] = min(first.get(buffer, where), where)

        for i, line in enumerate(p.lines):
            if line not in late:
                place((stretch, i, 0), line)
            stretch += line in self.tick_ends
        for line, (name, args, reads, writes) in reversed(self.late_calls):
            wanted = {role: first[a.buffer] for role, a in writes.items() if a.buffer in first}
            if wanted and line in self.whole_calls:
                wanted = dict.fromkeys(writes, min(wanted.values()))
            for stretch in {where[0] for where in wanted.values()}:
                roles = [role for role, where in wanted.items() if where[0] == stretch]
                _, i, order = min(wanted[role] for role in roles)
                with p.tag(f"{p.lines[i].tag.split('/')[0]}/{line.tag.split('/', 1)[1]}"):
                    p.call(name, args, reads, {role: writes[role] for role in roles})
                    if self.whole_calls.get(line, True):
                        p.optional()
                place((stretch, i, order - 1), p.lines.pop())
        p.lines, self.late_calls = [line for _, line in sorted(placed, key=lambda item: item[0])], []

    def part(self, name, fields, place, slots, lanes, chunk=(), hashed=False, spare=0):
        self.writes[name] = t = self.table(
            f"{self.scope}/{name}", place, slots, lanes, planes_of(fields) | {"spare": spare}, chunk, hashed
        )
        if spare:
            t.never(t.spare, 1)
        return Part(self, t, fields)

    def store(self, name, a, axes, bits, alike=None):
        """If a reads what a late call writes, 'alike' has the same values from what is at hand."""
        self.writes[name] = stored = self.stored(f"{self.scope}/{name}", a, axes, bits // 8 + 1)
        self.steps.append((stored.array, False, flat(axes), [alike or a], lambda x: x))
        return stored

    def note(self, name, axes, *inputs, fill=lambda x: x, over=(), bits=None):
        """Numbers that a call leaves for later ones: a list, or an int buffer of so many bits. No rule may read them."""
        self.writes[name] = array = self.buffer(
            f"{self.scope}/{name}", "int" if bits else "list", axes, digits=bits and bits // 8 + 1
        )
        self.steps.append((array, False, flat((axes, over)), inputs, fill))
        return Leaf(name, flat(axes), array=array)


class Part:
    """Some fields of a table, as attributes. Calling it applies its gadget."""

    def __init__(self, F, table, gadget, prefix=""):
        self.F, self.table, self.gadget, self.prefix = F, table, gadget, prefix
        self.bit, self.never = table.bit, table.never
        self.rule, self.whole = (F.rule, F.whole) if table.hashed else (table.rule, table.whole)
        for name, field in getattr(gadget, "fields", gadget).items():
            setattr(
                self,
                name,
                getattr(table, prefix + name) if isinstance(field, int) else Part(F, table, field, f"{prefix}{name}_"),
            )

    def __call__(self, *args, **more):
        return self.gadget.apply(self, *args, **more)

    def planes(self, name):
        return [self.table.number([plane]) for plane in self.table.fields[self.prefix + name]]

    def store(self, name, a, bits):
        return self.F.store(name, a, self.table.axes, bits)

    def lay(self, fill, *inputs, over=()):
        """fill gets the inputs' values on the table's axes (and those in 'over'), and returns {field: values}."""
        self.F.steps.append(
            (
                self.table.planes,
                True,
                flat((self.table.axes, over)),
                list(map(tensor, inputs)),
                lambda *values: self.table.pack(self.spelled(fill(*values))),
            )
        )

    def spelled(self, values):
        fields = {}
        for name, x in values.items():
            part = getattr(self, name)
            fields |= part.spelled(part.gadget.fill(x)) if isinstance(part, Part) else {self.prefix + name: x}
        return fields

    def hold(self, name, a):
        """Lays a in this field."""
        self.lay(lambda x: {name: x}, a)
        self.rule(getattr(self, name) - a)
        return getattr(self, name)
