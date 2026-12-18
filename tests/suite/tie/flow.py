# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Data flow through the prover's lines (spec/MACHINE.md, LONG.md).

An atom names the entry of a secret stream that a buffer's entry is, and its rest is the level of what was added to it.
A level is an upper bound on what an entry may depend on. A buffer has none (0), a number, or an array by card and block, with the blocks' length.
"""

from math import prod

import numpy as np
from numpy.lib.stride_tricks import as_strided

LONG, LARGE = 1 << 23, 1 << 25  # buffers and views that aren't followed entry by entry
BIT, LATE, KEPT = 1 << 62, 1 << 61, 1 << 60  # a bit of an entry, eleven words as one number, a kept row's pad
ENTRY = (1 << 36) - 1
NO_BUFFERS = "tag", "op", "who", "data", "args", "name", "cuts", "s", "dims", "forms", "coefs"


def lg(n):
    return (n - 1).bit_length()


def names(x, buffers):
    """The buffers that a line, or a part of one, names."""
    if isinstance(x, dict):
        for key, y in x.items():
            if key not in NO_BUFFERS:
                yield from names(y, buffers)
    elif isinstance(x, list):
        for y in x:
            yield from names(y, buffers)
    elif isinstance(x, str) and x in buffers:
        yield x


def atom(stream, card, entry):
    return (stream << 40) + (card << 36) + entry


def split(atom):
    return atom >> 40 & (1 << 20) - 1, atom >> 36 & 15, atom & ENTRY


def higher(a, b):
    return max(a, b) if type(a) is type(b) is int else np.maximum(a, b)


class Flow:
    def __init__(self, cards, buffers, levels=False):
        self.cards, self.buffers, self.levels = cards, buffers, levels
        self.level, self.atom, self.rest, self.far_atom, self.const = {}, {}, {}, {}, {}

    def rows(self, b):
        return self.cards if self.buffers[b].get("each") else 1

    def long(self, b):
        return self.rows(b) * self.buffers[b]["n"] > LONG

    def drop(self, b):
        for found in self.level, self.atom, self.rest, self.far_atom:
            found.pop(b, None)

    def forget(self, b, low, high, c):
        if b in self.far_atom:
            self.far_atom[b] = {
                k: a for k, a in self.far_atom[b].items() if not low + c * k[0] <= k[1] < high + c * k[0]
            }

    def index(self, v, dims):
        steps = sum(t * i for t, i in zip(v["s"], np.indices(dims, sparse=True))) + np.zeros(dims, np.int64)
        return np.add.outer(np.arange(self.cards) * v.get("c", 0), v.get("o", 0) + steps).reshape(self.cards, -1)

    def note_far(self, x, atoms):
        """Atoms in a long buffer, of which only the places are compared."""
        cards, at = atoms.nonzero()
        places = zip(cards.tolist(), self.index(x["out"], x["dims"])[cards, at].tolist())
        self.far_atom.setdefault(x["out"]["b"], {}).update(zip(places, atoms[cards, at].tolist()))

    def dense(self, b):
        x = self.level.get(b, 0)
        if type(x) is not tuple:
            n, block = self.buffers[b]["n"], 1
            while self.rows(b) * -(-n // block) > LONG:
                block *= 2
            if block > 1:
                block *= 8
            x = self.level[b] = np.full((self.rows(b), -(-n // block)), x, np.int32), block
        return x

    def span(self, v, dims):
        low = v.get("o", 0) + sum(min(0, t * (n - 1)) for t, n in zip(v.get("s", ()), dims))
        high = v.get("o", 0) + sum(max(0, t * (n - 1)) for t, n in zip(v.get("s", ()), dims))
        return low, high + 1

    def read_run(self, b, low=0, high=None, c=0):
        """The highest level in a run of entries, on any card."""
        x = self.level.get(b, 0)
        if type(x) is not tuple:
            return x
        a, block = x
        n = self.buffers[b]["n"]
        high = n if high is None else high
        if high <= low:
            return 0
        blocks = lambda k: slice(max(low + c * k, 0) // block, (min(high + c * k, n) - 1) // block + 1)
        if not c:
            return int(a[:, blocks(0)].max(initial=0))
        return max(int(a[k % len(a), blocks(k)].max(initial=0)) for k in range(self.cards))

    def read(self, v, n=None):
        if isinstance(v, str):
            return self.read_run(v)
        o = v.get("o", 0)
        return self.read_run(v["b"], o, None if n is None else o + n, v.get("c", 0))

    def strided(self, a, v, dims):
        """The array a (card, entry) on (card, dims), with length 1 where the view doesn't move."""
        each, c, steps = len(a) > 1, v.get("c", 0), v.get("s", ())
        shape = [self.cards if each or c else 1] + [n if t else 1 for t, n in zip(steps, dims)]
        return as_strided(
            a.reshape(-1)[v.get("o", 0) :], shape, [a.itemsize * t for t in [each * a.shape[1] + c, *steps]]
        )

    def inside(self, v, dims):
        low, high = self.span(v, dims)
        c = v.get("c", 0) * (self.cards - 1)
        return low + min(c, 0) >= 0 and high + max(c, 0) <= self.buffers[v["b"]]["n"]

    def small(self, v, dims):
        return (
            "l" not in v and self.inside(v, dims) and self.cards * prod(n for t, n in zip(v["s"], dims) if t) <= LARGE
        )

    def reach(self, v, dims):
        """A run that holds the view."""
        return (0, self.buffers[v["b"]]["n"], 0) if "l" in v else (*self.span(v, dims), v.get("c", 0))

    def lists(self, v):
        return max(self.read_run(v["l"]["b"]), self.lists(v["l"])) if "l" in v else 0

    def read_view(self, v, dims, keep):
        """Levels of a view: a number, or an array on (card, dims) that is reduced along the dims not kept."""
        x = self.level.get(v["b"], 0)
        if type(x) is not tuple:
            return max(x, self.lists(v))
        if x[1] > 1 or not self.small(v, dims):
            return max(self.read_run(v["b"], *self.reach(v, dims)), self.lists(v))
        y = self.strided(x[0], v, dims)
        gone = tuple(i + 1 for i, k in enumerate(keep) if not k and y.shape[i + 1] > 1)
        y = y.max(gone, keepdims=True) if gone else y
        low, high = int(y.min()), int(y.max())
        return high if low == high else y

    def once(self, v, dims):
        """Whether the view names each entry at most once along the dims in which it moves, and how many it names."""
        found = sorted((abs(t), n) for t, n in zip(v["s"], dims) if t and n > 1)
        if not self.buffers[v["b"]].get("each") and v.get("c"):
            found = sorted(found + [(abs(v["c"]), self.cards)])
        reach = 0
        for t, n in found:
            if t <= reach:
                return False, 0
            reach += t * (n - 1)
        return True, prod(n for _, n in found)

    def write_run(self, b, level, low=0, high=None, c=0, add=False):
        """A run of entries gets (or gains) something of this level."""
        n = self.buffers[b].get("n", 1)
        high = n if high is None else min(high, n)
        self.forget(b, low, high, c)
        self.const.pop(b, None)
        b in self.atom and self.write_atoms(b, level, low, high, c, add)
        self.levels and self.write_levels(b, level, low, high, c, add)

    def write_atoms(self, b, level, low, high, c, add):
        for k in range(self.cards if c or self.rows(b) > 1 else 1):
            run = k % self.rows(b), slice(max(low + c * k, 0), high + c * k)
            if add:
                np.maximum(self.rest[b][run], level, out=self.rest[b][run])
            else:
                self.atom[b][run] = 0

    def write_levels(self, b, level, low, high, c, add):
        n = self.buffers[b].get("n", 1)
        x = self.level.get(b, 0)
        if low <= 0 and high >= n and not c and (not add or type(x) is not tuple):
            self.level[b] = max(level, x) if add else level
            return
        if type(x) is not tuple and (x == level or add and level <= x):
            return
        a, block = self.dense(b)
        for k in range(self.cards if c or len(a) > 1 else 1):
            p, q = max(low + c * k, 0), min(high + c * k, n)
            if q <= p:
                continue
            r = a[k % len(a)]
            if not add:
                r[-(-p // block) : (q // block if q < n else len(r))] = 0
            np.maximum(r[p // block : (q - 1) // block + 1], level, out=r[p // block : (q - 1) // block + 1])

    def write(self, v, level, n=None, add=False):
        if isinstance(v, str):
            return self.write_run(v, level, add=add)
        o = v.get("o", 0)
        self.write_run(v["b"], level, o, None if n is None else o + n, v.get("c", 0), add or n is None and o > 0)

    def write_view(self, v, dims, level, add, a):
        """a holds levels or rests."""
        one, y = self.once(v, dims)[0], self.strided(a, v, dims)
        if type(level) is not int and level.shape[0] > y.shape[0]:
            level = level.max(0, keepdims=True)
        if one or type(level) is int:
            y[...] = level if one and not add else np.maximum(y, level)
        else:
            where = self.strided(np.arange(a.size).reshape(a.shape), v, dims)
            if not add:
                a.reshape(-1)[where.ravel()] = 0
            np.maximum.at(a.reshape(-1), where.ravel(), np.broadcast_to(level, where.shape).ravel())

    def view_line(self, x, ins, add, pure):
        """A line on views. It may move atoms if it is pure."""
        out, dims, b, level = x["out"], x["dims"], x["out"]["b"], 0
        self.const.pop(b, None)
        if self.levels:
            keep = [t != 0 for t in out["s"]]
            for v in ins:
                if v["b"] in self.level or "l" in v:
                    level = higher(level, self.read_view(v, dims, keep))
            level = higher(level, self.lists(out))
        small = self.small(out, dims)
        b in self.far_atom and self.forget(b, *self.reach(out, dims))
        moved = pure and small and self.move_atoms(x, ins, add)
        if pure and small and not self.levels and x["op"] == "copy" and self.rows(b) > 1 and self.long(b):
            if "l" not in (v := ins[0]) and self.inside(v, dims):
                atoms = np.broadcast_to(self.strided(self.atom[v["b"]], v, dims), (self.cards, *dims))
                self.note_far(x, atoms.reshape(self.cards, -1))
        if not moved and b in self.atom:
            if not small:
                self.write_atoms(b, int(np.max(level)), *self.reach(out, dims), add)
            elif add:
                self.write_view(out, dims, level, True, self.rest[b])
            else:
                self.strided(self.atom[b], out, dims)[...] = 0
        if not self.levels:
            return
        old = self.level.get(b, 0)
        if type(level) is int and type(old) is int and (level == old or add and level <= old):
            return
        one, count = self.once(out, dims) if "l" not in out else (False, 0)
        if type(level) is int and one and count == self.buffers[b]["n"] and (not add or type(old) is int):
            self.level[b] = max(level, old) if add else level
            return
        a, block = self.dense(b)
        if small and block == 1:
            return self.write_view(out, dims, level, add, a)
        low, high, c = self.reach(out, dims)
        filled = one and count == (high - low) * (self.cards if c and len(a) == 1 else 1)
        self.write_levels(b, int(np.max(level)), low, high, c, add or not filled)

    def own(self, b):
        if b not in self.atom:
            self.atom[b] = np.zeros((self.rows(b), self.buffers[b]["n"]), np.int64)
            self.rest[b] = np.zeros(self.atom[b].shape, np.int32)
        return self.atom[b], self.rest[b]

    def move_atoms(self, x, ins, add):
        """An entry keeps its atom through copies, and through sums in which it stands alone with the factor 1."""
        out, dims, b = x["out"], x["dims"], x["out"]["b"]
        v, *more = (v for v in ins if v["b"] in self.atom)
        others = [u for u in ins if u is not v]
        if more or self.long(b) or self.cards * prod(dims) > LARGE or any(u["b"] not in self.const for u in others):
            return False
        if any("l" in u or not self.inside(u, dims) for u in ins):
            return False
        if not (new := self.strided(self.atom[v["b"]], v, dims)).any():
            return False
        factor = prod(self.strided(self.const[u["b"]], u, dims) for u in others)
        atoms, rests = self.own(b)
        where = self.strided(np.arange(atoms.size).reshape(atoms.shape), out, dims)
        shape = np.broadcast_shapes(new.shape, where.shape, np.shape(factor), [1, *dims])
        level = self.read_view(v, dims, [True] * len(dims)) if self.levels else 0
        parts = new, self.strided(self.rest[v["b"]], v, dims), level, where, factor
        new, rest, level, where, factor = (np.broadcast_to(y, shape).ravel() for y in parts)
        atoms, rests = atoms.reshape(-1), rests.reshape(-1)
        if x["op"] == "copy":
            atoms[where], rests[where] = new, np.where(new != 0, rest, level)
            return True
        before = self.dense(b)[0].reshape(-1) if self.levels and add else np.zeros(atoms.size, np.int32)
        if not add:
            atoms[where] = rests[where] = 0
        plain = (factor == 1) & (new != 0)
        count = np.bincount(where[plain], minlength=atoms.size) + (atoms != 0)
        alone, many, beside = plain & (count[where] == 1), count > 1, np.where(atoms != 0, rests, before)
        beside[many] = np.maximum(beside[many], before[many])
        atoms[many] = 0
        atoms[where[alone]] = new[alone]
        np.maximum.at(beside, where, np.where(alone, rest, np.where(factor != 0, level, 0)).astype(np.int32))
        rests[where] = beside[where]
        return True

    def named(self, v, n):
        """Atoms and rests of a run, by card."""
        b, o, c = v["b"], v.get("o", 0), v.get("c", 0)
        cards = self.cards if c else self.rows(b)
        if b not in self.atom:
            return [np.zeros((cards, n), np.int64)] * 2
        cut = lambda a: np.stack([a[k % len(a), o + c * k : o + c * k + n] for k in range(cards)])
        return cut(self.atom[b]), cut(self.rest[b])

    def spell(self, v, n, out, width):
        """out gets the bits of n entries."""
        atoms, rests = (x[:, :, None] for x in self.named(v, n))
        self.write(out, self.read(v, n), width * n)
        bits = BIT + (atoms & ~ENTRY) + width * (atoms & ENTRY) + np.arange(width), rests.repeat(width, 2)
        for a, new in zip(self.own(out["b"]), bits):
            a[:, out.get("o", 0) :][:, : width * n] = new.reshape(len(new), -1)
