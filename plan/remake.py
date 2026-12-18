# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Saves the prover's memory by dropping a buffer between two of its uses and making it again. See README.md.

A recipe is a prover's line that writes the buffer's contents anew. Only gaps that cover the peak are cut, until it fits
or none is left. The verifier's work and the proof stay as they were.
"""

from bisect import bisect_left, insort
from collections import Counter, defaultdict
from copy import copy
from functools import cache, partial
from itertools import pairwise

import numpy as np

from plan.memory import buffer_bytes, coded, lanes_bytes, matrix_bytes, scratch_bytes, sums_bytes, tree_bytes

TWICE = 3  # the cost, as for a recipe, of a byte that "lanes" saves by reading a table twice
LEAN = 0.9  # and of one that "sums" saves, if its line offers that


class Tracked(np.ndarray):
    """An array that tells 'changed' of each key through which it is written, as in held[a:b] += x."""

    changed = None

    def __setitem__(self, key, value):
        super().__setitem__(key, value)
        if self.changed:
            self.changed(key)


class Peaks:
    """Finds the first line where held - stuck is largest, as (held - stuck).argmax() does, from the maxima of blocks
    of lines, of which it remakes only those that changed."""

    BLOCK = 2048

    def __init__(self, held, stuck):
        self.held, self.stuck, n = held, stuck, len(held)
        self.tops, self.dirty = np.zeros(-(-n // self.BLOCK)), np.ones(-(-n // self.BLOCK), bool)
        held.changed = stuck.changed = self.note

    def note(self, key):
        n, B = len(self.held), self.BLOCK
        if isinstance(key, slice):
            start, stop, _ = key.indices(n)
            if stop > start:
                self.dirty[start // B : (stop - 1) // B + 1] = True
        else:
            self.dirty[np.asarray(key).reshape(-1) % n // B] = True

    def argmax(self):
        B = self.BLOCK
        for j in np.flatnonzero(self.dirty):
            self.tops[j] = (self.held[j * B : (j + 1) * B] - self.stuck[j * B : (j + 1) * B]).max()
        self.dirty[:] = False
        j = int(self.tops.argmax())
        return j * B + int((self.held[j * B : (j + 1) * B] - self.stuck[j * B : (j + 1) * B]).argmax())


class Life:
    """A buffer from one making to its last use. A use is the number of a line; recipes run just ahead of theirs."""

    def __init__(self, buffer, uses, size):
        self.buffer, self.uses, self.size = buffer, uses, size


class Plan:
    def __init__(self, lines, recipes, cards, nearest, with_codes=False):
        """A model's sum-check doesn't list the codes behind its operands (rooms.py). 'with_codes' counts them."""
        self.nearest, codes = nearest, {}
        self.recipes, self.lives, self.held = recipes, {}, np.zeros(len(lines) + 1)
        self.lines, self.berths = lines, [i for i, line in enumerate(lines) if hasattr(line, "berth")]
        for i, line in enumerate(lines):
            if with_codes and "coded" in line.fields:
                codes |= {x: b for x, name in coded(line.fields).items() for b in line.writes if b.name == name}
            behind = {codes[b.name] for b in line.reads["p"] if b.name in codes and line.op != "call"} - {*line.reads["p"]}
            for b in (*line.reads["p"], *behind, *line.writes) if "p" in line.who else ():
                self.lives.setdefault(b, [Life(b, [], buffer_bytes(b.declaration()))])[0].uses.append(i)
                if line.op == "commit" and b.kind == "tree":
                    self.lives[b][0].size = tree_bytes(line.fields, cards)
                if line.fields.get("lazy") and b in line.writes or b.name in coded(line.fields):
                    self.lives[b][0].size = 0
                if line.op == "matrix":
                    self.lives[b][0].size = matrix_bytes(line.fields)
            if "p" in line.who and (scratch := scratch_bytes(line.op, line.fields, cards)):
                self.held[[i, i + 1]] += scratch, -scratch
        self.optional = {
            b: i
            for i, line in enumerate(lines)
            if hasattr(line, "optional")
            for b in line.writes
            if b in recipes or line.optional == "all"
        }  # writes that can wait, or be left out
        for (life,) in self.lives.values():
            if life.uses[-1] != self.optional.get(life.buffer):
                self.held[[life.uses[0], life.uses[-1] + 1]] += life.size, -life.size
        self.held = self.held.cumsum().view(Tracked)
        self.order = list(
            recipes
        )  # the recipes' buffers, and the first and last use of each, for the cuts that may save at a line
        self.spans, self.place = np.full((2, len(self.order)), np.inf), {b: k for k, b in enumerate(self.order)}
        for b in self.order:
            self.spanned(b)
        self.served = Counter()  # by input, the bytes that are made from it
        for b in recipes.keys() & self.lives.keys():
            self.served.update(dict.fromkeys(self.inputs(b), self.lives[b][0].size))

    def inputs(self, b):
        return dict.fromkeys(x for x in self.recipes[b][0].reads["p"] if x not in self.recipes[b][0].writes)

    @cache
    def depth(self, b):
        return 1 + max(map(self.depth, self.inputs(b)), default=0) if b in self.recipes else 0

    def at(self, b, i):
        return next(life for life in reversed(self.lives[b]) if life.uses[0] <= i)

    def need(self, b, i):
        """Has the buffer alive at line i: its next life starts sooner, or else its last one goes on. With 'nearest', the one before goes on if it is nearer."""
        life = next((life for life in self.lives[b] if life.uses[-1] >= i), self.lives[b][-1])
        if i < life.uses[0] and (
            self.is_packed(b) or any(self.lives[x][0].uses[0] >= i for x in self.inputs(b))
        ):  # It can't be made so soon.
            life = self.at(b, i)
        elif (
            self.nearest
            and self.lives[b][0].uses[0] <= i < life.uses[0]
            and i - self.at(b, i).uses[-1] < life.uses[0] - i
        ):
            life = self.at(b, i)
        sooner = i < life.uses[0]
        self.held[slice(i, life.uses[0]) if sooner else slice(life.uses[-1] + 1, i + 1)] += life.size
        insort(life.uses, i)
        self.spanned(b)
        for x in self.inputs(b) if sooner else ():
            self.need(x, i)

    def spanned(self, b):
        if b in self.place and b in self.lives:
            self.spans[:, self.place[b]] = self.lives[b][0].uses[0], self.lives[b][-1].uses[-1]

    def cuttable(self, peak):
        """The recipes' buffers in order, but for those that can't save at the peak, as saving says."""
        return [self.order[k] for k in np.flatnonzero((self.spans[0] <= peak) & (peak < self.spans[1]))]

    def saving(self, b, peak):
        if b not in self.lives or not self.lives[b][0].uses[0] <= peak < self.lives[b][-1].uses[-1]:
            return 0
        life = self.at(b, peak)
        if life.uses[-1] <= peak or life.uses[bisect_left(life.uses, peak)] == peak != self.optional.get(b):
            return 0
        if any(x not in self.lives or self.lives[x][0].uses[0] > peak for x in self.inputs(b)):
            return 0
        if hasattr(self.recipes[b][0], "ahead"):
            k = bisect_left(life.uses, peak)
            if self.is_packed(b):
                return life.size * (k > 1 and self.berth(life.uses[k]) > peak)
            return life.size * (
                self.lines[life.uses[k - 1]].op == "call" != self.lines[life.uses[k]].op
                and self.berth(life.uses[k]) > peak
            )
        if forms := [x for x in self.inputs(b) if self.is_packed(x)]:
            return life.size - sum(x.n for x in forms if self.at(x, peak).uses[-1] < peak)
        kept = (self.lives[x][-1] for x in self.inputs(b) if x not in self.recipes)
        return life.size and life.size - sum(
            x.size * life.size // self.served[x.buffer] for x in kept if x.uses[-1] < peak
        )

    def is_packed(self, b):
        return b.kind == "raw" and b in self.recipes and hasattr(self.recipes[b][0], "ahead")

    def berth(self, i):
        """An upload that is a recipe "ahead" begins at the last line before its use that is marked so."""
        return ([-1] + self.berths)[bisect_left(self.berths, i)]

    def cut(self, b, peak):
        life = self.at(b, peak)
        k, again = bisect_left(life.uses, peak + 1), copy(b)
        again.name = f"{b.name}_{len(self.lives[b])}"
        life.uses, later = life.uses[:k], life.uses[k:]
        later = [self.berth(later[0])] * hasattr(self.recipes[b][0], "ahead") + later
        self.held[life.uses[-1] + (life.uses[-1] != self.optional.get(b)) : later[0]] -= life.size
        insort(self.lives[b], Life(again, later, life.size), key=lambda life: life.uses[0])
        for x in self.inputs(b):
            self.need(x, later[0])
        call = self.recipes[b][0]
        for x in (
            x for x in call.writes if coded(call.fields).get(x.name) == b.name and self.at(x, peak).uses[-1] > peak
        ):
            insort(self.at(x, peak).uses, later[0])  # What the codes stand for is made with them.
            self.cut(x, peak)
        if self.counts_spares and hasattr(call, "whole") and life.size:
            self.held[later[0]] += sum(self.lives[x][0].size for x in call.writes if x is not b)

    def set_flag(self, fields, flag, i, saving):
        fields[flag] = True
        self.held[i] -= saving

    def share_calls(self, room):
        """Where there is room, a buffer comes early, with another that the same call makes."""
        for b, (line, _) in self.recipes.items():
            for before, life in pairwise(self.lives.get(b, [])):
                starts = [other.uses[0] for x in line.writes for other in self.lives[x][1:]]
                for i in sorted(i for i in starts if before.uses[-1] < i < life.uses[0]):
                    if self.held[i : life.uses[0]].max() + life.size <= room:
                        self.need(b, i)
                        break

    def renamed(self, line, i):
        def walk(item):
            if isinstance(item, dict):
                return {key: walk(x) for key, x in item.items()}
            return [walk(x) for x in item] if isinstance(item, (list, tuple)) else names.get(item, item)

        new = {b: self.at(b, i).buffer for b in (*line.reads["p"], *line.writes) if self.lives.get(b, [])[1:]}
        if new:
            line, names = copy(line), {b.name: again.name for b, again in new.items()}
            line.fields, line.writes = walk(line.fields), [new.get(b, b) for b in line.writes]
            line.reads = {side: [new.get(b, b) for b in reads] for side, reads in line.reads.items()}
        return line


def narrowed(call, outputs):
    """The call with only these of its outputs."""
    line, gone = copy(call), set(call.writes) - set(outputs)
    bufs = {role: name for role, name in call.fields["bufs"].items() if all(name != b.name for b in gone)}
    line.fields = call.fields | {"bufs": bufs, "writes": [role for role in call.fields["writes"] if role in bufs]}
    line.reads, line.writes = {side: [b for b in reads if b not in gone] for side, reads in call.reads.items()}, list(
        outputs
    )
    return line


def with_spares(call, outputs, i):
    """The call with spare buffers for its other outputs."""
    line, spares = copy(call), {b.name: copy(b) for b in call.writes if b not in outputs}
    for b in spares.values():
        b.name = f"spare {b.name}_{i}"
    line.fields = call.fields | {
        "bufs": {role: spares[name].name if name in spares else name for role, name in call.fields["bufs"].items()}
    }
    if "coded" in call.fields:
        line.fields["coded"] = {
            role: how | {"codes": line.fields["bufs"]["codes"]} for role, how in call.fields["coded"].items()
        }
    line.reads, line.writes = {side: [spares.get(b.name, b) for b in reads] for side, reads in call.reads.items()}, [
        *outputs,
        *spares.values(),
    ]
    return line


def with_recipes(lines, recipes, cards, room, thrifty=False, lean=LEAN, nearest=False, stubborn=False):
    """recipes maps buffers to lines and costs. A negative room, for tests, cuts every gap that it can."""
    plan = Plan(lines, recipes, cards, nearest, stubborn)
    plan.counts_spares = stubborn
    for i, line in enumerate(lines):
        if line.op == "drop" and plan.saving(line.fields["buffer"], i):
            plan.cut(line.fields["buffer"], i)
    if room < 0:
        plan.held[-1] = -np.inf
    marks = sorted(
        {
            -1,
            len(plan.held),
            *(i for b in recipes.keys() & plan.lives.keys() for life in plan.lives[b] for i in life.uses),
            *(i for i, line in enumerate(lines) if line.op in ("sums", "lanes")),
        }
    )
    stuck, rounds = (
        np.zeros(len(plan.held)).view(Tracked),
        3,
    )  # With 'stubborn', lines that stay over the room are passed over, and looked at again later.
    top, stuck_any = Peaks(plan.held, stuck), False
    while plan.held[peak := top.argmax()] - stuck[peak] > room or stuck_any and (rounds := rounds - 1):
        if plan.held[peak] - stuck[peak] <= room:
            stuck[:], stuck_any = 0, False
            continue
        ways = [
            (saving, plan.lives[b][0].size * recipes[b][1], partial(plan.cut, b, peak))
            for b in plan.cuttable(peak)
            if (saving := plan.saving(b, peak))
        ]
        for table in lines[peak].fields["tables"] if lines[peak].op == "lanes" else ():
            saving = lanes_bytes({"tables": [table]}) - lanes_bytes({"tables": [table | {"twice": True}]})
            ways.append((saving, (TWICE + thrifty / 2) * saving, partial(plan.set_flag, table, "twice", peak, saving)))
        if (sums := lines[peak].fields).get("lean") is False:
            ways.append(
                (saving := sums_bytes(sums) // 2, lean * saving, partial(plan.set_flag, sums, "lean", peak, saving))
            )
        if not (ways := [way for way in ways if way[0] > plan.held[peak] / 2000 * (room >= 0)]):
            if room >= 0 and not stubborn:
                break
            if (
                room >= 0
            ):  # The peak is passed over, and so are its neighbours, up to the nearest use of a buffer that can be made again.
                k = bisect_left(marks, peak)
                stuck[slice(peak, peak + 1) if marks[k] == peak else slice(marks[k - 1] + 1, marks[k])], stuck_any = (
                    np.inf,
                    True,
                )
            else:
                plan.held[peak] = -np.inf
            continue
        max(ways, key=lambda way: min(way[0], plan.held[peak] - room) / way[1])[2]()
    plan.share_calls(room)
    ahead = defaultdict(dict)
    for b in sorted(recipes, key=plan.depth):
        for life in plan.lives.get(b, [])[1:]:
            ahead[life.uses[0]].setdefault(recipes[b][0], []).append(b)
            if hasattr(recipes[b][0], "ahead"):
                ahead[life.uses[1]][recipes[b][0].ahead] = [b]

    def around(i, line):
        for recipe, outputs in ahead.get(i, {}).items():
            first = (
                with_spares(recipe, outputs, i)
                if hasattr(recipe, "whole")
                else narrowed(recipe, outputs) if recipe.writes[1:] else recipe
            )
            for again in map(copy, [first, *getattr(recipe, "then", ())]):
                again.who, again.tag = "p", "/".join(line.tag.split("/")[:3] + ["again"])
                yield again
            if (
                again.fields.get("name") == "fetch"
                and not hasattr(recipe, "ahead")
                and not (line.fields.get("name") == "await" and line.writes == again.writes)
            ):
                again = copy(again)
                again.fields = again.fields | {"name": "await"}
                yield again
        if line.fields.get("name") == "fetch" and plan.at(line.writes[0], i).uses[-1] == i:
            return  # It is put off.
        unread = [b for b in line.writes if plan.optional.get(b) == i and plan.at(b, i).uses[-1] == i]
        yield narrowed(line, [b for b in line.writes if b not in unread]) if unread else line

    return [plan.renamed(x, i) for i, line in enumerate(lines) for x in around(i, line) if x.op != "drop"]
