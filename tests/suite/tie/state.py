# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A prover's program, its setups, and what the passes have found."""

import json
import sys
from collections import Counter, defaultdict
from math import prod

from flow import BIT, LATE, names, split
from planned import Plan


def interned(pairs):
    return {sys.intern(key): sys.intern(x) if type(x) is str else x for key, x in pairs}


class State:
    def __init__(self, program, moves, plans):
        rows = (json.loads(x, object_pairs_hook=interned) for x in open(program))
        self.header, self.buffers, self.lines = next(rows), {}, []
        for x in rows:
            if x["op"] == "buf":
                self.buffers[x["name"]] = x
            elif x["who"] in ("p", "pv") or x["op"] in ("coins", "bytes", "coinbits", "const"):
                self.lines.append(x)
        self.cards, self.batch = self.header["cards"], next((x for x in self.lines if x["op"] == "batch"), None)
        self.plan = Plan(moves, plans, bool(self.batch))
        self.ends = defaultdict(list)  # by line, the buffers that no later line names
        for b, at in {b: at for at, x in enumerate(self.lines) for b in self.names(x)}.items():
            self.ends[at].append(b)
        self.faults, self.notes, self.counts = Counter(), Counter(), Counter()
        self.serial, self.rank = {}, {}  # the streams' numbers by line; one more than the slot that each entry covers
        self.cover, self.atom_of = {}, {}  # from entries of streams to random entries of the plan, and back
        self.whole = Counter()  # entries of random leaves that are met in bulk
        self.matched, self.laid = {}, {}  # items by line; atoms by oracle and place
        self.kept, self.by_label = {}, {}  # the setups' oracles

    def names(self, x):
        return names(x, self.buffers)

    def fault(self, kind, line=None, *more):
        self.faults[kind] += 1
        if self.faults[kind] <= 3:
            print("FAULT", kind, "|", line and (line["op"], line["tag"]), *more, flush=True)

    def covers(self, atom, leaf, j, slot, line):
        """Entry j of the plan's random leaf is this entry of a stream."""
        atom = int(atom)
        if not atom or atom & BIT:
            return self.fault("the program has no single mask where the plan's cover is", line, leaf, j)
        if self.cover.setdefault(atom, (leaf, j)) != (leaf, j):
            return self.fault("one entry of a stream covers two items", line, split(atom), self.cover[atom], (leaf, j))
        if self.atom_of.setdefault((leaf, j), atom) != atom:
            return self.fault("one random entry of the plan is two of the program", line, leaf, j)
        if self.rank_of(atom) not in (0, slot + 1):
            return self.fault("one entry of a stream covers two items", line)
        stream, card, i = split(atom)
        self.rank[stream][card, slice(11 * i, 11 * i + 11) if atom & LATE else i] = slot + 1

    def rank_of(self, atom):
        stream, card, i = split(int(atom))
        return int(self.rank[stream][card, 11 * i if atom & LATE else i]) if atom else 0

    def match(self, line, places, rows, atoms):
        """Column by column, the program's factors of its masks are the plan's. Returns the items' covers, slots and bounds."""
        mine, theirs, items, alike = defaultdict(list), defaultdict(list), [], defaultdict(list)
        if len(self.plan.memo) > 300000:
            self.plan.memo.clear()
        for n, (place, row) in enumerate(zip(places, rows, strict=True)):
            if place not in self.plan.entries:
                sys.exit(self.fault("a masked message's entry is no item of the view", line, place) or 1)
            factors, *item = self.plan.row(*place)
            items.append(item)
            for columns, found in (mine, row), (theirs, factors):
                for mask, c in found.items():
                    c and columns[mask].append((n, c))
        if sorted(mine.values()) != sorted(theirs.values()):
            self.fault("the masks' factors differ from the plan's", line, len(mine), len(theirs))
            return items
        # In E two masks stand in one entry alone. The later one of the stream ranks lower.
        for mask, column in sorted(theirs.items()):
            alike[tuple(column)].append(mask)
        for mask, column in sorted(mine.items()):
            leaf, j = alike[tuple(column)].pop()
            self.covers(atoms[mask], leaf, j, self.plan.random[leaf][1] + j, line)
        self.counts["factors"] += sum(map(len, mine.values()))
        return items

    def read_setup(self, path):
        """Each kept oracle's tails are a stream of their own, and answers take the pad alone."""
        buffers, last, skip = {}, {}, self.plan.skip
        for x in map(json.loads, open(path)):
            op = x.get("op")
            last.pop(("random", next(names(x.get("out"), buffers), None)), None)
            if op == "buf":
                buffers[x["name"]] = x
            elif op in ("random", "zero", "copy"):
                last[op, x["out"]["b"] if op == "copy" else x["out"]] = x
            elif op == "evaluate" and x["tails"]:
                copy, pad = last.get(("copy", x["tail"]["b"])), x["tails"] - skip
                stream = copy and last.get(("random", copy["in"]["b"]))
                oracle = stream and self.by_label.get((stream["key"], int(stream["label"])))
                if not (
                    oracle
                    and ("zero", x["tail"]["b"]) in last
                    and copy["in"] | {"b": 0} == copy["out"] | {"b": 0}
                    and copy["in"].get("o") == skip
                    and prod(copy["dims"]) == oracle["rows"] * pad
                    and copy["dims"][-1] == pad
                    and copy["in"]["s"][-1] == 1
                    and copy["in"]["s"][0] in (1, x["tails"])
                    and x["answers"].get("o", 0) == 2 * oracle["start"]
                ):
                    self.fault("a setup's answers don't take the pad alone", x, path)
            elif op == "commit" and x["tails"] and not x.get("again"):
                stream, rows = last.get(("random", x["tail"]["b"])), sum(p["rows"] for p in x["parts"])
                tail = buffers[x["tail"]["b"]]
                if not stream or x["tail"].keys() != {"b"} or not tail["each"] or tail["n"] != rows * x["tails"]:
                    self.fault("a setup's tail isn't a whole stream", x, path)
                    continue
                oracle = {key: x[key] for key in ("stack", "keep", "start", "tails", "total")}
                oracle |= dict(rows=rows, salt=int(x["salt"]), label=int(stream["label"]))
                known = self.by_label.setdefault((stream["key"], oracle["label"]), oracle)
                if not known == self.kept.setdefault((stream["key"], x["keep"]), oracle) == oracle:
                    self.fault("two kept oracles share a stream", x, path)

    def check_labels(self):
        """No stream serves twice."""
        own = Counter()
        for x in self.lines:
            if x["op"] == "bitcommit" or x["op"] == "random" and x["key"] == "proof":
                own[int(x["label"])] += 1
            elif "salt" in x and x["op"] in ("commit", "batch") and "keep" not in x:
                own[int(x["salt"])] += 1
        for label, n in own.items():
            if n > 1 or label == 0:
                self.fault("a label of the key proof serves twice", None, label)
        signs = {int(x["signs"]) for x in self.lines if x["op"] == "matrix" and "signs" in x}
        drawn = (x for x in self.lines if x["op"] == "random" and x["key"] != "proof")
        others = signs | {int(x["label"]) for x in drawn if self.buffers[x["out"]]["kind"] != "field"}
        taken = {x[key] for (name, _), x in self.by_label.items() if name == "weights2" for key in ("label", "salt")}
        if len(signs) > 1 or others & taken:
            self.fault("the signs have no stream of their own", None, others)
        if any((key, x["salt"]) in self.by_label for (key, _), x in self.by_label.items()):
            self.fault("a stack's salts share a stream with tails")

    def check_leaves(self, all):
        """Random leaves that cover are met whole. Behind the places all are, but for the told items' empty slots and for spare masks under binary roots."""
        met, plan = self.whole + Counter(leaf for leaf, _ in self.atom_of), self.plan
        empty = {x[3] for x in plan.items if x[0] == "told"}
        for i, (kind, _) in plan.random.items():
            if kind in ("random", "words", *("scalars", "elems") * all) and (i not in empty if all else met[i]):
                if met[i] != plan.volume(i) * (2 if kind == "words" and plan.random_shape(i)[1] == 1 else 1):
                    self.fault("a random leaf of the plan isn't met whole", None, i, kind, met[i])
