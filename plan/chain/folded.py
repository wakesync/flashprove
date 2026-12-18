# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Folded trees (spec/LONG.md, section 1)."""

from types import SimpleNamespace

from plan.chain.g127 import Lines
from plan.chain.long import weigh_columns

SKIP, TAIL, GROUP, POINTS = 352, 384, 32, 7  # Answers skip the tail's first words. The others are the pad.


def exponents(p, out):
    """Fills out, whose last axis has two halves of 64 bits."""
    p.emit("exponents", {"out": out.spot(), "n": out.size // 2, "first": p.first()}, (), [out])
    return out


class Trees:
    """Some tables of one size, each with a tree of its own. They are opened together, against one binary root."""

    def __init__(self, p, count, size, n, t):
        """A table has 'size' elements of G on each card."""
        assert 16 * (t + 2) <= SKIP <= TAIL - 2 * POINTS, "a tree would show too much"
        self.p, self.size, self.n, self.t, self.made = p, size, n, t, []
        self.tables = p.new("g127", "tables", True, tree=count, i=size)
        self.tails = p.random(True, kind="planes", tree=count, i=TAIL // 2 // p.cards, word=4)

    def commit(self):
        """The next table is written by now."""
        i = len(self.made)
        tree, reads = self.p.opaque("tree"), [self.tails.at(tree=i), self.tables.at(tree=i)]
        self.made.append(
            SimpleNamespace(
                tree=tree,
                message={"tree": tree.name, "tail": reads[0].spot(), "in": reads[1].spot(), "count": self.size},
            )
        )
        self.p.emit("foldcommit", self.made[i].message | {"n": self.n}, (), [tree], must="pv", p_reads=reads)
        self.p.note("fold_commit", self)

    def pieces(self):
        """The same words, as pieces for a binary root."""
        p, count = self.p, len(self.made)
        words = p.new("planes", "words", True, tree=count, i=self.size, word=4)
        Lines(p).recast(words, self.tables.slice("tree", 0, count))
        self.laid, skipped = [], SKIP // 2 // p.cards
        parts = (
            (self.tails.slice("i", 0, skipped), 0),
            (self.tails.slice("i", skipped, self.tails.axes["i"] - skipped), SKIP),
            (words, TAIL),
        )
        for first in range(0, count, GROUP):
            some = min(GROUP, count - first)
            for source, start in parts:
                piece = p.new("planes", "piece", True, i=source.axes["i"], tree=GROUP, word=4)
                if some < GROUP:
                    p.zero(piece)
                p.copy(piece.slice("tree", 0, some), source.slice("tree", first, some))
                self.laid.append((piece, start, self.made[first : first + some]))
        return [piece.buffer for piece, *_ in self.laid]

    def open(self):
        """After the root over the pieces and a work."""
        trees, cell = [x.tree for x in self.made], 2 ** ((self.n // self.t).bit_length() - 1)
        self.p.emit(
            "foldopen",
            {"trees": [x.message for x in self.made], "n": self.n, "t": self.t, "cell": cell, "first": self.p.first()},
            trees,
            trees,
            must="pv",
            p_reads=[self.tails, self.tables],
        )

    def weigh(self, root, phi):
        """After a further work. The root gains the terms."""
        trees = [x.tree for x in self.made]
        self.p.emit(
            "foldweigh",
            {"trees": [x.name for x in trees], "first": self.p.first(), "phi": phi.spot()},
            trees,
            [phi, *trees],
            must="pv",
            v_reads=[phi],
        )
        self.weigh_line = self.p.lines[-1]
        for piece, start, made in self.laid:
            weigh_columns(
                root,
                piece.buffer,
                0,
                {"at": None, "count": piece.axes["i"], "from": start, "folds": [x.tree.name for x in made]},
                [x.tree for x in made],
            )
