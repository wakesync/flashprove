# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where each committed tensor lies, as a text whose digest ends the frame. So an ID fixes which entries a rule means. See README.md."""

from copy import copy
from io import StringIO
from os import environ
from pathlib import Path
from subprocess import check_output
from tempfile import NamedTemporaryFile

from plan.moves.folding import johnson
from plan.moves.openings import Openings
from plan.moves.schedule import Schedule
from plan.moves.statement import word
from plan.moves.syntax import Term, Var, Writer, numbered, substituted, variables
from plan.moves.tensors import LIMB, Tensors, in_limbs
from plan.moves.weights import inlined
from plan.named import LATER
from plan.pinned import LAID
from plan.words import digest

owed = []


class Layout(Tensors, Openings, Schedule):
    def __init__(self, F, side, common):
        super().__init__(side, common)
        self.F, self.p, self.cards = F, F.program, F.program.cards

    def lines(self, kind):
        if kind == "weight" and self.side == 0 and (choice := self.F.engine.given.get("choice")):
            yield self.line(
                kind, "choice", {"card": (card := Var("card", self.cards))}, self.weight(choice, 0)(card, 0, 0)
            )
        for w in sorted(
            (w for c in self.F.commitments if (c.name == "safeguard") == (kind == "guard") for w in c.values()),
            key=repr,
        ):
            if like := self.F.laid_like.get(w.name):
                w = copy(w)
                w.rows, w.columns, w.axes = like.rows, like.columns, like.axes
            yield self.line(
                kind,
                w.name,
                {axis: self.var(axis) for axis in w.axes} | ({"limb": LIMB} if in_limbs(w) else {}),
                self.leaf(w)(*self.naming(w.axes).values(), *[LIMB] * in_limbs(w)),
            )
        used = {c.handle for c in self.F.commitments} | {self.F.engine.given.get("choice")}
        for c, first in self.given.first.items() if kind == "weight" else ():
            if c not in used:  # These rows are 0.
                col, row = self.given.weights.claim.free[0], Var("unused", c.rows * self.cards)
                yield self.line(kind, "unused", {"col": col, "row": row}, self.given.weights(col, first + row))
        if (
            kind == "guard" and "safeguard" in self.F.engine.given
        ):  # the rows themselves, of which the safeguard's one-time proof speaks
            c, first, width = self.F.engine.given["safeguard"], 0, self.F.guarded["width"]
            for key, n in self.F.guarded["rows"].items():
                card, row, *col = vs = variables(
                    card=self.cards, row=n, place=self.F.guarded["length"] // width, word=width
                )
                yield self.line(
                    kind,
                    f"safeguard/{key}_rows",
                    dict(zip(("card", f"{key}_row", "guard_place", "guard_word"), vs)),
                    self.long_rows(c)(card, first + row, tuple(col)),
                )
                first += n

    def line(self, kind, name, axes, entry):
        """Its variables are numbered afresh, so that it is the same in all programs."""
        body = []
        for t in inlined(entry):
            new = {v: numbered(v.top, i) for i, v in enumerate((*axes.values(), *t.bound))}
            body.append(
                Term(t.coef, tuple(map(new.get, t.bound)), substituted(t.fs, {v: w.aff for v, w in new.items()}))
            )
        return self.side, kind, word(name), [(word(axis), new[v]) for axis, v in axes.items()], body

    def digest(self, kind, text):
        """The kernel's side hashes the layout under its own names, with the sizes of the master. KLB names its program."""
        word, *more = (self.guard.word, self.guard.tails) if kind == "guard" else (self.given.word, self.tails)
        question, *manner = getattr(self.F, "question", [0])
        if kind == "guard":
            more += question, 0, *manner
        cosets = 1 if kind == "guard" else next(iter(self.given.first)).code.cosets
        master = johnson(word.code.n // cosets, word.code.len, skip=word.code.skip)
        words = "guard" if kind == "guard" else "model", text, *map(str, (*master, word.rows, *more))
        if known := Path(environ.get("KLB", "klb")).with_name("lock").exists() and LAID.get(digest(words)[:16]):
            owed.append((known, words))
        return known or asked(*words)


def asked(kind, text, *words):
    with NamedTemporaryFile("w") as file:
        print(text, end="", file=file, flush=True)
        return bytes.fromhex(
            check_output([environ.get("KLB", "klb"), "digest", kind, file.name, *words], text=True)
        ).hex()


def ask_late():
    """Listed digests let a plan begin while the kernel's programs are being built (run/lean.py)."""
    while owed:
        known, words = owed.pop()
        assert asked(*words) == known, "plan/pinned.py lists another digest of the layout"


def end_frames(program, functions):
    """With the layout's digest."""
    common, digests = {}, {}
    layouts = [Layout(F, side, common) for side, F in enumerate(functions)]
    for key, kind in [("model", "weight")] + [("safeguard", "guard")] * ("safeguard" in program.header):
        writer = Writer(text := StringIO(), layouts[0].reserved)
        if kind == "weight" and functions[0].words:  # A class's comes from its one-time schedule.
            digests[key], program.laid[key] = LATER, repr(
                sorted(w.layout() for w in functions[0].commitments if w.name != "safeguard")
            )
            continue
        text.writelines(F.lineup for F in functions)
        for line in (line for layout in layouts for line in layout.lines(kind)):
            writer.line(line)
        program.laid[key] = text.getvalue()
        follows = functions[0].engine.settings.follows  # Then the frames are the other program's.
        digests[key] = LATER if follows else layouts[0].digest(kind, text.getvalue())
    for key, digest in digests.items():
        program.header[key] = f"{program.header.get(key, '')}, laid as {digest}"
