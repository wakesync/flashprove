# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The second stack's one-time proof: the safeguard's words, steps and question have the ranges that a batch needs and the values that its
frame states. See spec/PROTOCOL.md, section 13.

    python3 -m functions.ends.once SETUP PROGRAM [TAPES] [--moves [--plans]]

It speaks of the committed rows, and follows from the frame and the cards alone.
With public expressions TAPES, by default the folder "tapes" beside SETUP, has the tokens' bytes under their digest and gets the steps.
"""

import json
import sys
from pathlib import Path

import numpy as np

from functions.ends.patterns import ENDS, STATES
from functions.ends.safeguard import LIMBS, LOWEST
from functions.ends.stated import facts
from plan.audit import audit
from plan.commitments import LongRows
from plan.function import Function, Weights, axes
from plan.link import Lines, Rows
from plan.once import Once
from plan.program import Array, log2
from plan.short import Short
from plan.tie import Tie


class Folding(Short):
    def runs(self, c):
        return bool(c.stack)


class Whole(LongRows):
    def __init__(self, parts, width, across, program=None):
        self.p = program
        self.tensors, self.parts, self.width, self.shared, self.across, self.least = parts, parts, width, [], across, 0
        self.where = {part: (i, 0) for i, part in enumerate(parts)}


class Committed(Weights):
    """Each part of the rows, filled up with zeros."""

    def fetched(self, program, deal=True):
        if self.across and deal:
            return self.rows.parts(self.name, program)
        parts = Weights(program, self.name, self.shapes).parts
        for part, own in zip(parts, self.rows.parts(self.name, program, not self.across), strict=True):
            program.copy(program.zero(part).slice("row", 0, own.axes["row"]).slice("col", 0, own.axes["col"]), own)
        return parts

    def fetch_again(self):
        self.handle.parts = parts = self.fetched(self.program, False)
        self.handle.long_rows = Whole(parts, self.width, self.across)
        for w, part in zip(self.values(), parts):
            w.array = w.file = part.reshape(**w.array.axes)


def plan(setup, moves=False, tapes=None, **settings):
    header, *lines = map(json.loads, open(setup))
    commit = next(line for line in lines if line["op"] == "commit" and line["stack"] == "safeguard")
    cards, length, tails, shape = header["cards"], commit["len"], commit["tails"], header.get("guarded", False)
    F = Function(
        "guard",
        cards,
        header["toy"],
        header["config"],
        writers=(Lines, Folding),
        once="safeguard",
        moves=moves,
        weight_tails=tails,
        second_running=length,
        second_rate_bits=log2(commit["n"]) - log2(length + tails),
        block=header["block"],
        **settings,
    )
    rows = Rows(setup, "safeguard", F.program)
    if shape:
        F.engine.whole_places(shape["width"])
        ranges(F, rows, shape, commit, length // cards, Path(tapes or Path(setup).with_name("tapes")))
    else:
        blank = F.engine.index.give_blank()
        Tie(F.engine, F.makers())
        F.engine.open_weights(blank)
    assert rows.commits.keys() == F.engine.given.keys() - {"index/steps"}
    frames = dict(F.program.header)
    F.finish()
    F.program.header = frames | {key: x for key, x in F.program.header.items() if key in ("tape", "index")}
    return F


def committed(F, rows, shape, commit, across):
    columns = axes(guard_place=shape["length"] // shape["width"], guard_word=shape["width"])
    w = Committed(
        F.program,
        "safeguard",
        {
            f"{key}_rows": ((F.card, axes(**{f"{key}_row": n})), columns, 1 + (key == "word"))
            for key, n in shape["rows"].items()
        },
    )
    dealt = [Array(None, {"row": sum(part["rows"] for part in commit["parts"]), "col": commit["len"]})]
    w.rows, w.width, w.across, w.handle = (
        rows,
        shape["width"],
        across,
        F.engine.weights("safeguard", dealt if across else w.parts),
    )
    w.handle.fetch = lambda: w.fetched(F.program, False)
    w.fetch_again()
    return w


def ranges(F, rows, shape, commit, across, tapes):
    cards, width, (card, row, first), question = F.card.size, shape["width"], shape["at"], shape["question"]
    F.commitments.append(w := committed(F, rows, shape, commit, across))
    assert w.handle.code.n == commit["n"]
    columns = place, word = w["word_rows"].columns

    def numbers(axis, start, less=None, long=False):
        at = first + LIMBS * start + np.arange(LIMBS * axis.size)
        run = (
            F.map((axis, limb), columns, at)
            if long or at[0] // width < at[-1] // width
            else F.map((axis, limb), place, at // width) * F.map((axis, limb), word, at % width)
        )
        picked = run * words.at({words.rows[1]: row})
        own = (F.public(limb, [1 << 16 * i for i in range(LIMBS)]) * picked).sum(limb, columns)
        return F.public(F.card, 1 * (np.arange(cards) == card)) * (own if less is None else own - F.public(axis, less))

    once, words, limb = Once(F), w["word_rows"], axes(limb=LIMBS)
    if steps := w.get("step_rows"):
        once.within(steps, ENDS, 2 * STATES - 1)
    once.within(words, LOWEST, LOWEST + 2**16 - 1)

    def tokens(a):
        most = max(last := shape["vocabulary"] - 1, 2**14 * (not F.program.toy))  # Lean has three limbs.
        once.room(a, most), once.room(last - a, most)

    tokens(numbers(axes(token=question), 0))
    if n := shape.get("classifier") or shape.get("judge"):
        tokens(numbers(axes(prompt_token=n), question + shape["probes"], long=True))
        for x in shape["start"]:
            F.rule(numbers(axes(first_token=1), question + shape["probes"], [x]))
    facts(F, shape, words, numbers)
    if "expressions" in shape:
        from functions.ends.spelled import tie

        tie(F, shape, steps, tapes)
    once.prove()


if __name__ == "__main__":
    setup, path, *tapes = (word for word in sys.argv[1:] if word[:2] != "--")
    F = plan(setup, "plans" if "--plans" in sys.argv else "--moves" in sys.argv, *tapes)
    F.write(path)
    print(F.audited or audit(path, F))
