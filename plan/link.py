# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Ties a copy of a stack to its master, and proves nothing else (spec/PROTOCOL.md, section 13).

    python3 -m plan.link SETUP PROGRAM [STACK] [--thin] [--moves [--plans]] [--first]

When a copy's tails are used up, the prover runs the setup again, into a new folder with the same subfolder "master",
and then this program. --first is for the first copy of a stack that has no format.

The verifier must plan SETUP itself.
But the proof names one plan, so the prover's program takes that of the verifier's (plan/named.py).
The prover must never copy a folder or restore an older state of it,
since the folder counts how much of its tails is used up.
"""

import json
import sys
from functools import partial
from itertools import count
from types import SimpleNamespace

from plan import codes, thin
from plan.audit import certify
from plan.commitments import Commitments, Sheet
from plan.function import RUNNING
from plan.moves.replay import replay, write_taped
from plan.master import master_lines
from plan.program import Array, Buffer, Program, ceil_div, log2
from plan.tie import Tie


class Lines(Program):
    """Its strings don't depend on how many buffers the prover needs, which would show a branch."""

    def __init__(self, *args):
        super().__init__(*args)
        self.readers = count(1)

    def first(self, label=None):
        return super().first(label or next(self.readers))


class Rows:
    """Makes a stack's rows as a setup program does."""

    def __init__(self, path, stack, program):
        header, *lines = master_lines(path)
        key = "safeguard" if stack == "safeguard" else "model"  # It serves all plans.
        program.header |= {"model": ""} | {key: header.get(key, "")}
        self.program, self.declared, self.consts, self.commits, waiting = program, {}, {}, {}, []
        for line in lines:
            if line["op"] == "buf":
                self.declared[line["name"]] = line
            elif line["op"] == "const":
                self.repeat(line, self.consts)
            elif line["op"] in ("commit", "evaluate", "save"):
                if line["op"] == "commit" and line["stack"] == stack:
                    self.commits[line["keep"]] = line, waiting
                waiting = []
            elif line["op"] != "random" or line["key"] == "master2":  # a blank row, but no tails
                waiting.append(line)

    def repeat(self, line, buffers):
        """Writes a line of the setup, on these buffers or on new ones."""
        used = []

        def renamed(x):
            if isinstance(x, dict):
                return {
                    key: value if key == "args" else renamed(value)
                    for key, value in x.items()
                    if key not in ("op", "who", "tag")
                }
            if isinstance(x, list):
                return list(map(renamed, x))
            if x not in self.declared:
                return x
            if x not in buffers:
                buffers[x] = Buffer(
                    f"{x}.{self.program.label()}", *map(self.declared[x].get, ("kind", "n", "each", "digits", "bf16"))
                )
            used.append(buffers[x])
            return buffers[x].name

        self.program.emit(line["op"], renamed(line), used, can="p", must="p")

    def parts(self, name, program, dealt=True):
        (commit, lines), buffers = self.commits[name], dict(self.consts)
        if not dealt:
            *lines, commit = lines
        for line in lines:
            self.repeat(line, buffers)
        return [
            (
                Array(
                    buffers[a["b"]],
                    {"row": a["rows"], "col": a["len"]},
                    {"row": a["stride"], "col": 1},
                    a.get("o", 0),
                    a.get("c", 0),
                )
                if a["len"]
                else program.zero(program.ints("empty rows", 1, row=a["rows"], col=min(commit["len"], 1024)))
            )
            for a in commit["parts"]
        ]


class Link(Rows):
    def __init__(self, path, stack, **settings):
        header = json.loads(open(path).readline())
        name = "guard" if stack == "safeguard" and header["name"] != "root" else header["name"]
        self.engine = Commitments(
            Lines(name + "/link", header["cards"], header["toy"], header["config"]), once=stack, **settings
        )
        super().__init__(path, stack, self.engine.p)

    def declare(self, name):
        commit, _ = self.commits[name]
        return self.engine.weights(
            name, [Array(None, {"row": sum(a["rows"] for a in commit["parts"]), "col": commit["len"]})]
        )

    def finish(self):
        """Commits two folds of all rows, and tests both against the master and the first against the copy's values."""
        e, p, cards, sheet = self.engine, self.program, self.program.cards, Sheet(self.program, "folds")
        makers = {self.declare(name): partial(self.parts, name) for name in self.commits}
        n, t, tails, length, *_ = max(c.code for c in makers)
        assert all((commit["n"], commit["tails"]) == (n, tails) for commit, _ in self.commits.values())
        Tie(e, makers)
        body, total = p.clear(sheet.add(fold=2, col=ceil_div(length, cards))), p.zero(
            p.field("folded tails", True, fold=2, col=tails)
        )
        e.running.draw_mixes(makers)
        p.note("weight_mixes", {c: c.coins for c in makers}, on_fold=None)
        for c, make in makers.items():
            c.tail = e.weight_tail(c)
            p.foldrows(body, c.mix, make(p), add=True)
            p.sum(total, c.mix, c.tail, add=True)
        folded = sheet.add(fold=2, col=tails // cards)
        for fold in range(2):
            p.spread(folded.at(fold=fold), total.at(fold=fold))
        p.note("lay_fold", self, body=body, tail=folded)
        e.commit_sheet(sheet)

        for c, make in makers.items():
            c.parts = make(p)
            c.pos, c.columns = e.columns(c)
        p.note("weight_positions", self)
        inside, outside, rho = e.coins(point=t), e.coins(point=2), e.coins(fold=2)
        p.note("weight_test", self, inside=inside, outside=outside, rho=rho)
        for c in makers:
            e.constant(rho, c.mix, p.sum(p.sum("row", c.columns, inside), c.answers, outside, add=True), scale=-1)
        powers = p.zero(p.field("powers", col=tails + cards * body.axes["col"]))
        p.powers(p.powers(powers.slice("col", 0, tails + length), inside, pos=c.pos, n=n), outside, x=c.z, add=True)
        e.test_tail(folded, rho, c, inside, outside, cards)
        e.term(body, rho, powers.slice("col", tails, powers.size - tails).share("col", cards))
        e.tie.join(body.at(fold=0), length)
        e.open_all()


def plan(setup, stack="weights", moves=None, plans=False, later=True, **more):
    """'moves' is a path for the kernel's schedule. A stack without a format has this for its first copy too."""
    header, *lines = master_lines(setup)
    line = next(line for line in lines if line["op"] == "commit" and line["stack"] == stack)
    settings, length = (
        dict(
            moves="plans" if plans else bool(moves),
            weight_tails=line["tails"],
            **{key: header["running"][key] for key in RUNNING},
        ),
        line["len"],
    )
    length = settings["weight_running"] if codes.runs(length, SimpleNamespace(**settings)) else length
    link = Link(setup, stack, weight_rate_bits=log2(line["n"]) - log2(length + line["tails"]), **settings | more)
    link.program.header["link"] = later
    link.engine.copy_cosets = max(x.get("cosets", 1) for x in map(json.loads, open(setup)) if x.get("stack") == stack)
    link.finish()
    if moves and more.get("thin"):
        write_taped([link], path := moves.removesuffix(".moves"), partial(link.program.write, path))
        link.program.write = lambda path: None
    elif moves:
        replay(link).run().write(moves)
    return link.program


if __name__ == "__main__":
    setup, path, *words = (word for word in sys.argv[1:] if word[:2] != "--")
    plan(
        setup,
        *words,
        moves="--moves" in sys.argv and f"{path}.moves",
        plans="--plans" in sys.argv,
        later="--first" not in sys.argv,
        thin="--thin" in sys.argv,
    ).write(path)
    "--moves" in sys.argv or thin.write(path)
    print(certify(path))
