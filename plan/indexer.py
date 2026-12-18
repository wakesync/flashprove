# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The program by which the thick verifier checks an index's seal (spec/PROTOCOL.md, section 13).

    python3 -m plan.indexer SETUP PROGRAM

It has no proof. The verifier takes the seal, and the files under their digests (--seal, --tapes).
"""

import json
import re
import sys
from ast import literal_eval
from itertools import accumulate
from pathlib import Path
from tempfile import TemporaryDirectory

from plan.named import tagged
from plan.program import Program, log2

SIZES = r"cards (\d+), code (\d+), rows of (\d+), blocks of (\d+), matrices (\[.*\])"


def program(frame, toy, tape=None):
    return engine(frame, toy, tape).p


def engine(frame, toy, tape):
    """It follows from the frame and the tape's header."""
    from plan.filed import Filed
    from plan.short import Short
    from plan.tape import Tape

    def weigh(c, tensors, reads=(), **source):
        firsts = [0, *accumulate(part.axes["row"] for part in c.long_rows.parts)]
        places = [
            dict(row=firsts[part], first=first, len=c.long_rows.parts[part].axes["col"], pitch=c.long_rows.pitch(x))
            for x in tensors
            for part, first in [c.long_rows.where[x]]
        ]
        fields = dict(out=c.true.spot(), rows=c.rows, z=c.z.spot(), len=length // cards, tensors=places, **source)
        p.emit("weighindex", fields, [c.true, c.z, *reads], [c.true], can="v")

    *numbers, matrices = re.search(SIZES, frame).groups()
    (cards, n, length, block), matrices = map(int, numbers), literal_eval(matrices)
    p = Program("index", cards, toy)
    e = Short(
        p,
        once="index",
        thin=False,
        block=block * (16 if toy else 1),
        index_running=length,
        index_rate_bits=log2(n) - log2(length),
    )
    del p.beginning.fields["bound"]
    if matrices:
        e.index.declare(matrices, lay=False)
    if tape:
        form = Tape(e, tape["unit"], *tape["blocks"])
        form.folder = next((f"tapes/{x}" for x in tape.get("folders", ())), form.folder)
        digits = form.give()
    files = {filed.give(): filed for _, *what in (tape or {}).get("listed", ()) for filed in [Filed(e, *what)]}
    for c in e.given.values():
        c.true = p.zero(p.field("true", True, **c.answers.axes))
    for i, (x, side) in enumerate(e.index.sides if matrices else ()):
        c, K = e.index.commitment, e.index.matrix(p, x, side, False)
        source = dict(matrix=K.name, bits=e.index.bits(x), block=block)
        weigh(c, c.long_rows.tensors[4 * i : 4 * i + 4], [K], **source)
    if tape:
        weigh(digits, digits.long_rows.tensors, file=tape["files"][0], gates=form.gates, bits=form.widths)
    for c, filed in files.items():
        weigh(c, c.long_rows.tensors, bytes=filed.name, height=filed.rows, width=filed.length)
    for c in e.given.values():
        gap = p.zero(p.field("gap", card=cards, **c.answers.axes))
        p.sum(gap.by_card("card"), p.sum(c.true, c.answers, scale=-1, add=True), add=True)
        p.check(gap)
    p.header["index"] = frame
    return e


def laid(frame, toy, tape=None):
    """The frame, which ends in the program's digest."""
    frame = frame.partition(", laid as ")[0]
    with TemporaryDirectory() as folder:
        program(frame, toy, tape).write(path := Path(folder, "index"))
        return f"{frame}, laid as {tagged(path.read_bytes().partition(b"\n")[2])}"


def named(header):
    return {key: header[key] for key in ("index", "described") if key in header}


def own_setup(once):
    """The setup of a one-time program's index, from its header."""
    from plan.tie import commit_stacks

    e = engine(once.get("described", once["index"]), once["toy"], once["tape"])
    p = Program("index/setup", once["cards"], once["toy"])
    p.header |= e.index.header | named(once) | {"holds": dict(matrices=[], tape=once["tape"], pools=once["pools"])}
    commit_stacks(p, e.index.makers)
    return p


def plan(setup):
    header, *lines = map(json.loads, open(setup))
    p = program(header.get("described", header["index"]), header["toy"], tape := header["holds"].get("tape"))
    p.header |= named(header)
    p.header |= {"taped": [tape, header["holds"]["pools"]]} if tape else {}
    assert {(x.fields["keep"], x.fields["rows"], x.fields["n"]) for x in p.lines if x.op == "given"} == {
        (x["keep"], sum(part["rows"] for part in x["parts"]), x["n"])
        for x in lines
        if x["op"] == "commit" and x["stack"] == "index"
    }
    return p


if __name__ == "__main__":
    from plan.audit import audit

    plan(sys.argv[1]).write(sys.argv[2])
    print(report := audit(sys.argv[2]))
    sys.exit("FAILS" in report)
