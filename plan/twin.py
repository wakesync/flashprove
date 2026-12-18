# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Gives weights an ID apart from the plan (spec/PROTOCOL.md, section 13).

    python3 -m plan.twin OUT OWN [--rows [NAME ...]]

OUT is a plan's folder as kit.py makes it, and OUT/OWN gets the programs. "root.master" and "root.setup" commit the weights' rows in a folder
of their own, as a second stack. "root" is their one-time program, and "root-link" their link. These serve all plans with the same frame.
"twin" shows that the plan's weights have the same rows: prove it with --keep the plan's folder, --second that one and one request of any kind.
With --rows the frame names no function, and the root leaves these commitments out.
In a class a model's programs follow those of folder 0, and differ only in the prover's own lines.
"""

import json
import os
import re
import shutil
import sys
from functools import partial
from itertools import accumulate
from pathlib import Path
from subprocess import check_output
from types import SimpleNamespace

from plan import first_visit, link, master, thin
from plan.audit import certify
from plan.commitments import Commitments, Sheet
from plan.equation import rare
from plan.function import running
from plan.moves import kernel
from plan.moves.folding import johnson
from plan.moves.replay import write_taped
from plan.program import Array, Program, ceil_div, for_fetching, log2
from plan.tie import commit_stacks

ROWS = "root: rows alone"


def filling(setup, apart):
    """By commitment, which files fill its rows, and how."""

    def told(*lines):
        names = {}
        return re.sub(
            r'"([^"]+\.\d+)"',
            lambda x: names.setdefault(
                x[1],
                repr(
                    (len(names), data.get(x[1]), *map(rows.declared[x[1]].get, ("kind", "n", "each", "digits", "bf16")))
                ),
            ),
            json.dumps(lines),
        )

    rows, data = link.Rows(setup, "weights", Program("", 1)), {
        x["out"]: x["data"] for x in map(json.loads, open(setup)) if x.get("op") == "const"
    }
    return [
        (name, commit["len"], told(lines, commit["parts"]))
        for name, (commit, lines) in rows.commits.items()
        if name not in apart
    ]


def frame(out, own, header, apart):
    """All that gives the rows their meaning, and nothing else of a plan."""
    form = f"root: form {thin.digest(header.get('form', '').encode())}"
    if any(out.glob("*.class")):  # Each model fills the rows in its own way, so the class's frame stands for that.
        assert apart is None, "a class's rows mean nothing without the words"
        return f"{form}, placed as {header['model'][-64:]}"
    fillings = [filling(setup, apart or ()) for setup in sorted(out.glob("setup*.jsonl"))]
    assert filling(out / own / "setup.jsonl", apart or ()) in fillings, "no branch fills the rows so"
    return f"{form if apart is None else ROWS}, read as {thin.digest(repr((header['cards'], fillings)).encode())}"


def agreed(out, key, digest):
    """digest(layout, words on the ends) of the batch's program. All rooms must give the same."""
    found = set()
    for home in map(out.joinpath, kernel.batches(out)):
        _, _, question, _, *manner = (home / "proof.jsonl.moves.ends").read_text().split()
        found.add(digest(home / f"proof.jsonl.{key}.laid", (question, 0, *manner[:3] * any(map(int, manner[:3])))))
    assert len(found) == 1, "the rooms lay their tensors differently"
    return found.pop()


def laid(out, own, theirs, root, cards, named):
    """The kernel's digest of where the tensors lie in the root, and of the function if it is named. Its program klo lies beside klb."""
    firsts, code = (
        accumulate((cards * theirs[name].rows for name in sorted(theirs)), initial=0),
        next(iter(root.values())).code,
    )
    lacks = ",".join(
        f"{first}:{cards * theirs[name].rows}" for name, first in zip(sorted(theirs), firsts) if name not in root
    )
    words = (
        *johnson(code.n, code.tails + code.length, skip=code.skip),
        cards * sum(c.rows for c in root.values()),
        code.tails,
        *[f"without={lacks}"] * bool(lacks),
    )
    return agreed(out, "model", partial(asked, "model" if named else "rows", out / own / "root.laid", words))


def asked(kind, text, words, layout, ends):
    text.unlink(missing_ok=True)
    klo = Path(os.environ.get("KLB", "klb")).with_name("klo")
    return bytes.fromhex(check_output([klo, "root", kind, layout, text, *map(str, words + ends)], text=True).split()[-1]).hex()


def moves_of(out):
    home = out.joinpath(*kernel.batches(out)[:1])
    return "plans" if (home / "proof.jsonl.moves.plans").exists() else (home / "proof.jsonl.moves").exists()


def followed(out, own):
    """The frame of the class's root, if this is a model's folder."""
    return own != "0" and any(out.glob("*.class")) and first_visit.header_of(out / "0/twin.jsonl")["safeguard"]


def plan(out, own, apart=None, files=""):
    """Returns the twin and the setup. A test may give the root other files."""
    given = followed(out, own)
    header, *lines = map(json.loads, open(setup := out / own / "setup.jsonl"))
    line = next(x for x in lines if x["op"] == "commit" and x["stack"] == "weights")
    cards, toy, length, tails, cosets = (
        header["cards"],
        header["toy"],
        line["len"],
        line["tails"],
        line.get("cosets", 1),
    )
    e = Commitments(
        p := link.Lines("twin", cards, toy, for_fetching(header["config"])),
        tape="",
        thin=False,
        moves=", laid as " in given and "plans" if given else moves_of(out),
        folds=2,
        weight_running=length,
        second_running=length,
        weight_tails=tails,
        weight_cosets=cosets,
        weight_rate_bits=log2(line["n"] // cosets) - log2(length + tails),
        second_rate_bits=1 if toy else 3,
        **rare(toy),
    )
    rows, others = link.Rows(setup, "weights", p), link.Rows(setup, "weights", p)
    others.commits = {
        name: json.loads(json.dumps(x).replace('"file": "', f'"file": "{files}'))
        for name, x in rows.commits.items()
        if name not in (apart or ())
    }
    p.header |= {"safeguard": given or frame(out, own, header, apart), "thin": True}
    stacks = theirs, root = [
        {
            name: e.weights(start + name, [Array(None, {"row": sum(a["rows"] for a in x["parts"]), "col": length})])
            for name, (x, _) in side.commits.items()
        }
        for start, side in (("", rows), ("safeguard/", others))
    ]

    if e.settings.moves and not given:
        front = p.header["safeguard"] if apart is not None else "root: form of the weights"
        p.header["safeguard"] = f"{front}, laid as {laid(out, own, theirs, root, cards, apart is None)}"
    one_slot(e)

    def folded_rows(names):
        body = p.clear((sheet := Sheet(p, "folds")).add(fold=2, col=ceil_div(length, cards)))
        e.running.draw_mixes([theirs[name] for name in names])
        p.note("twin_mixes", {theirs[name]: root.get(name) for name in names}, body=body)
        for name in names:
            p.foldrows(body, theirs[name].mix, rows.parts(name, p), add=True)
        return sheet, body

    rest = []
    if apart:  # Their fold must be fixed first.
        sheet, *rest = folded_rows(apart)
        e.commit_sheet(sheet)
    sheet, body = folded_rows(root)
    folded = [sheet.add(fold=2, col=tails // cards) for _ in stacks]
    for stack, tail in zip(stacks, folded):
        total = p.zero(p.field("folded tails", True, fold=2, col=tails))
        for name, c in stack.items():
            p.sum(total, theirs[name].mix, e.weight_tail(c), add=True)
        for fold in range(2):
            p.spread(tail.at(fold=fold), total.at(fold=fold))
    p.note("twin_folds", folded, bodies=(both := ([body, *rest], [body])))
    e.commit_sheet(sheet)

    for stack, side, tail, bodies in zip(stacks, (rows, others), folded, both):
        for name, c in stack.items():
            c.parts, c.tail = side.parts(name, p), e.weight_tail(c)
            c.pos, c.columns = e.columns(c)
        p.note("weight_positions", tail)
        inside, outside, rho = e.coins(point=c.code.t), e.coins(point=2), e.coins(fold=2)
        p.note("weight_test", tail, inside=inside, outside=outside, rho=rho)
        for name, c in stack.items():
            e.constant(
                rho, theirs[name].mix, p.sum(p.sum("row", c.columns, inside), c.answers, outside, add=True), scale=-1
            )
        powers = p.zero(p.field("powers", col=tails + cards * body.axes["col"]))
        p.powers(
            p.powers(powers.slice("col", 0, tails + length), inside, pos=c.pos, n=c.code.n), outside, x=c.z, add=True
        )
        e.test_tail(tail, rho, c, inside, outside, cards)
        for x in bodies:
            e.term(x, rho, powers.slice("col", tails, powers.size - tails).share("col", cards))
    e.open_all()

    others.program = made = Program("root", cards, toy, p.header["config"])
    made.header |= {"model": "", "safeguard": p.header["safeguard"], "running": running(e.second_settings)}
    others.consts = {}
    for x in (x for x in lines if x["op"] == "const"):
        others.repeat(x, others.consts)
    commit_stacks(made, {c: partial(others.parts, name) for name, c in root.items()})
    return SimpleNamespace(engine=e, program=p, tables=[], commitments=[], exact_rules=[], stated_masks=[]), made


def one_slot(e):
    """The kernel's theorems end at a request, so there is one, with a receipt, an opening and nothing to tell."""
    with (p := e.p).beside(p.beginning):
        zeros = p.note("one_slot", p.zero(p.field("zeros", i=3)))
    p.beginning.fields["verdicts"] = zeros.spot()
    p.beginning.reads["p"].append(zeros.buffer)
    p.receipts(0, zeros)
    p.emit(
        "reveal",
        {"values": zeros.spot(), "k": (k := e.coins(apart=True)).spot(), "bits": 0},
        [zeros, k],
        can="v",
        must="v",
    )


def write(out, own, *more):
    F, setup = plan(out, own, *more)
    alone(F, out / own / "twin.jsonl", setup, "root", "safeguard")
    followed(out, own) and follow(out / "0", out / own)


def follow(first, home):
    """All that a verifier reads must be the class's. Without Lean's programs a header lacks their digest."""

    def shown(path):
        header, lines = path.read_text().split("\n", 1)
        return json.loads(header) | {"texts": 0, "written": 0}, lines

    for name in "twin.jsonl", "root.jsonl", "root-link.jsonl":
        first_visit.bind(home / name, first_visit.header_of(first / name)["plan"])
        assert shown(x := first / f"{name}.thin") == shown(home / x.name), f"{x.name} shows the model"
        shutil.copy(x, home)
        for x in filter(Path.exists, (first / f"{name}.{end}" for end in ("moves", "moves.plans"))):
            assert x.read_bytes() == (home / x.name).read_bytes(), f"{x.name} shows the model"
        for end in "bound", "texts":  # They name another plan.
            (home / f"{name}.moves.{end}").unlink(missing_ok=True)


def alone(F, batch, setup, name, stack):
    """Writes the batch, and of the stack that has no format both setups, its tie and its link.
    These two get a process each, since a schedule's bytes follow what was planned before it."""
    if moves := F.engine.settings.moves:
        write_taped([F], batch, partial(F.program.write, batch))
    else:
        F.program.write(batch)
        thin.write(batch)
    print(certify(batch))
    name = batch.with_name(name)
    setup.write(path := Path(f"{name}.setup.jsonl"))
    master.write(path, Path(f"{name}.master.jsonl"))
    for file in (files := [Path(f"{name}.jsonl"), Path(f"{name}-link.jsonl")]):
        words = ["--first"] * (file == files[0]) + ["--moves"] * bool(moves) + ["--plans"] * (moves == "plans")
        check_output(
            [sys.executable, "-m", "plan.link", path.resolve(), file.resolve(), stack, "--thin", *words],
            cwd=first_visit.ROOT,
        )
    first_visit.pair(*files)


if __name__ == "__main__":
    write(Path(sys.argv[1]), sys.argv[2], *[sys.argv[4:]] * bool(sys.argv[3:]))
