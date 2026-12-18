# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The texts of a plan by kit.py, by the roles in which the kernel's programs read them."""

import json
import os
from functools import cache
from pathlib import Path
from subprocess import check_output, run

from plan.moves.filed import TAPE

SCHEDULES = dict(batch="proof", once="ranges", gonce="0/guard", link="0/link", glink="0/guard-link")
FIRST_TAPE = dict(batch=0, once=3, gonce=7)
APART = dict(twin=("g", "root"))
REAL = dict(batch="again", once="once2")


def tools(folder):
    """The program that has check, verify, run, ahead, pin and tape: klt, or klv in builds whose klt only compiles."""
    klt = Path(folder, "klt")
    return (
        klt if klt.exists() and "verify" in run([klt], capture_output=True, text=True).stdout else Path(folder, "klv")
    )


def shown(program):
    """The form in which a kit has the program."""
    return thin if (thin := Path(f"{program}.thin")).exists() else program


def batches(out):
    """The folders with a batch's schedule: the plan's own and its total program's, or else those of its rooms."""
    if (out / "proof.jsonl").exists():
        return [""] + ["other"] * (out / "other/proof.jsonl").exists()
    return [
        f"{path.parent.name}/{x}".rstrip("/")
        for path in sorted(out.glob("*/proof.jsonl"))
        for x in batches(path.parent)
    ]


def texts(out, room=""):
    found = {role: out / (room * (role == "batch")) / f"{name}.jsonl.moves" for role, name in SCHEDULES.items()} | dict(
        laid=out / room / "proof.jsonl.model.laid", glaid=out / room / "proof.jsonl.safeguard.laid"
    )
    found |= {
        second: real for role, second in REAL.items() if (real := found[role].with_suffix(".moves.real")).exists()
    }
    for role, first in FIRST_TAPE.items():
        with open(shown(found[role].with_suffix(""))) as file:
            tape = json.loads(next(file)).get("tape", {})
        found |= {f"tape{first + d}": out / "0/tapes" / digest for d, digest in enumerate(tape.get("files", ()))}
    for name in (name for kind, name, *_ in tape.get("listed", ()) if kind == "bytes"):
        found[f"tape{TAPE}"] = out / "0/tapes" / name
    assert all(
        x.parent == out / "0/tapes" for role, x in found.items() if role.startswith("tape")
    ), "a tape has a plain name"
    said = out / room / "proof.jsonl.spec"
    return found | ({"spec": said, "files": out / "0/tapes"} if said.exists() else {})


def digest(kind, role, moves, tapes, **others):
    """What a plan or frame says of these files, or nothing. 'tapes' has the files by number."""
    if not (os.environ.get("KLT") and os.path.exists(moves)):
        return ""
    real = {REAL[role]: f"{moves}.real"} if os.path.exists(f"{moves}.real") else {}
    words = [
        f"{role}={moves}".removeprefix("batch="),
        *(f"{key}={path}" for key, path in (real | others | {f"tape{d}": x for d, x in tapes.items()}).items()),
    ]
    return asked(
        (Path(os.environ["KLT"].split()[0]).with_name("klt"), kind, *words),
        *(
            os.stat(path).st_mtime_ns
            for path in (
                moves,
                *others.values(),
                *tapes.values(),
                *Path(moves).parent.glob(f"{Path(moves).name}.keyed"),
            )
        ),
    )


@cache
def asked(words, *times):
    """Once for each state of the files."""
    return bytes.fromhex(check_output(words, text=True)).hex()


def one_time(path, moves, tape, folder):
    """The role, the schedule and the files of a one-time program."""
    with open(path) as file:
        role = "g" * any('"op":"once"' in line and '"safeguard"' in line for line in file) + "once"
    tapes = {FIRST_TAPE[role]: folder / name / "addresses" for name in tape.get("folders", ())}
    return role, moves, tapes | {TAPE: folder / name for _, name, *_ in tape.get("listed", ())}


def of_pair(once, link):
    once = (
        os.path.realpath(f"{once}.thin").removesuffix(".thin").removesuffix(".class")
    )  # A class's later models have no schedule.
    with open(once) as file:
        tape = json.loads(next(file)).get("tape", {})
    role, *files = one_time(once, f"{once}.moves", tape, Path(once).with_name("tapes"))
    return digest("bound", role, *files, **{role.replace("once", "link"): f"{link}.moves"})


def apart(out):
    """For a twin with a schedule: it, and the words for its further texts."""
    return {
        kind: (
            out / f"0/{kind}.jsonl.moves",
            f"b.laid={laid}",
            f"b.{g}once={out}/0/{name}.jsonl.moves",
            f"b.{g}link={out}/0/{name}-link.jsonl.moves",
        )
        for kind, (g, name) in APART.items()
        if (laid := out / f"0/{name}.laid").exists()
    }


def labels(out, room=""):
    """What the proofs hash first, in the order of "emit labels"."""
    line = lambda name, kind: Path(out, f"{name}.jsonl.moves.{kind}").read_text().split("\n")[kind != "bound"]
    bound = lambda name: bytes.fromhex(line(name, "bound")).decode()
    once = [x for name in ("ranges", "0/guard") for x in (bound(name), line(name, "keyed"))]
    batch = [line(Path(room, "proof"), kind) for kind in ("texts", "keyed")]
    return once + batch + [x for _ in apart(out) for x in (bound("0/root"), line("0/twin", "texts"))]


def ends(out, room=""):
    return "ends=" + ",".join(x[-64:] for x in (labels(out, room) + ["0" * 64] * 2)[:8])


def words(out, room=""):
    (_, batch), *others = texts(out, room).items()
    return [batch, *(f"{role}={path}" for role, path in others)]
