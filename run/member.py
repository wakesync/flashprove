# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Whether a released model can join a class, and how close it then is (guide/your-model.md).

    python3 start.py member CHECKPOINT                             looks at sizes, words and chat form, in under a minute and without a GPU
    python3 start.py member CHECKPOINT FOLDER [--samples FILE]     also converts, fills and scores it, on one GPU

--ahead ends behind the conversion, --class names another class than hidden: a model's file, or hidden-8K, hidden-128K (scored at 16K alone) or hidden-bf16 (only a look), --samples is run/samples.py's OWN, and --safeguards and --turn are as in run/setup.py. The same call goes on behind the last step that ended.
The last line begins with FITS (exit code 0), REFUSED (1), FAILED if a step broke off (2), or MISSING (3). run/all.py takes FOLDER/converted.
"""

import argparse
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from own import begun, loads, sheltered
from functions.ints import known
from functions.menu import classes, look as looks
from functions.menu.look import Misfit, check_kind, look
from functions.super.format import CHAINED, TOP_GRADE
from run import examples, fill, guard, samples, text
from statement import members, spec, specified
from statement.source import of as source_of

KINDS = {"ints": "twelve", "super": "super", "wide": "other"}  # of run/convert.py


def looked(name, checkpoint):
    """The converter's kind, and the width of the stream."""
    settings = classes.listed(name)
    try:
        family, frame = look(settings, checkpoint)
    except Misfit as reason:
        sys.exit(f"REFUSED: {reason}")
    if family not in KINDS:
        sys.exit(f"REFUSED: the family {family} has no texts yet")
    if reason := text.refusal(checkpoint, settings["safeguard"]["question"]):
        sys.exit(f"REFUSED: {reason}")
    return KINDS[family], frame and frame["shape"]["width"]


def outside(checkpoint, model, **padded):
    """Why the checkpoint's source text doesn't fit this model text, or why it has none. Angles without a word are left to off_menu."""
    try:
        try:
            own = source_of(checkpoint, **padded)
        except Misfit:
            own = source_of(checkpoint, **padded, rope_scaling=None, partial_rotary_factor=1)
        members.converted(spec.source(own), specified.load(Path(model)))
    except (spec.Error, Misfit) as why:
        return "; ".join(map(str, why.args))


def admitted(kind, checkpoint, fixes={}, model=None):
    """MODEL is the text of keys in bf16."""
    if kind == "hybrid" and not text.told(Path(checkpoint, "config.json")).get("drawn"):
        (reason := text.refusal(checkpoint)) and sys.exit(f"REFUSED: {reason}")
    try:
        check_kind(kind, checkpoint)
    except Misfit as reason:
        sys.exit(f"REFUSED: {reason}")
    (why := model and outside(checkpoint, model)) and sys.exit(f"REFUSED: {why}")
    if kind in ("exact", "hybrid") and fixes and known.words_of(checkpoint)["model_type"] != "nemotron_h":
        from functions.exact.frame import off_menu

        (why := off_menu(checkpoint, fixes)) and sys.exit(f"REFUSED: {why}")


def unserved(weights, config):
    """What the formats admit and the GPU prover can't prove, in words. CONFIG is that of keys in bf16."""
    for path in weights.glob("layer*/super/grade"):
        if np.fromfile(path, np.uint8).max() > TOP_GRADE:
            return f"{path} has grades outside 0 to {TOP_GRADE}, which the GPU prover can't serve"
    for path in weights.glob("layer*/super/shared_down"):
        low, high = np.fromfile(path, np.int8).reshape(2, -1)
        if abs(low + 256 * high.astype(np.int32)).max() > CHAINED:
            return f"{path} has entries over {CHAINED} in size, which the GPU prover can't serve"
    if config and "pushes" in config:
        from functions.far.takes import unserved

        return unserved(*(config["cards"] * len(x) for x in json.loads((weights / "private.json").read_text())["config"]["live"].values()))


def pairs(checkpoint):
    """Whether long bf16 takes it too."""
    try:
        return not check_kind("long", checkpoint)
    except Misfit:
        return False


def disk(checkpoint, width):
    """GiB that the converted and filled files take."""
    hidden = known.words_of(checkpoint)["hidden_size"]
    try:
        return 20 + (
            int(1.2 * (width or hidden) / hidden * sum(path.stat().st_size for path in known.files_of(checkpoint)))
            >> 30
        )
    except Misfit as reason:
        sys.exit(f"REFUSED: {reason}")


def asked(chat, length, own=None, clear=None):
    """The fillers with the safeguard's question and the all-clear word, in the checkpoint's numbers."""
    question = path.read_text().strip() if own and (path := own / "question").exists() else None
    clear = chat.turn(text.ASKED + chat.answer[0], reply=chat.answer[1])[-1] if clear is None else clear
    other = dict(zip(chat.moved, chat.moved[::-1]))
    rows = (
        (x := fill.filler(chat, which))["prompt"] + x["reply"] + (guard.numbered(own, "question", length, chat) or guard.worded(chat, question, length, clear)) + [clear]
        for which in range(len(fill.TEXTS))
    )
    return [[chat.own_start, *(other.get(x, x) for x in row[1:])] for row in rows]


def joined(rows, length):
    """For a class of longer requests, the rows also follow one another."""
    if length < 1024:
        return []
    every = [row for listed in rows.values() for row in listed]
    tokens = [x for row in every for x in row[1:]]
    cuts = range(0, max(len(tokens) - length, 1), length - 1)
    return [{"joined": [[every[0][0], *tokens[at : at + length - 1]] for at in cuts[:2]]}]


def scored(name, checkpoint, converted, weights, words, own, out, turn=(), safeguard=None, clear=None):
    """Its figures go to OUT/score. Returns the last line, if the bar is met."""
    out.mkdir(exist_ok=True)
    chat, kept = text.Chat(words), (
        json.loads(path.read_text())[2:] if (path := converted / "steered").exists() else []
    )  # The converter has set them aside.
    settings, rows = classes.listed(name), (kept or samples.rows(chat, samples.read(own)))[-1]
    further = joined(rows, looks.tried(settings, loads((weights / "model.json").read_text())["family"]) - 1)
    rows = rows | {"asked": asked(chat, settings["safeguard"]["question"], safeguard, clear)}
    (held := out / "held.json").write_text(json.dumps([rows, *further]))
    (out / "score").write_text("")
    done = subprocess.run(
        [
            *turn,
            "sh",
            "-c",
            'exec "$@" > "$0"',
            out / "score",
            sys.executable,
            "-m",
            "functions.menu.score",
            name,
            checkpoint,
            weights,
            held,
            *map(str, chat.moved),
        ],
        cwd=ROOT,
    )
    last = ["", *(out / "score").read_text().splitlines()][-1]
    if done.returncode:
        stop(last if last.startswith(("TOO FAR", "NOT CLEARED")) else None, out / "score")
    return last


def stop(reason, path):
    print(
        f"REFUSED: {reason} ({path})"
        if reason
        else f"FAILED: a step broke off, and {path} or the lines above may say why"
    )
    sys.exit(1 if reason else 2)


def step(place, *words, turn=()):
    if not (done := place.with_suffix(".done")).exists():
        print("==", place.name, flush=True)
        if place.exists() and place.name != "converted":
            place.rename(tempfile.mkdtemp(prefix=f"{place.name}.broken.", dir=place.parent))
        (log := place.with_suffix(".log")).write_text("")
        if code := subprocess.run(
            [*turn, "sh", "-c", 'exec "$@" 2> "$0"', log, sys.executable, *words], cwd=ROOT
        ).returncode:
            print("It was killed, most likely for memory.\n" * (code in (-9, 137)), end="")
            stop(["", *log.read_text().splitlines()][-1].partition("It doesn't fit: ")[2], log)
        done.touch()
    return place


if __name__ == "__main__":
    parser, absolute = argparse.ArgumentParser(usage=__doc__), lambda path: Path(path).resolve()
    parser.add_argument("checkpoint", type=absolute)
    parser.add_argument("folder", type=lambda path: sheltered(path).resolve(), nargs="?")
    parser.add_argument("--samples", type=absolute)
    parser.add_argument("--guard", type=absolute)
    parser.add_argument("--class", dest="name", default="hidden")
    parser.add_argument("--turn", type=shlex.split, default=[])
    parser.add_argument("--ahead", action="store_true")
    o = parser.parse_args()
    os.umask(0o77)
    if o.name == "hidden-bf16":
        admitted("hybrid", o.checkpoint, examples.common(o.name)["fixes"])
        sys.exit(print("FITS by its kind, angles and chat form. ./fp fits tests its sizes, and nothing is converted."))
    kind, width = looked(o.name, o.checkpoint)
    if base := not text.template(o.checkpoint)[0]:
        print("It has no chat template. Many such models don't answer the safeguard's question, which rules them out.")
    if not o.folder:
        sys.exit(print("FITS by its sizes, words and chat form. Its values can still rule it out."))
    if not (ROOT / "build/prove").exists():
        parser.exit(3, "MISSING: build/prove, which start.py builds\n")
    words, converted, cells, weights = map(begun(o.folder).joinpath, ("text", "converted", "cells", "weights"))
    (source := o.folder / "source").exists() or source.write_text(repr((o.checkpoint, o.name, o.samples)))
    if source.read_text() != repr((o.checkpoint, o.name, o.samples)):
        sys.exit(f"{o.folder} was begun with another checkpoint, class or samples")
    if not converted.exists() and (due := disk(o.checkpoint, width)) > (free := shutil.disk_usage(o.folder).free >> 30):
        parser.exit(3, f"MISSING: about {due} GiB of disk, where {free} are free\n")
    step(words, "-m", "run.text", o.checkpoint, words, str(classes.listed(o.name)["ends"]["start"]))
    if base and kind == "other":
        rows = asked(text.Chat(words), classes.listed(o.name)["safeguard"]["question"], o.guard)
        step(o.folder / "asked", "-m", "functions.menu.score", o.checkpoint, json.dumps(rows), turn=o.turn)
    step(
        converted,
        "run/convert.py",
        kind,
        o.checkpoint,
        converted,
        *[o.name, words, *filter(None, [o.samples])] * (kind == "other"),
        *[o.name] * (kind != "other"),
        turn=o.turn,
    )
    o.ahead and sys.exit(print("FITS so far. It is neither filled nor scored."))
    own = step(cells, "-m", "functions.ints.cells", converted, cells, "bent") if kind == "twelve" else converted
    step(weights, "-m", "functions.menu.member", o.name, own, weights)
    (why := unserved(weights, None)) and stop(why, weights)
    scored(o.name, o.checkpoint, converted, weights, words, o.samples, o.folder, o.turn, o.guard)
    print((o.folder / "score").read_text() + "FITS")
