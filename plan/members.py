# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A class's folder of programs, and in it a folder for each model that proves (spec/HIDING.md, section 6)."""

import json
import os
import re
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

from plan import thin, unwritten
from plan.common import NAMES, early, held, seal
from plan.first_visit import bind, header_of, name_index, run
from plan.named import laid_as
from plan.words import unite

FOLLOWED = "class", "class.thin", "names"
waiting = []  # Batches go first, since they take longest.


def rooms(out):
    """Those of a class of several lengths, in the order of their tapes, or else the one without a name."""
    if (out / "proof.jsonl.class").exists():
        return [""]
    found = [path.parent.name for path in out.glob("*/proof.jsonl.class") if not path.parent.name.isdigit()]
    return sorted(found, key=lambda name: header_of(out / name / "proof.jsonl.class")["tape"]["room"])


def batches(out):
    return [str(Path(room, "proof")) for room in rooms(out)]


def find_words(out, lengths, find, room, grounds=""):
    """find(length, folder) writes its words. All plans start from one list for all lengths, whichever rooms they have."""
    if not (mark := out / "proof.jsonl.grounds").exists() or mark.read_text() != grounds:
        with TemporaryDirectory(dir=out, prefix="found") as top, ThreadPoolExecutor() as pool:
            [*pool.map(partial(held, room, find), lengths, found := [Path(top, n) for n in lengths])]
            unite(out / "proof.jsonl", [x / "found" for x in found], share=int((found[0] / "found.share").read_text()))
        mark.write_text(grounds)


def own(out, home, name):
    """The model's program of that name, or else the class's."""
    return path if (path := home / f"{name}.jsonl").exists() else out / f"{name}.jsonl"


def served(out, home):
    """The batches for which a model has programs. Folder 0 takes those of the class."""
    return [name for name in batches(out) if (home / f"{name}.jsonl").exists()] or batches(out)


def lay(out):
    """The batch's frame gets the layout that the one-time schedule wrote."""
    if (text := out / "ranges.jsonl.moves.laid").exists():
        for name in (all := batches(out)):
            assert (own := out / f"{name}.jsonl.model.laid").read_text() in (
                text.read_text(),
                (out / "ranges.jsonl.model.laid").read_text(),
            ), "the two lay their tensors differently"
            own.write_text(text.read_text() + "".join(x.read_text() for x in out.glob("ranges.jsonl.sample")))
        programs, names = [out / f"{name}.jsonl" for name in all], rooms(out)
        laid_as(header_of(out / "ranges.jsonl")["model"][-64:], *programs, *(out / name / "setup.jsonl" for name in names))
        seal(out, names, names) if any(names) else thin.seal(*programs, [out / "0/tape"], [out / "setup.jsonl"])
    headers = (header_of(thin.public(out / f"{name}.jsonl")) for name in (*batches(out), "ranges"))
    if len({(x["model"], x["form"]) for x in headers}) > 1:
        sys.exit("a batch reads other words than the one-time program tests")


def in_turn(home, batch, once):
    """The one-time program starts from the batch's words, as soon as these are written. Returns both results."""
    *_, last = words = [home / f"proof.jsonl.{ending}" for ending in ("words", "names", "axes")]
    last.unlink(missing_ok=True)
    with ThreadPoolExecutor(1) as pool:
        second = early(
            first := pool.submit(batch), last.exists, lambda: [thin.digest(x.read_bytes()) for x in words], once
        )
        return first.result(), second


def both(out, home, plan):
    """Plans the batch and the one-time program in the sizes of the class's tapes."""

    def following(name, key, room, more={}):
        header = header_of(thin.public(program := out / f"{name}.jsonl"))
        sizes = " ".join(map(str, [header["tape"]["unit"], *header["tape"]["blocks"]]))
        env = os.environ | {key: sizes} | more
        return held(room * (not header["toy"]), plan, name, {"follows": str(program)}, env, line=waiting)

    if any(names := rooms(out)):
        shared = lambda n: {"COMMON": json.dumps({"room": n})}
        with ThreadPoolExecutor() as pool:
            found = [*pool.map(lambda n: following(f"{names[n]}/proof", "TAPE", 21e9, shared(n)), range(len(names)))]
        made = [path for name in names if (path := home / name / "proof.jsonl").exists() > Path(f"{path}.shut").exists()]
        if not made:  # No room serves it, but the audit of the one-time program reads it.
            following(f"{names[0]}/proof", "TAPE", 16e9, {"WORDS": "1"})
            made = [home / names[0] / "elsewhere"]
        unite(home / "proof.jsonl", made, out / "proof.jsonl")
        return *found, following("ranges", "THIN", 13e9)
    return in_turn(home, partial(following, "proof", "TAPE", 18e9), partial(following, "ranges", "THIN", 13e9))


def unsealed(out):
    """What samples read of a class. Seals change only digests in the headers."""
    found = []
    for path in (out / f"{name}.jsonl.{ending}" for name in (*batches(out), "ranges") for ending in FOLLOWED):
        header, _, lines = path.read_bytes().partition(b"\n")
        header = json.loads(header)
        if lines:
            header |= dict(plan=0, texts=0, written=0, tape=header["tape"] | {"files": 0})
            header["model"] = header["model"].rpartition(", laid as ")[0]
            header["index"] = re.sub(NAMES, "", header.pop("described", header.get("index", ""))).partition(", laid as ")[0]
        found += header, thin.digest(lines)
    return found


def join(out, home, plan):
    """plan(name, settings, environment) writes the model's program of that name into home."""

    def whole(name, *words):
        plan(name, *words)
        if (path := home / f"{name}.jsonl").exists():  # A room may not serve it.
            run(sys.executable, "-EP", unwritten.__file__, path)  # No line may read what none wrote.

    both(out, home, whole)
    names = [name for name in rooms(out) if (home / name / "proof.jsonl").exists()]
    names or sys.exit("None of these length keys serves the model.")
    header, lines = (home / names[0] / "setup.jsonl").read_text().split("\n", 1)
    (home / "setup.jsonl").write_text(
        thin.text(header_of(out / "setup.jsonl") | {"config": json.loads(header)["config"]}) + "\n" + lines
    )
    for path in out.glob("ranges.jsonl.index*"):
        (home / path.name).exists() or (home / path.name).symlink_to(f"../{path.name}")
    for path in out.glob("0/tape*"):
        (home / path.name).exists() or path.name == "tapes" or (home / path.name).symlink_to(f"../0/{path.name}")
    for name in filter(None, names):
        (home / name / "setup.jsonl").unlink()
    shutil.copytree(out / "0/tapes", home / "tapes", symlinks=True, dirs_exist_ok=True)


def follow(out, home):
    """The links take the plans of folder 0. The safeguard's stack has nothing of the model, so its programs are those of folder 0."""
    for name in "link.jsonl", "guard-link.jsonl":
        name_index(home / name, first := header_of(out / "0" / name))
        bind(home / name, first["plan"])
        (home / f"{name}.moves.bound").unlink(missing_ok=True)
    laid = [name for x in (*served(out, home), "ranges") if (out / (name := f"{x}.jsonl.safeguard.laid")).exists()]
    for folder, name in ("0", "link.jsonl.thin"), ("0", "guard-link.jsonl"), *(("", name) for name in laid):
        assert (out / folder / name).read_bytes() == (home / name).read_bytes(), f"{name} shows the model"
    for path in out.glob("0/guard.*jsonl*"):
        {".seal", ".fit"} & {*path.suffixes} or shutil.copy(path, home)


def keep_words(out, home):
    """The one-time program has them all. Their folder belongs among the weights."""
    for path in home / "words/all", *(Path(f"{own(out, home, name)}.words") for name in served(out, home)):
        path.parent.mkdir(exist_ok=True)
        shutil.copy(f"{own(out, home, 'ranges')}.words", path)
