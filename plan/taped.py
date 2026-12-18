# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Plans a batch with a tape of the right size, compiles it and seals it (spec/MACHINE.md, section 17).

    python3 -m plan.taped OUT [SIZES] -- PLANNER ...

PLANNER writes OUT/proof.jsonl and OUT/setup*.jsonl. It runs with TAPE set to SIZES, "unit n16 n2 n1 nx". Without these, or with
too small ones, it looks for sizes that fit; after given sizes it tries only once more. Prints them. The tape goes to OUT/0/tape.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory
from threading import Event

from plan import thin, tried_masks
from plan.blind import random_layout
from plan.moves.kernel import FIRST_TAPE
from plan.program import ceil_div, log2

VERIFIER = Path(__file__).resolve().parent.parent / "verifier/target/release/verifier"
ROOMY, UNITS = "16 1 1 1 200", 256  # to count the records; about so many units of gates on a card
early = {}  # by program, its folder and result


def compiled(program, folder, own):
    """The tape's records by block, and whether they fit."""
    folder.mkdir(parents=True, exist_ok=True)
    done = subprocess.run(
        [VERIFIER, thin.public(program), "--tape", folder, "--tapes", folder.parent],
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if (
        not (found := re.search(r"(\d+ products in \d+ gates), records (\[.*?\])", done.stdout))
        or done.returncode != 6
        and "has room" not in done.stdout
    ):
        sys.exit(f"no tape {own}: {done.stdout[-400:]}")
    print(f"tape {own}: {found[1]}, records {found[2]}", flush=True)
    return json.loads(found[2]), done.returncode == 6


def by_kernel(moves, out):
    return subprocess.run([*os.environ["KLT"].split(), moves, out], stdout=subprocess.PIPE, text=True)


def head_of(moves):
    with open(moves, "rb") as file:
        return [line for i, line in zip(range(4), file) if i != 2]


def listed(moves):
    """The program emit, with the set, key and role under which plan/compiled.txt has the schedule."""
    emit, name = Path(os.environ["KLT"].split()[0]).with_name("emit"), thin.digest(b"".join(head_of(moves)))
    rows = map(str.split, Path(__file__).with_name("compiled.txt").read_text().splitlines())
    return next(([emit, *x[1:]] for x in rows if x[0] == name), None)


def from_text(moves, folder, emit, name, key, role):
    """The circuit of the text in readable/. The schedule gets the text's definitions, by which klv takes it."""
    with working(moves.removesuffix(".moves")) as work:
        if not emit.exists() or subprocess.run([emit, "circuits", name, key, work, f"{role}={moves}"]).returncode:
            sys.exit(f"No keys: {emit} is missing or failed, and the listed circuit is its work (python3 run/lean.py build)")
        made = Path(work, f"tape{FIRST_TAPE[role]}")
        shutil.copytree(made, folder, ignore=lambda *_: [role], dirs_exist_ok=True)
        with open(moves, "rb") as old, open(f"{moves}.part", "wb") as new:  # A schedule .real is a link to this one.
            new.write(old.readline() + (made / role).read_bytes())
            shutil.copyfileobj(old, new)
        os.replace(f"{moves}.part", os.path.realpath(moves))
    return [], [True]


def working(program):
    """What a kill leaves must not lie among the length keys."""
    (home := Path(program).with_name("0") if Path(program).stem in ("proof", "ranges") else Path(program).parent).mkdir(parents=True, exist_ok=True)
    return TemporaryDirectory(dir=home)


def with_tapes(program, plan, env):
    """Runs plan(env). The tapes rest on the schedule's first lines alone, so the kernel starts on these while the rest is written."""

    def watch():
        while not ended.wait(1):
            if head.exists():
                return not listed(head) and by_kernel(head, head.with_name("early"))

    if not env.get("KLT"):
        return plan(env)
    work, ended = working(program), Event()
    with ThreadPoolExecutor() as pool:
        head = Path(work.name, "head").absolute()
        watched = pool.submit(watch)
        try:
            plan(env | {"HEAD": str(head)})
        finally:
            ended.set()
    early[program] = work, watched.result()


def all_compiled(program, folders):
    """Lean's tool compiles the circuits of a schedule for the kernel. KLT is the command."""
    if not (os.environ.get("KLT") and Path(f"{program}.moves").exists()):
        early.pop(program, None)
        with ThreadPoolExecutor() as pool:
            return zip(*pool.map(partial(compiled, program), folders, range(len(folders))))
    work, done = early.pop(program, None) or (working(program), None)
    with work as work:
        if text := listed(f"{program}.moves"):
            return from_text(f"{program}.moves", *folders, *text)
        out = f"{work}/early"
        if not (done and done.returncode in (0, 1) and head_of(f"{work}/head") == head_of(f"{program}.moves")):
            done = by_kernel(f"{program}.moves", out := f"{work}/tapes")
        found = sorted(re.findall(r"tape (\d+): (\d+ gates), records (\[.*?\])", done.stdout))
        assert len(found) == len(folders), done.stdout[-400:]
        for (number, gates, records), folder in zip(found, folders):
            print(f"tape {number}: {gates}, records {records}", flush=True)
            done.returncode or shutil.copytree(f"{out}/tape{number}", folder, dirs_exist_ok=True)
    return [json.loads(x[2]) for x in found], [not done.returncode]


def agrees(program, folder, own):
    """Whether the tape in that folder, from any compiler, is the one that the program names, and has its map."""
    with TemporaryDirectory(dir=folder.parent) as work:
        layout = random_layout(Path(work), *map(json.loads, open(f"{thin.public(program)}.thin")))
        done = subprocess.run(
            [
                VERIFIER,
                thin.public(program),
                "--tape",
                work,
                "--tapes",
                folder.parent,
                "--other",
                folder,
                *layout,
                *tried_masks.write(program, Path(work, "masks")),
            ],
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
        )
    named = json.loads(next(open(program)))["tape"]["files"][own]
    if not (
        same := done.returncode == 6
        and named == thin.digest((folder / "addresses").read_bytes())
        and named in done.stdout
    ):
        print(
            f"{folder}:",
            "the verifier was killed, most likely for want of memory" if done.returncode < 0 else done.stdout[-200:],
        )
    return same


def fitting(records, header):
    cards, words = header["cards"], header["tape"].get("words", 0) << header["tape"]["unit"]
    most = [ceil_div(max(n) * 65 // 64, cards) for n in zip(*records)]
    unit = max(9, log2(ceil_div(16 * most[0] + 2 * most[1] + most[2], UNITS)))
    assert words % 2**unit == 0, "the words don't fill whole units"
    n16, n2, n1, nx = (max(1, ceil_div(n, 2**unit)) for n in most)
    return f"{unit} {n16} {n2} {n1 + -(2 * n2 + n1) % 16} {nx + (words >> unit)}"  # With gates in sixteens of units, the index fills its rows.


def taped(out, plan, sizes=None):
    """plan(environment) runs the planner."""
    given = sizes
    while True:
        with_tapes(out / "proof.jsonl", plan, os.environ | {"TAPE": sizes or ROOMY})
        setups, header = sorted(out.glob("setup*.jsonl")), json.loads(next(open(out / "proof.jsonl")))
        records, fits = all_compiled(out / "proof.jsonl", [out / f"{own}/tape" for own in range(len(setups))])
        if sizes and all(fits):
            thin.seal(out / "proof.jsonl", [out / f"{own}/tape" for own in range(len(setups))], setups)
            return sizes
        if given and sizes != given or sizes == (sizes := fitting(records, header)):
            sys.exit("the tape's sizes don't settle")


if __name__ == "__main__":
    cut = sys.argv.index("--")
    print(
        taped(
            Path(sys.argv[1]).resolve(),
            lambda env: subprocess.run(sys.argv[cut + 1 :], env=env, check=True),
            *sys.argv[2:cut],
        )
    )
