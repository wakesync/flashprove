# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Long integer requests on a toy, from kit.py's plan to check.py's verdicts: two rooms, a public pattern, and texts that are too long.
A plan for short requests has the same IDs, one-time programs and links.

    PYTHONPATH=.:tests:tests/long python3 tests/long/two_rooms.py DIR [plans|proofs]

With plans it proves nothing, and with proofs it ends ahead of the kit. A second run keeps what the first has made.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from functools import partial
from pathlib import Path
from tempfile import TemporaryDirectory

import long_row
import check
import kit
import told
from functions.ends import spelled
from long_row import ints, row, whole
from plan import common, first_visit
from plan.thin import digest

TOP = Path(sys.argv[1]).resolve()
WEIGHTS, OUT, HOME, KEEP, KIT, ALL, BRIEF = (
    TOP / name for name in ("weights", "out", "out/0", "keep", "kit", "all", "brief.out")
)
START, LINES = 5, 1280
TOKENS = spelled.written({i: b"%x" % i for i in range(LINES) if i != START})
GUARD = long_row.guard | dict(patterns=1, expressions=["abc"], joined=[False], token_bytes=digest(TOKENS))
MODEL = dict(
    function="ints",
    cards=2,
    spread=True,
    group=4,
    safeguard=GUARD,
    settings=WEIGHTS,
    folder=WEIGHTS,
    rooms=[["small", 2, 384], ["large", 1, 768]],
)
common.ROOM = 2e9


def request(prompt, reply):
    return {
        "prompt": [START, *(10 + i % 1200 for i in range(prompt - 1))],
        "reply": [0] * reply,
        "seed": "11" * 32,
        "temperature": 0,
    }


SHORT, FULL, LONG, TOO_LONG = (
    request(100, 4),
    request(761, 4),
    request(100, 800),
    request(1532, 4),
)  # With the question, FULL fills its slot.
BATCHES = {"small": [SHORT, FULL], "large": [LONG], "brief": [SHORT]}
PROGRAMS = {"small": OUT / "small/proof.jsonl", "large": OUT / "large/proof.jsonl", "brief": BRIEF / "proof.jsonl"}


def index(room):
    return KEEP / ("brief" if room == "brief" else "") / common.indexes(BRIEF if room == "brief" else OUT)[PROGRAMS[room]]


def prove(program, proof, keep, *more):
    (replay := keep / "replay").mkdir(exist_ok=True)
    row.run(
        "cpu/prove",
        program,
        proof,
        "--keep",
        keep,
        "--weights",
        ALL,
        "--test-keys",
        "--model",
        "functions/ints/model.py",
        "--replay",
        replay,
        *more,
        log=keep / "log",
    )


def serve(room):
    """From a copy of the keys' folder, so that a room's bytes don't depend on the other's. Real keys are never copied."""
    if not (given := TOP / f"{room}.told").exists():
        (TOP / room).mkdir(exist_ok=True)
        (asked := TOP / f"{room}.requests").write_text(
            "".join(json.dumps(r | {"number": i}) + "\n" for i, r in enumerate(BATCHES[room]))
        )
        keep = shutil.copytree(KEEP, TOP / f"{room}.keep", ignore=shutil.ignore_patterns("replay"), dirs_exist_ok=True)
        prove(
            PROGRAMS[room],
            TOP / room / "proof",
            keep,
            "--index",
            index(room),
            "--requests",
            asked,
            "--receipts",
            TOP / f"{room}.receipts",
            "--openings",
            TOP / f"{room}.openings",
        )
        call = first_visit.VERIFIER, f"{PROGRAMS[room]}.thin", TOP / room / "proof", "--toy", "--keep", KEEP, "--seal", index(room) / "index.seal"
        given.write_text("".join(x + "\n" for x in told.told(TOP / f"{room}.receipts", TOP / f"{room}.openings", *call)))


def receipts(room, *requests):
    (path := TOP / room / "receipts").write_text(
        "".join(
            line
            for line in open(TOP / f"{room}.told")
            if any(r.items() <= json.loads(line).items() for r in requests)
        )
    )
    return path


def verified(word, room, given, r, sealed=None):
    """In both forms, with the program of 'room', the files of 'given' and the seal of 'sealed'. Returns the IDs."""
    for ending in "", ".thin":
        words = "--keep", KEEP, "--seal", index(sealed or room) / "index.seal", "--receipts", receipts(given, r)
        told = subprocess.run(
            [first_visit.VERIFIER, f"{PROGRAMS[room]}{ending}", TOP / given / "proof", "--toy", *words], stdout=subprocess.PIPE, text=True
        ).stdout
        print(ending, room, given, said := told.splitlines()[-1])
        assert word in said and said.startswith("YES") == (word == "YES"), "false accept" * said.startswith("YES")
    return re.findall(r"^(?:weights|safeguard) \w+", told, re.M)


def checked(code, words, room, given, r, *seated):
    """check.py for the client of r, who gets the receipts of 'seated'."""
    (TOP / "own").write_text(json.dumps({"limit": len(r["reply"])} | r))
    receipts(given, *seated)
    with TemporaryDirectory() as cache:
        done = subprocess.run(
            [
                sys.executable,
                check.__file__,
                KIT / room,
                TOP / "ids",
                TOP / given,
                "--toy",
                "--requests",
                TOP / "own",
            ],
            stdout=subprocess.PIPE,
            text=True,
            env=os.environ | {"XDG_CACHE_HOME": cache},
        )
    print(f"check.py {room} {given}: exit {done.returncode}", done.stdout, sep="\n")
    assert done.returncode or not code, "false accept"
    assert done.returncode == code and words in done.stdout


os.environ.update({key: os.environ.get(key, "auto") for key in ("TAPE", "THIN")})
if not OUT.exists():
    WEIGHTS.mkdir(parents=True, exist_ok=True)
    whole.write(WEIGHTS, shape := ints.SIZES["small"][0], 1, 32, chunk=384, finer=9, keys=128)
    (head := WEIGHTS / "head/lines").write_bytes(
        bytes(head.stat().st_size)
    )  # All logits are equal, so the greedy token is 0.
    (WEIGHTS / GUARD["token_bytes"]).write_bytes(TOKENS)
    ints.safeguard.write(
        WEIGHTS,
        ints.random.integers(-99, 99, (3, 1, shape["width"])),
        [0],
        [1],
        [3, 1, 4],
        spelled.steps(GUARD["expressions"], GUARD["joined"], TOKENS, LINES)[0],
    )
    kit.plan(MODEL, OUT, partial(long_row.planner, MODEL, more=row.SMALL | long_row.rooms(2), toy=True))
    brief = {key: x for key, x in MODEL.items() if key not in ("spread", "rooms")} | dict(slots=1, positions=128)
    kit.plan(brief, BRIEF, partial(row.planner, brief, more=row.SMALL, toy=True))
for name in (*kit.ONCE.values(), *kit.LINKS):
    assert (OUT / f"{name}.thin").read_bytes() == (BRIEF / f"{name}.thin").read_bytes(), name
assert len({first_visit.header_of(x)["index"] for x in PROGRAMS.values()}) == 3
if "plans" in sys.argv:
    sys.exit()

ALL.mkdir(exist_ok=True)
for path in *WEIGHTS.iterdir(), *HOME.glob("tape*"), BRIEF / "0/tape":
    (ALL / path.name).is_symlink() or (ALL / path.name).symlink_to(path)
if not all((KEEP / f"{stack}.proof").exists() for stack in kit.ONCE):
    for name, folder, _ in row.setups(OUT, KEEP):
        prove(HOME / f"{name}.jsonl", folder / "unused", folder)
    kit.indexed(OUT, KEEP, row.ROOT / "cpu/prove")
    for stack, name in kit.ONCE.items():
        prove(OUT / name, KEEP / f"{stack}.proof", KEEP, "--index", KEEP / common.indexes(OUT)[OUT / name])
kit.indexed(BRIEF, KEEP / "brief", row.ROOT / "cpu/prove")
for room in BATCHES:
    serve(room)

ids = verified("YES", "small", "small", SHORT)
assert len(ids) == 2 and ids == verified("YES", "large", "large", LONG) == verified("YES", "brief", "brief", SHORT)
verified("YES", "small", "small", FULL)
verified("NO:", "large", "small", SHORT)
verified("NO:", "small", "large", LONG)
verified("index record", "large", "large", LONG, "small")
if "proofs" in sys.argv:
    sys.exit(print("ok"))

KIT.exists() or kit.make(OUT, KEEP, KIT)
(TOP / "ids").write_text(json.dumps({path.stem: path.read_bytes().hex() for path in KEEP.glob("public/*.id")}))
for room in "small", "large":
    shutil.copytree(KEEP / "public", TOP / room / "keep", dirs_exist_ok=True)
    for name in (f"{stack}.proof" for stack in kit.ONCE):
        shutil.copy(KEEP / name, TOP / room / "keep")

checked(0, "exact", "small", "small", SHORT, SHORT)
checked(0, "exact", "large", "large", LONG, LONG)
checked(0, "pattern_0_prompt", "large", "large", LONG, LONG)
checked(1, "NO", "large", "small", SHORT, SHORT)
checked(0, "exact", "small", "small", FULL, FULL)
# A small room has no pieces for these. That isn't "the safeguard saw all".
checked(3, "can't take it", "small", "small", LONG)
checked(3, "can't take it", "small", "small", TOO_LONG)
checked(2, "missing", "large", "large", TOO_LONG)  # The largest room owes its pieces.
print("ok")
