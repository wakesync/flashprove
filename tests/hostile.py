# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A prover under the compiler's checks of memory and arithmetic, on toys with one odd file or number at a time.
It refuses or ends honestly, and never strays, crashes or hangs.

    make -C cpu CHECKED=FILE FILE && python3 tests/hostile.py DIR FILE
    make CHECKED=1 BUILD=B B/dry && python3 tests/hostile.py DIR B/dry    the GPU prover's host side, without cards
"""

import json
import os
import random
import re
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import own
import tape

ROOT, OUT, PROVER = tape.ROOT, own.scratch(sys.argv[1]), Path(sys.argv[2]).resolve()
DRY = PROVER.name == "dry"
CHECKS = (
    "exitcode=99:detect_leaks=0:alloc_dealloc_mismatch=0:hard_rss_limit_mb=3000:max_allocation_size_mb=3000:"
    + ":".join(f"handle_{x}=2" for x in ("segv", "sigbus", "sigfpe", "sigill", "abort"))
)
HARMS = {
    "half": lambda x: os.truncate(x, x.stat().st_size * 2 // 5),
    "empty": lambda x: os.truncate(x, 0),
    "missing": Path.unlink,
    "folder": lambda x: (x.unlink(), x.mkdir()),
    "pipe": lambda x: (x.unlink(), os.mkfifo(x)),
    "huge": lambda x: os.truncate(x, 2**33),
    "longer": lambda x: os.truncate(x, x.stat().st_size + 77),
    "random": lambda x: x.write_bytes(random.Random(0).randbytes(x.stat().st_size)),
    "ones": lambda x: x.write_bytes(b"\xff" * x.stat().st_size),
    "deep": lambda x: x.write_text("[" * 10**6),
    "zeros": lambda x: (x.unlink(), x.symlink_to("/dev/zero")),
}
NUMBERS = -2, 0, 10**7, 2**31, 2**32 + 1, 2**62, -(2**63), 10**30, "x", [], None
READS = (
    "buf",
    "random",
    "layout",
    "batch",
    "once",
    "given",
    "fetch",
    "await",
    *["receipts", "tie", "save"] * (not DRY),
)  # Without cards no mail comes.


def readers(folder, program, *more):
    """Only the lines that read files."""
    lines = [*map(json.loads, open(folder / program)), *more]
    lines = [
        lines[0],
        *(
            x
            for x in lines[1:]
            if (x["name"] if x["op"] == "call" else x["op"]) in READS and "prime" not in x or x in more
        ),
    ]
    lines = [{key: x[key] for key in x if not (DRY and key in ("masks", "verdicts"))} for x in lines]
    used = {*re.findall(r'"([^"]*)"', json.dumps([x for x in lines if x.get("op") != "buf"]))}
    (folder / f"{program}.reads").write_text(
        "".join(json.dumps(x) + "\n" for x in lines if x.get("op") != "buf" or x["name"] in used)
    )


def make():
    (made := OUT / "exact").mkdir(parents=True)
    run = partial(subprocess.run, cwd=made, check=True, stdout=subprocess.DEVNULL)
    run(
        [
            sys.executable,
            ROOT / "tests/exact.py",
            ".",
            "packed=true",
            'ends={"lines": 2048, "at_once": 1}',
            'safeguard={"question": 3, "clear": 9}',
            'model={"heads": 2, "sources": 1, "vocabulary": 300}',
            'engine={"weight_rate_bits": 1, "weight_cosets": 2}',
        ]
    )
    run([ROOT / "tests/commit.py", "setup", "proof", "--keep", "keep", "--weights", ".", "--test-keys"])
    for name in "keep/key", "keep/master/key", "seed", "words":
        (made / name).write_bytes(random.Random(name).randbytes(32) + (b"keyed streams" + bytes(59)) * ("key" in name))
    (OUT / "tape").mkdir()
    tape.out = OUT / "tape"
    assert all(tape.committed(home := tape.out / "0", program := tape.planned(home, tape.MODELS[0])[0]))
    text = program.read_text()
    (home / "begun").write_text(text[: text.index("\n", text.index('"handover"')) + 1])
    shutil.copy(home / "program.thin", home / "begun.thin")


def put(path, place, value, line=0):
    """Changes the value at this place of a line of JSON."""
    lines = path.read_text().splitlines()
    at = whole = json.loads(lines[line])
    for key in place[:-1]:
        at = at[key]
    at[place[-1]] = value
    path.write_text("".join(x + "\n" for x in [*lines[:line], json.dumps(whole), *lines[line + 1 :]]))


def case(job):
    number, (toy, words, name, harm, refused) = job
    shutil.rmtree(copy := OUT / str(number), ignore_errors=True)
    shutil.copytree(OUT / toy, copy)
    if harm:
        HARMS[harm](copy / name) if type(harm) is str else put(copy / name, *harm)
    try:
        done = subprocess.run(
            [PROVER, words[0], "proof.new", *words[1:]],
            cwd=copy,
            capture_output=True,
            text=True,
            errors="replace",
            timeout=90,
            stdin=subprocess.DEVNULL,
            env=os.environ
            | {"ASAN_OPTIONS": CHECKS, "UBSAN_OPTIONS": "exitcode=99:print_stacktrace=1", "OMP_NUM_THREADS": "2"},
        )
        code, said = done.returncode, done.stderr
    except subprocess.TimeoutExpired:
        code, said = -1, "hangs"
    fits = code in range(bool(refused), 15 if harm else 1) and not re.search(
        "Sanitizer|runtime error|a crash|nothing caught", said
    )
    told = [x for x in said.splitlines() if re.search(r"ERROR|runtime error|#\d+ .* (cpu|prover|functions)/", x)][
        :3
    ] or said.splitlines()[-2:]
    print(
        "ok  " if fits else "FAIL",
        number,
        code,
        words[0],
        name,
        str(harm)[:90],
        " | ".join(told)[: 60 if fits else 400],
        flush=True,
    )
    fits and shutil.rmtree(copy)
    return fits


(OUT / "tape/0/proof").exists() or make()
readers(OUT / "exact", "keep/weights.once")
readers(
    OUT / "exact",
    "program",
    dict(op="bind", who="pv"),
    dict(op="buf", name="told", kind="field", n=4),
    dict(op="words", who="pv", first=0, n=4, out=dict(b="told")),
)
keys = (
    ["--redraw", "0", "--wipe", "0", "--no-wait", "--searchers", "1"]
    if DRY
    else ["--weights-key", "keep/key", "--master-key", "keep/master/key", "--seed", "seed"]
)
once = "keep/weights.once.reads", "--keep", "keep", "--weights", ".", *keys
batch = (
    "program.reads",
    *once[1:],
    "--requests",
    "requests",
    "--words",
    "words",
    "--receipts",
    "receipts",
    "--openings",
    "openings",
    "--layout",
    "layout",
)
taped = (
    "0/begun",
    "--keep",
    "0/keep",
    "--weights",
    "0",
    "--test-keys",
    *(["--batches", "0"] if DRY else ["--verifier", tape.VERIFIER]),
)
whole = "program", "--keep", "keep", "--weights", ".", "--test-keys", "--batches", "0", "--padding", "skip"
CUT = "half", "empty", "missing", "folder", "pipe", "zeros"
files = [
    (once, x, CUT) for x in ("checkpoint/model.safetensors", "head/unused", "private.json", "keep/master/weights.head")
]
files += [(once, x, ()) for x in ("keep/key", "keep/master/key", "seed", once[0])] + [
    (batch, x, CUT) for x in ("words", "keep/weights.index", "keep/index.head")
]
files += [(batch, x, ()) for x in ("requests", "layout", "keep/weights.head")] + [
    (taped, x, ()) for x in ("0/tape/steps", "0/tape/addresses", "0/model/w", "0/keep/weights.head")
]
jobs = [(words, "", None, False) for words in (once, batch, taped)] + [
    (words, name, harm, harm in cut) for words, name, cut in files for harm in HARMS
]
jobs += [(("0/program", *taped[1:]), x, "random", not DRY) for x in ("0/tape/addresses", "0/model/w")] + [
    (("keep/weights.once", *once[1:5], "--test-keys", *taped[6:]), files[0][1], "random", not DRY)
]
padding = "config", "padding", "layer0/rest/q"
places = [
    ("at",),
    ("gap",),
    ("own", 0),
    ("own", 1),
    ("room", 0),
    ("room", 1),
    ("blocks", 0),
    ("own",),
    ("room",),
    ("blocks",),
    ("file",),
]
jobs += [(once, "private.json", ((*padding, *place), x), False) for place in places for x in NUMBERS]
jobs += [
    (once, "private.json", ((*padding, "blocks"), [0] * 99), not DRY),
    (once, "private.json", ((*padding, "file"), "/../" * 9 + "dev/zero"), True),
]
jobs += [
    (once, once[0], (place, x), False)
    for place in (("cards",), ("config",), ("config", "private"))
    for x in (3, *NUMBERS)
]
jobs += [
    (batch, "requests", ((key,), x, line), False)
    for key in ("number", "shared", "extra", "temperature", "seed", "prompt", "reply")
    for x in (*NUMBERS, "z" * 64, "f" * 96, [1] * 999, [-1])
    for line in (0, 1)
]
if DRY:
    places = [("config", "alike", 0, *x) for x in (("row",), ("live",), ("labels",), ("labels", 0), ("buffers",))] + [
        ("config", "stacks", "layer1", 0),
        ("config", "stacks", "layer1", 1),
        ("ends", "used"),
        ("ends", "stops"),
    ]
    jobs += [
        (whole, "", None, False),
        *(
            (whole, "private.json", (place, x), False)
            for place in places + [(*padding, "own", 0), (*padding, "room", 1), (*padding, "blocks")]
            for x in NUMBERS
        ),
    ]
jobs = [("tape" if words[2] == "0/keep" else "exact", words, *rest) for words, *rest in jobs]
with ThreadPoolExecutor(4) as pool:
    good = [*pool.map(case, [x for x in enumerate(jobs) if re.search(os.environ.get("ONLY", ""), str(x))])]
print(f"{len(good)} cases:", "ok" if all(good) else "FAILED")
sys.exit(not all(good))
