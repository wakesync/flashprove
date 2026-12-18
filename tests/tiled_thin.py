# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The class of tests/tiled.py under tapes: the thin verifier checks batches and one-time proofs without the words.

    [KL=FOLDER] python3 tests/tiled_thin.py [CARDS]

With KL the kernel's programs make the tapes, and check the one-time schedule, plans and proofs. They refuse the batch's schedule: they take an index only beside a safeguard, which this toy lacks.
"""

import os
import shutil
import sys
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context
from pathlib import Path

import numpy as np

sys.path.insert(1, str(Path(__file__).resolve().parent))
from tiled import ROOMS, ROOT, alive, batch, cards, once, save, size
from plan import first_visit, taped, thin
from plan.first_visit import VERIFIER, header_of, run
from plan.moves.kernel import tools

first_visit.ROOMY, MORE, PROVER = "10 4 1 1 40", dict(second_running=2**17, position_bits=6), ROOT / "cpu/prove"
if kl := os.environ.get("KL"):
    MORE["moves"], os.environ["KLT"] = "plans", f"{tools(kl)} tape"


def apart(*call, **options):
    """A schedule's numbers follow what its process has planned, so each plan gets a process, as in kit.py."""
    with ProcessPoolExecutor(1, get_context("fork")) as pool:
        return pool.submit(*call, **options).result()


def planned(live, sizes, out):
    F = batch(live, tape=sizes, **MORE)
    F.finish(setup=out / "setup")
    shapes = [
        (w.name, alive(size(w.axes)), w.array.buffer.digits) for tree in F.commitments[:-1] for w in tree.values()
    ]
    F.write(out / "program")
    return shapes


def prepared(live, sizes={}):
    (out := ROOT / f"out/thin{cards}-{'-'.join(map(str, live.values()))}").mkdir(parents=True, exist_ok=True)
    if not sizes:
        apart(planned, live, first_visit.ROOMY, out)
        sizes["batch"] = taped.fitting(
            [*taped.all_compiled(out / "program", [out / "tape"])][0], header_of(out / "program")
        )
    for name, n, digits in apart(planned, live, sizes["batch"], out):
        save(out / name, np.random.default_rng(n).integers(1, 70, n), digits)
    thin.compile_all(out / "program", [out], [out / "setup"])
    sizes["once"] = first_visit.fitted(
        out / "once", out / "tapes", lambda env: apart(once, live, out, thin=env["THIN"], **MORE), sizes.get("once")
    )
    (out / "words").mkdir(exist_ok=True)
    for name in "words/all", "program.words":
        shutil.copy(out / "once.words", out / name)
    shutil.rmtree(out / "own", ignore_errors=True)
    first_visit.sealed(out / "once", out / "tapes", out / "own", PROVER)
    prove(out, "--check")
    return out


def prove(out, *check):
    options = "--test-keys", "--keep", out / "keep", "--weights", out
    run(ROOT / "tests/commit.py", out / "setup", out / "unused", *options)
    for name in "once", "program":
        run(PROVER, out / name, out / f"{name}.proof", *options, *check, *["--index", out / "own"] * (name == "once"))


def says(out, other, name):
    print(
        last := run(
            VERIFIER,
            other / f"{name}.thin",
            out / f"{name}.proof",
            "--toy",
            *("--keep", out / "keep") * (name != "once"),
            ends=(0, 1),
        ).splitlines()[-1]
    )
    return last.startswith("YES")


a, b = (prepared(dict(zip(ROOMS, live))) for live in [(1, 3, 5, 0), (2, 1, 2, 1)])
assert all((a / name).read_bytes() == (b / name).read_bytes() for name in ("program.thin", "once.thin", "once.seal"))
assert all(says(out, other, name) for out, other in ((a, b), (b, a)) for name in ("program", "once"))
for out in (a, b) * bool(kl):
    assert (a / "program.moves").read_bytes() == (out / "program.moves").read_bytes()
    assert "NO" not in run(f"{kl}/klp", out / "once.moves")
    assert "one-time proof passes" in run(
        tools(kl),
        "verify",
        a / "once.moves",
        out / "once.proof",
        out / "keep/public/weights.names",
        out / "once.proof",
        f"once={a}/once.moves",
        f"tape3={a}/tapes/{header_of(a / 'once')['tape']['files'][0]}",
        ends=(0, 1),
    )
words = np.fromfile(a / "words/all", np.int8)
words[words.size // 8 - 1] = 1  # committed, but not what the tape reads
words.tofile(a / "words/all")
prove(a)
assert not says(a, a, "program") and not says(a, a, "once"), "false accept"
print("ok")
