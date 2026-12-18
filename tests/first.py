# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Thin one-time proofs of made-up weights (spec/PROTOCOL.md, section 13).

python3 tests/first.py CARDS                the format
python3 tests/first.py SETUP KEEP WEIGHTS   the safeguard's proof and both links, for a committed toy
"""

import os
import shutil
import sys
from functools import partial
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from plan import first_visit, once
from plan.first_visit import VERIFIER, run
from plan.function import Function, axes

PROVER, SHAPE = ROOT / "cpu/prove", (12, 160, 50)


def says(verifier, program, *options):
    print(last := run(verifier, program, proof, "--toy", *options, ends=(0, 1)).splitlines()[-1])
    return last


def proved(program, keep, weights, *options):
    run(PROVER, program, proof, "--test-keys", "--keep", keep, "--weights", weights, "--index", keep / "own", *options)
    return says(VERIFIER, f"{program}.thin")


def ranges(rows, length, most, **options):
    F, (line, entry) = Function("test", cards, **options), axes(line=rows, entry=length)
    F.fetch(w := F.weights("model", {"w": ((F.card, line), entry, 1)}))
    F.wait(w)
    facts = once.Once(F)
    facts.within(w["w"], -most, most)
    facts.room(length * 100 - (w["w"] * w["w"]).sum(entry), length * 100)
    facts.prove()
    return F


def write(env):
    sizes = dict(weight_running=768, second_running=2**15 - 512, position_bits=6)
    ranges(*SHAPE, toy=True, once=True, thin=env["THIN"], **sizes).finish(out / "program", setup=out / "setup")


def commit(last=0):
    x = np.resize(np.int8([7, -3, 0]), cards * SHAPE[0] * SHAPE[1])
    x[-1] = last
    x.tofile(out / "model/w")
    run(ROOT / "tests/commit.py", out / "setup", proof, "--test-keys", "--keep", out, "--weights", out)
    return partial(proved, out / "program", out, out)


def alter(path, change):
    """Returns the step that restores the file."""
    path.write_bytes(new := change(old := path.read_bytes()))
    assert new != old
    return partial(path.write_bytes, old)


if sys.argv[2:]:
    setup, keep, weights = map(Path, sys.argv[1:])
    program, proof = keep / "first", keep / "first.proof"
    first_visit.plan(program, weights / "tapes", "functions.ends.once", setup, program)
    first_visit.sealed(program, weights / "tapes", keep / "own", PROVER)
    for stack in "weights", "safeguard":
        run(sys.executable, "-m", "plan.link", setup, keep / "link", stack, "--thin")
        if stack == "safeguard":
            first_visit.pair(program, keep / "link")
            assert "YES" in proved(program, keep, weights, "--check")
            shutil.copy(f"{program}.seal", keep / "link.seal")
        run(PROVER, keep / "link", proof, "--test-keys", "--keep", keep, "--weights", weights, "--index", keep / "own")
        assert "YES" in says(VERIFIER, keep / "link.thin")
        for file, at in (
            (keep / "link.bound", 0),
            (keep / "link.bound", -2),
            *[(keep / "link.seal", -1)] * (stack == "safeguard"),
            *((proof, at) for at in (0, 40, 70, 400, proof.stat().st_size // 2)),
        ):
            restore = alter(file, lambda x: x[:at] + bytes([x[at] ^ 1]) + x[at + 1 :])
            assert "NO:" in says(VERIFIER, keep / "link.thin"), "false accept"
            restore()
    sys.exit()

cards, once.SMALL = int(sys.argv[1]), 8
proof = (out := ROOT / f"out/first{cards}") / "proof"
(out / "model").mkdir(parents=True, exist_ok=True)
print(first_visit.fitted(out / "program", out / "tapes", write))
shutil.rmtree(out / "own", ignore_errors=True)
first_visit.sealed(out / "program", out / "tapes", out / "own", PROVER)
assert "YES" in commit()("--check")
assert "check fails" in commit(last=51)() and "YES" in (prove := commit(last=50))()
restore = alter(out / "program.seal", lambda x: x[:-16] + bytes([x[-16] ^ 1]) + x[-15:])
assert "NO:" in says(VERIFIER, out / "program.thin"), "false accept"
restore()

# An unused gate still gives 0, so the proof passes beside its own index, whose seal must not.
alter(out / "tapes/weights0/addresses", lambda x: x[:-4] + bytes([x[-4] ^ 1]) + x[-3:])
shutil.rmtree(out / "own")
(out / "own").mkdir()
false = first_visit.committed(out / "program.index.setup", out, out / "own", PROVER)
assert "NO:" in prove(), "false accept"
(out / "program.seal").write_bytes(false)
assert "YES" in prove()
restore = alter(out / "tapes/weights0/addresses", lambda x: x[:-4] + bytes([x[-4] ^ 1]) + x[-3:])
proof = os.devnull
assert "check fails" in says(VERIFIER, out / "program.index", "--seal", out / "program.seal", "--tapes", out / "tapes")
print("ok")
