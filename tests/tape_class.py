# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Unlike models of one class hand over to one tape, which reads their words (spec/PROTOCOL.md, section 12, HIDING.md, section 6)."""

import os
import shutil
import subprocess

os.environ["TAPE"] = "9 4 16 16 22"
from tiled import ROOMS, ROOT, alive, batch, np, save, size
from plan import thin


def said(live, changed=False):
    out, F = ROOT / "out/tape_class", batch(dict(zip(ROOMS, live)))
    for w in (w for tree in F.commitments[:-1] for w in tree.values()):
        save(out / w.name, np.random.default_rng(0).integers(-99, 99, alive(size(w.axes))), w.array.buffer.digits)
    F.finish(out / "program", out / "setup")
    (out / "words").mkdir(exist_ok=True)
    shutil.copy(out / "program.words", out / "words/all")
    thin.compile_all(out / "program", [out], [out / "setup"])
    options = "--test-keys", "--keep", out / "keep", "--weights", out
    subprocess.run(
        [ROOT / "tests/commit.py", out / "setup", out / "proof", *options], check=True, stdout=subprocess.DEVNULL
    )
    if changed:  # The tape reads another word than the committed one, which no gate uses.
        words = bytearray((out / "program.words").read_bytes())
        words[len(words) // 8 - 1] = 1
        (out / "program.words").write_bytes(words)
    subprocess.run(
        [ROOT / "cpu/prove", out / "program", out / "proof", *options, "--words", out / "program.words"], check=True
    )
    done = subprocess.run(
        [ROOT / "verifier/target/release/verifier", out / "program.thin", out / "proof", "--toy", "--keep", out / "keep"]
    )
    return not done.returncode and (out / "program.thin").read_bytes()


assert said((3, 3, 5, 0)) == said((1, 6, 7, 1)) != False
assert not said((3, 3, 5, 0), changed=True), "false accept"
