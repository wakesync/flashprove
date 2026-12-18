# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Unlike models of one class, with weights in tiles, and the kernel's schedule for the class.

python3 tests/masked.py KL
"""

import os
import shutil
import subprocess
import sys

kl = sys.argv.pop()
os.environ.setdefault("TAPE", "9 4 16 16 22")
import tiled
from tiled import ROOMS, ROOT, np, save
from plan import thin
from plan.rooms import alive
from plan.moves.kernel import tools

os.environ["KLT"] = f"{tools(kl)} tape"
for live in (3, 3, 5, 0), (1, 6, 7, 1):
    out, F = ROOT / f"out/masked{live[0]}", tiled.batch(dict(zip(ROOMS, live)), moves="plans")
    shutil.rmtree(out, ignore_errors=True)
    for w in (w for tree in F.commitments[:-1] for w in tree.values()):
        x = np.random.default_rng(0).integers(-99, 99, [alive(a.size) for a in w.axes])
        save(out / w.name, x.ravel(), w.array.buffer.digits)
    F.program.header["safeguard"] = "none"  # The kernel reads an index only beside a second stack.
    F.engine.open_weights(F.engine.index.give_blank())
    F.finish(out / "program", out / "setup")
    (out / "words").mkdir(exist_ok=True)
    shutil.copy(out / "program.words", out / "words/all")
    thin.compile_all(out / "program", [out], [out / "setup"])
    for words in [tools(kl).name, "check"], ["klp"]:
        subprocess.run([f"{kl}/{words[0]}", *words[1:], out / "program.moves"], check=True)
    if live[0] != 3:  # A proof names its schedule, and members name the class's.
        shutil.copy(ROOT / "out/masked3/program.moves", out)
        thin.compile_all(out / "program", [out], [out / "setup"])
    subprocess.run(
        [
            sys.executable,
            ROOT / "tests/prove.py",
            out,
            out / "out",
            ROOT / "cpu/prove",
            "--words",
            out / "program.words",
        ],
        check=True,
        env=os.environ | {"MOVES": "1"},
    )
    subprocess.run(
        [
            tools(kl),
            "verify",
            ROOT / "out/masked3/program.moves",
            *(out / "out" / name for name in ("weights.proof", "keep/public/weights.names", "batch.proof")),
            f"gweights={out}/out/safeguard.proof",
            f"gnames={out}/out/keep/public/safeguard.names",
            f"seal={out}/out/keep/index.seal",
            f"tape0={ROOT}/out/masked3/tape/addresses",
        ],
        check=True,
    )
