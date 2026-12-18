# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes the files of both verifiers from the text: python3 readable/tools/emit.py SET PK VK OUT [KEY ...]

It wants build.sh programs, and lake build in ../proved. VK has the index records.
OUT/KEY gets kept and twin for klv and klo, and proved/ and proved.twin/ for fv; their four digests are printed,
after those of the files by number, which must agree over all keys.
It takes the ends of labels from PK, and tests neither this, nor labels, pins or lists; ../run/lean.py keep --text tests pins and labels.
"""

import re
import sys
from pathlib import Path
from subprocess import PIPE, run

HERE = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(HERE.parent))
from plan.moves import kernel

name, (pk, vk, out) = sys.argv[1], (Path(x).resolve() for x in sys.argv[2:5])


def call(program, *words):
    """The digests that the program prints."""
    done = run([HERE / ("../proved" if program == "lower" else ".") / ".lake/build/bin" / program, *words], stdout=PIPE, text=True)
    done.returncode and sys.exit(done.stdout)
    print(*re.findall("(?m)^file .*\n", done.stdout), sep="", end="")
    return re.findall("(?m)^(?:plan=)?([0-9a-f]{64})$", done.stdout)


for key in sys.argv[5:] or kernel.batches(pk):
    (batch, *words), home = kernel.words(pk, key), out / (key or "proof")
    home.mkdir(parents=True)
    words += kernel.ends(pk, key), f"seal={vk / f'{key}.proof.seal'.lstrip('.').replace('-total.proof', '.total')}", f"oseal={vk}/ranges.seal", f"gseal={vk}/guard.seal"
    twin, kept = call("emit", name, home.name, home / "kept", home / "twin", *words)
    [plan] = call("lower", home / "kept", kept, home / "proved", f"spec={batch.with_suffix('.spec')}")
    print(home.name, kept, twin, plan, *call("lower", home / "twin", twin, home / "proved.twin"), flush=True)
