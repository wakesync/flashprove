# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""check.py with Lean's verifier, at full size: python3 tests/lean_road.py KIT IDS FOLDER LINKED

run/lean.py has kept the plan in the cache below JOB_FOLDER, which must be set. The folders have a batch each, with the file committed (all numbers, functions/ends/revealed.py), on two copies of the weights.
"""

import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from check import CACHE
from record import tagged
from run.lean import digest

kit, ids, *folders = sys.argv[1:]
home = CACHE / "lean" / tagged(Path(kit, "proof.thin").read_bytes())


def expect(last, folder, **env):
    words = [sys.executable, ROOT / "check.py", kit, ids, folder, "--committed", Path(folder, "committed"), "--brief", "--lean", "needed"]
    said = subprocess.run(words, env=os.environ | env, stdout=subprocess.PIPE, text=True).stdout.splitlines()[-1]
    assert re.sub("an unlisted verifier key[^,]*, |, (with(out)? the proved|its) [^,)]*|, bits count only[^,)]*", "", said).startswith(last), said


for folder in folders:
    expect("CONSISTENT, without texts (the safeguard on trust, with Lean)", folder)
held = sorted(home.glob("held.*"))
for turn, last in (0, "CONSISTENT, without texts (the safeguard on trust, Lean's file taken on trust, with Lean)"), (
    1,
    "NO VERDICT: Lean refuses",
):  # What is held for one copy doesn't serve another.
    with TemporaryDirectory() as cache:
        env = {"XDG_CACHE_HOME": cache, "KL": str(home)}
        expect("NO VERDICT", folders[0], **env)
        for name, file in zip(held, held[turn:] + held):
            words = [
                sys.executable,
                ROOT / "run/lean.py",
                "take",
                kit,
                shutil.copy(file, Path(cache, name.name)),
                digest(file),
            ]
            subprocess.run(words, env=os.environ | env, check=True, stdout=subprocess.DEVNULL)
        for folder in folders:
            expect(last, folder, **env)
print("ok")
