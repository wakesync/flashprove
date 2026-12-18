# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A short and a long toy site share root and safeguard and keep their own masters, and so does a further site on the same plan. An unlinked one shares the master.

python3 tests/long/two_kinds.py DIR [options of run/all.py]     It takes 20 GB.
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
from own import begun
from run import rooms


def run(*words):
    done = subprocess.run(
        [sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    assert not done.returncode, done.stdout
    return done.stdout


def site(name, plan, beside=None):
    (begun(top / name) / "toy").exists() or (top / name / "toy").symlink_to(toy)
    words = "--version", "long", "--plan", top / plan, "--mark", top / "mark", *sys.argv[2:]
    said = run("run/all.py", "toy", top / name, *words, *(["--beside", top / beside / "site"] if beside else []))
    print(said.splitlines()[-1])
    ids = json.loads((top / name / "site/public/ids.json").read_text())
    return ids.get("root"), ids["safeguard"], (top / name / "site/private/keep/master/key").is_symlink()


top = begun(Path(sys.argv[1]).resolve())
os.environ["XDG_CACHE_HOME"] = f"{top}/cache"
run("run/tests/rooms.py", toy := top / "toy", "whole")
for name, table, room in ("s", "short.json", "s1"), ("l", "rooms.json", "1k"):
    rooms.plan(plan := begun(top / f"{name}.plain"), toy / "maverick/converted", rooms.listed([room], toy / table))
    run("own.py", plan := shutil.copytree(plan, top / f"{name}.linked", symlinks=True))
    rooms.link(plan)

root, guard, _ = site("short", "s.linked")
assert site("long", "l.linked", "short") == site("next", "l.linked", "long") == (root, guard, False)
assert site("mixed", "l.plain", "short") == (None, guard, True)
assert len({*(top / "short/site/private/keep/master/sites").read_text().split()[::2]} - {"first"}) == 3
print("ok")
