# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""check.py on the stored example with short, empty, huge, missing and misshapen files, and on a machine that fails.
Nothing passes, and what isn't the provider's fault gives no verdict.

    python3 tests/unable.py DIR
"""

import os
import resource
import shutil
import subprocess
import sys
from argparse import Namespace
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.append(f"{sys.path[0]}/..")
import check as checker
import own

ROOT, OUT = Path(__file__).resolve().parent.parent, Path(sys.argv[1]).resolve()
STORED = ROOT / "examples/stored"
UNREAD = "kit/link.", "kit/guard-link.", "kit/stops", "kit/note"
HARMS = {
    "half": lambda x: os.truncate(x, x.stat().st_size * 2 // 5),
    "empty": lambda x: os.truncate(x, 0),
    "longer": lambda x: os.truncate(x, 2**26),
    "huge": lambda x: os.truncate(x, 2**33),
    "missing": Path.unlink,
    "folder": lambda x: (x.unlink(), x.mkdir()),
}


def check(name, harm=None, limit=None):
    shutil.copytree(STORED, copy := OUT / f"{name}.{harm}".replace("/", "-"))
    harm and HARMS[harm](copy / name)
    words = [
        sys.executable,
        ROOT / "check.py",
        copy / "kit",
        copy / "ids",
        copy / "given",
        "--requests",
        copy / "requests",
        "--toy",
    ]
    done = subprocess.run(
        words,
        capture_output=True,
        text=True,
        env=os.environ | {"XDG_CACHE_HOME": f"{copy}/cache"},
        preexec_fn=limit and (lambda: resource.setrlimit(limit[0], limit[1:])),
    )
    harm == "huge" and os.truncate(copy / name, 0)
    last = (done.stdout.splitlines() or ["nothing"])[-1]
    fits = (
        done.returncode == 3
        and last.startswith("NO VERDICT")
        or name.startswith("given/")
        and (done.returncode, last[:3]) in ((1, "NO:"), (2, "NOT"))
    )
    fits |= name == "no time" and done.returncode == 0  # A fast machine is done by then.
    print(
        "ok  " if fits else "false accept" if done.returncode == 0 else "FAIL",
        done.returncode,
        name,
        harm or "",
        last[:150],
        flush=True,
    )
    return fits


names = [
    x
    for x in (str(x.relative_to(STORED)) for x in sorted(STORED.rglob("*")) if x.is_file())
    if not x.startswith(UNREAD)
]
with ThreadPoolExecutor(2) as pool:
    good = [*pool.map(lambda x: check(*x), [(name, harm) for name in names for harm in HARMS])]
good += [
    check("no memory", limit=(resource.RLIMIT_AS, 2**28, 2**28)),
    check("no time", limit=(resource.RLIMIT_CPU, 1, 1)),
    check("no disk", limit=(resource.RLIMIT_FSIZE, 2**20, 2**20)),
]
(ended := OUT / "ended").write_text("#!/bin/sh\nkill $$\n"), ended.chmod(0o700)
vars(checker).update(far={}, VERIFIER=ended, work=OUT, o=Namespace(toy=False, seconds=60))
checker.run("", dict(tool="thin", words="ab", lanes=0), 1)
good.append(not checker.o.seconds)  # Behind a signal no further call takes its time.
print("ok" if all(good) else "FAILED")
sys.exit(not all(good))
