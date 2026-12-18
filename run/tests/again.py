# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A second toy site on the same linked plan keeps all pins under new keys, and a third changes its safeguard alone: again.py DIR fastest|hidden|bf16 [--rooms all]     A second call keeps the sites."""

import os
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import mkdtemp

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
from own import begun


def run(*words, codes=(0,)):
    done = subprocess.run([sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert done.returncode in codes, done.stdout
    return done.stdout


top, marked = begun(Path(sys.argv[1]).resolve()), ("--mark", Path(sys.argv[1], "mark").resolve())
toy, first = top / "a/toy", top / "a/site"
pins = []
for name, more in ("a", ()), ("b", ("--beside", first, "--share", "70000")):
    more and not (begun(top / name) / "toy").exists() and (top / name / "toy").symlink_to(toy)
    said = run("run/all.py", "toy", top / name, "--version", sys.argv[2], "--packed", "--linked", *sys.argv[3:], *marked, *more, codes=(0, 2))
    assert "line 1: yes, " in said, said
    pins += (x for x in said.splitlines() if x.startswith("Clients pin:"))
ids = [{x.stem: x.read_bytes() for x in top.glob(f"{name}/site/public/keep/*.id")} for name in "ab"]
assert pins[0] == pins[1] and {x for x in ids[0] if ids[0][x] == ids[1][x]} == {"root", "safeguard"}
keys = lambda site: {x: (site / f"private/keep/{x}key").read_bytes()[:32] for x in ("", "master/", "guard/", "guard/master/")}
shared = lambda site: {x for x, key in keys(site).items() if key == keys(first)[x]}
assert shared(top / "b/site") == {"guard/master/"} and len({*keys(first).values()}) == 4

work, client = Path(mkdtemp(dir=top)), max(top.glob("b/trial.*/client"), key=os.path.getmtime)
run("own.py", home := shutil.copytree(client, work / "twin"))  # The first site's twin doesn't serve the second.
shutil.copy(first / "public/keep/twin.proof", home / "keep")
(home / "notes").write_text("")
assert " the verifier says NO" in (said := run("check.py", home, "--once", "--toy", codes=[1])), said

plain = shutil.copytree(toy / "plan", work / "plan", symlinks=True, ignore=shutil.ignore_patterns("twin*", "root*"))
run("own.py", plain)
(other := shutil.copytree(toy / "guard", work / "guard")).joinpath("question").write_text("Poem? Yes or No.")
assert len((first / "private/keep/master/plans").read_text().splitlines()) == 2
booked = (sites := first / "private/keep/master/sites").read_text()
assert booked.split()[1:] == ["70000"]
site = Path(mkdtemp(dir=work), "site")  # Another safeguard for the same weights, without links
run("run/setup.py", toy / "maverick", plain, site, "--guard", other, "--beside", first, *marked)
same = lambda x: (site / f"public/keep/{x}.id").read_bytes() == ids[0][x]
assert same("weights") and not same("safeguard") and shared(site) == {"master/"}
sites.write_text(full := booked + "".join(f"{x} 1\n" for x in range(14)))
words = toy / "maverick", toy / "plan", Path(mkdtemp(dir=work), "site"), "--guard", toy / "guard", "--beside", top / "b/site"
assert "16 sites share" in (said := run("run/setup.py", *words, *marked, codes=[1])), said
assert sites.read_text() == full and not any(top.glob("*/site/private/HALTED"))
assert "goes without" in run("run/setup.py", *words, *marked, "--share", "alone", codes=[1])
(group := top / "b/site/private/group").rename(work / "group")
assert "group is missing" in run("run/service.py", top / "b/site", work / "spool", "--drain", *marked, codes=[1])
(work / "group").rename(group)
(first / "private/HALTED").touch()  # It stops the second site, and a setup beside that.
assert "HALTED" in run("run/service.py", top / "b/site", work / "spool", "--drain", *marked, codes=[1])
assert "HALTED" in run("run/setup.py", *words, *marked, codes=[1]).upper()
(first / "private/HALTED").unlink(), sites.write_text(booked)
print("ok")
