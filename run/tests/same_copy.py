# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Further toy sites with other safeguards serve on the first one's copy and share: same_copy.py DIR fastest|hidden|bf16 [--linked] [--rooms all]"""

import fcntl
import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
from own import begun


def run(*words, codes=(0,)):
    done = subprocess.run([sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    assert done.returncode in codes, done.stdout
    return done.stdout


def serves(name, *more, codes=(0, 2)):
    name == "a" or (begun(top / name) / "toy").exists() or (top / name / "toy").symlink_to(toy)
    said = run("run/all.py", "toy", top / name, "--version", sys.argv[2], "--packed", *sys.argv[3:], *marked, *more, codes=codes)
    assert codes != (0, 2) or "line 1: yes, " in said, said
    return said


def beside(name, other, question):
    if not (guard := top / f"guard.{name}").exists():
        shutil.copytree(toy / "guard", guard).joinpath("question").write_text(question)
    return name, "--beside", top / other / "site", "--same-copy", "--guard", guard


top, marked = begun(Path(sys.argv[1]).resolve()), ("--mark", Path(sys.argv[1], "mark").resolve())
toy, private = top / "a/toy", lambda name: top / name / "site/private"
spend = lambda path: (path / "served").write_text("." * 2**20)
pins = lambda name: [*json.loads((top / name / "site/public/ids.json").read_text()).values()]
tried, sites = (private("a") / f"keep/master/{x}" for x in ("tried", "sites"))

if not (top / "c").exists():
    serves("a"), serves(*beside("b", "a", "Poem? Yes or No."))  # on the first copy
    assert (private("b") / "keep/key").resolve() == private("a") / "keep/key" and not tried.exists()
    assert sites.read_text().split()[1:] == ["0"] and (private("b") / "draws").read_text() == "first"
    spend(private("a") / "keep")
    assert "no copy of the weights with room" in serves(*beside("c", "b", "Song? Yes or No."), codes=[3])
first, second = pins("a"), pins("b")
assert second[0] == first[0] and second[1] != first[1]
serves("b", *beside("b", "a", "")[1:])  # It erases the spent copy, and links its own.
assert not any(private("a").glob("keep/key")) and not any(private("a").glob("keep/weights.tree.*")) and tried.read_text() == "."
assert (private("a") / "keep/guard/key").exists() and (private("a") / "keep/master/key").exists()
serves("a")
assert tried.read_text() == ".."

serves(*beside("d", "b", "Joke? Yes or No."))  # on a linked copy, which its batches name
third = pins("d")
assert third[0] == first[0] and third[1] not in (first[1], second[1]) and tried.read_text() == ".."
assert (private("d") / "taken").resolve() == private("b") / "keep.1" and (private("d") / "draws").read_text() == "first"
assert {x.name for x in top.glob("d/trial.*/spool/out/batches/*/keep/*")} == {"weights.names", "weights.link"}
same = lambda x: (top / "d/site/public/keep" / x).read_bytes() == (top / "a/site/public/keep" / x).read_bytes()
assert same("weights.proof") and same("weights.names") and not (top / "d/site/public/keep/weights.link").exists()
tried.write_text("." * 1022)  # The share ends for all.
spend(private("b") / "keep.1")
assert "had its 1022 links" in serves("d", *beside("d", "b", "")[1:], codes=[3])
tried.write_text("..")

words = beside("e", "a", "Riddle? Yes or No.")
assert "without --share" in serves(*words, "--share", "70000", codes=[3])
fcntl.flock(lock := os.open(private("a") / "keep", os.O_RDONLY), fcntl.LOCK_EX)
assert "A service runs" in serves(*words, codes=[3])
os.close(lock)
booked = sites.read_text()
sites.write_text(booked + "".join(f"{x} 0\n" for x in range(16 - len(booked.splitlines()) - 1)))
assert "16 sites share" in serves(*words, codes=[3])
sites.write_text(f"{booked}first {2**24}\n")
assert "at most 4,194,304" in serves(*words, codes=[3])
sites.write_text(booked)
assert not any(top.glob("*/site/private/HALTED"))
print("ok")
