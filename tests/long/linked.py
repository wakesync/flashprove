# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A toy site with a further room keeps both pins, and other rows are refused.

[KL=FOLDER] python3 tests/long/linked.py DIR [far]     A second call keeps the sites.
"""

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path
from tempfile import mkdtemp

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
import kit
from own import begun
from plan import twin
from run import rooms
from run.lean import BUILT
from run.setup import proving


def run(*words, codes=(0,)):
    done = subprocess.run(
        [sys.executable, *words], cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True
    )
    assert done.returncode in codes, done.stdout
    return done.stdout


def other_rows(folder, file):
    """The site's files, and in "other" the same but for one bit."""
    shutil.copytree(private / "weights", folder / "other", copy_function=os.symlink)
    for path in {*(private / "weights").iterdir()} - {told := private / "weights/private.json"}:
        (folder / path.name).symlink_to(path)
    if told.exists():
        padding = (numbers := json.loads(told.read_text()))["config"].get("padding", {})
        padding |= {f"other/{name}": x for name, x in padding.items()}
        (folder / told.name).write_text(json.dumps(numbers))
    first, *rest = (path := folder / "other" / file).read_bytes()
    path.unlink()
    path.write_bytes(bytes([first ^ 1, *rest]))
    return folder


top = begun(Path(sys.argv[1]).resolve())
os.environ["XDG_CACHE_HOME"] = f"{top}/cache"
(toy := top / "toy").exists() or run("run/tests/rooms.py", toy, *sys.argv[2:])
(top / "texts").write_text('Hello\n{"text": "a", "limit": 99999}\n')
for name, names in ("a", ["1k"]), ("b", ["1k", "2k"]):
    rooms.plan(plan := begun(top / f"{name}.plan"), toy / "maverick/converted", rooms.listed(names, toy / "rooms.json"))
    rooms.link(plan)
run(
    "run/long/setup.py",
    "setup",
    toy / "maverick",
    top / "a/site",
    "--guard",
    toy / "guard",
    "--plan",
    top / "a.plan",
    "--mark",
    top / "mark",
)
(begun(top / "b") / "toy").exists() or (top / "b/toy").symlink_to(toy)
said = run(
    "run/all.py",
    "toy",
    top / "b",
    "--version",
    "long",
    "--plan",
    plan,
    "--mark",
    top / "mark",
    "--beside",
    top / "a/site",
    "--texts",
    top / "texts",
    codes=(0, 2),
)
print(said.splitlines()[-1])
assert {*re.findall(r"^line .: (\w+), .*; length key (..); bits: .*$", said, re.M)} == {("yes", "1k"), ("yes", "2k")}, said
ids = [{path.stem: path.read_bytes() for path in top.glob(f"{name}/site/public/keep/*.id")} for name in "ab"]
assert {name for name in ids[0] if ids[0][name] == ids[1][name]} == {"root", "safeguard"}
assert [*json.loads((top / "b/site/public/ids.json").read_text())] == ["root", "safeguard"]

private, work = top / "b/site/private", Path(mkdtemp(dir=top))
client = max(top.glob("b/trial.*/client"), key=os.path.getmtime)
run("run/kit.py", "make", plan, top / "b/site/public", work / "kit")
subprocess.run(["diff", "-r", work / "kit", client / "kit"], check=True)

plan = shutil.copytree(plan, work / "plan", symlinks=True)
kit.settle("KL" in os.environ and BUILT)
twin.write(plan, "0", None, "other/")
rows = other_rows(work / "weights", "layer0/turn_k" if "far" in sys.argv else "head/lines")
(keep := work / "root").joinpath("master").mkdir(parents=True)
for name, folder, *more in (
    ("root.master", keep / "master"),
    ("root.setup", keep),
    ("root", keep),
    ("twin", private / "keep", "--second", keep, "--requests", private / "apart/request"),
):
    words = proving(private, plan / f"0/{name}.jsonl", keep / f"{name}.proof", folder)
    subprocess.run(
        [rows if x == private / "weights" else x for x in words] + more, cwd=ROOT, check=True, stdout=subprocess.DEVNULL
    )
run("own.py", home := shutil.copytree(client, work / "twin"))
for name, path in ("root.proof", "root.proof"), ("twin.proof", "twin.proof"), ("root.names", "public/safeguard.names"):
    shutil.copy(keep / path, home / "keep" / name)
root = (keep / "public/safeguard.id").read_bytes().hex()
(home / "pins").write_text(json.dumps(json.loads((home / "pins").read_text()) | {"root": root}))
subprocess.run([*rooms.verifier(home / "kit", "root"), keep / "root.proof", "--toy"], check=True, stdout=subprocess.DEVNULL)
print(said := run("check.py", home, "--once", "--toy", codes=[1]).splitlines()[-1])
assert re.search(r"twin\S* the verifier says NO: .*(check|claim) fails", said)
print("ok")
