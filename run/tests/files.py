# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the road for long requests does with files: caps, disks, locks and leftovers. files.py DIR, behind rooms.sh DIR"""

import fcntl
import json
import os
import shutil
import subprocess
import sys
import tempfile
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parent.parent.parent
sys.path[0] = str(ROOT)
import check
from functions.ends import facts
from own import take, begun, private
from run.long import setup as long
from run.hall import Seats

top = Path(sys.argv[1]).resolve()
work, plans, toy = Path(tempfile.mkdtemp(dir=top)), top / "site/private/plans", top / "toy"
call = lambda *words: subprocess.run([sys.executable, *words], cwd=ROOT, capture_output=True, text=True).stderr
seen = lambda folder: sorted((x, x.lstat().st_mtime_ns) for x in folder.rglob("*"))


def sparse(path, size=1):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.touch(), os.truncate(path, size)


# Only a proof may be large, and only as large as the client's kit says.
(kit := work / "kit").mkdir()
shutil.copy(plans / "1k/proof.jsonl.thin", kit / "proof.thin")
for most in 2**25, 2**27:
    facts.write(kit, most)
    assert check.largest(kit) == max(most, 2**26)
(kit / "facts").write_text((told := (kit / "facts").read_text()).replace("{", '{"judges": {"judge": 9}, ', 1))
assert check.batch_programs(kit)[0], "a judge's name hides the programs"
(kit / "facts").write_text(told)
for name, size in ("a/proof", 2**27), ("b/proof", 2**27 + 1), ("a/layout", 2**26 + 1):
    sparse(work / "given" / name, size)
files, odd = check.listed({"x": work / "given"}, check.largest(kit))
assert [*files] == ["x/a/proof"] and len(odd) == 2

# A home that wasn't opened leaves nothing.
for name in "kit.txz", "text/tokenizer.json", "text/chat.json", "text/bytes", *(
    f"keep/{stack}.{end}" for stack in ("weights", "safeguard") for end in ("proof", "names")
):
    sparse(work / "public" / name)
assert (
    "unpacked" in call("run/ask.py", work / "home", "--open", work / "public", *["0" * 64] * 4)
    and not (work / "home").exists()
)

# A setup counts its disk ahead.
vars(long).update(
    o=SimpleNamespace(
        site=work,
        checkpoint=None,
        converted=None,
        served=None,
        turn=["x"],
        guard=None,
        ahead=False,
        beside=None,
        drawn=None,
        ids=False,
        bare=False,
        plan=None,
    ),
    private=work,
    far=False,
    paired=False,
    fixes={},
    bare=False,
    spread=True,
    function="ints",
    linked=False,
    site={"rooms": "abcde"},
    ROOT=work,
)
sparse(work / "build/prove")
with patch("shutil.disk_usage", return_value=SimpleNamespace(free=2**41)), patch("run.member.admitted"), patch(
    "sys.exit"
) as refused:
    long.ahead({})
assert "need about 3,220 GiB" in refused.call_args[0][0]

# One call at a time, also behind a program that outlived its caller.
fcntl.flock(lock := os.open(private(begun(work / "site") / "private"), os.O_RDONLY), fcntl.LOCK_EX)
(begun(work / "linked") / "public").symlink_to(work)
assert "link" in call(
    "run/long/setup.py", "setup", toy / "maverick", work / "linked", "--rooms", "1k,2k", "--table", toy / "rooms.json"
)
assert "still works" in call(
    "run/long/setup.py", "setup", toy / "maverick", work / "site", "--rooms", "1k,2k", "--table", toy / "rooms.json"
)
long.enter(o=SimpleNamespace(turn=[]), private=work, held=[lock])
long.steps.run("test", "-e", f"/proc/self/fd/{lock}")

# A plan is only read, and made in a folder of one's own alone.
(plan := shutil.copytree(plans, work / "plan", symlinks=True, ignore=shutil.ignore_patterns("own"))).joinpath(
    "examined"
).touch()
(plan / "1k/proof.jsonl.fit").touch()
before = seen(plan)
long.far = long.bare = True
long.o.plan, long.site = plan, {"rooms": json.loads((toy / "rooms.json").read_text())}
take(plan)
before = seen(plan)
long.plans(work / "plans")
(plan / ".own").unlink()
before = seen(plan)
assert not (work / "plans/examined").exists() and not [*work.glob("plans/*/*.fit")]
long.o.plan = work / "plans"
long.programs(work / "programs")
assert (
    "wasn't begun" in call("run/long/setup.py", "plan", plan, plan, "--rooms", "1k", "--table", toy / "rooms.json")
    and seen(plan) == before
)
assert "wasn't planned here" in call("run/long/setup.py", "setup", toy / "maverick", work / "site", "--plan", plan)

# A stop ends the turn behind the running room.
seats, room = object.__new__(Seats), type("Room", (), {"total": None})()
seats.at, seats.met, seats.owes = None, Counter(), list
seats.site, seats.stopped, seats.lost, seats.refused, seats.take = {}, [], [], [], lambda *x: seats.stopped.append(x)
seats.prove([(room, [1]), (room, [2])])
assert len(seats.stopped) == 1
print("passed")
