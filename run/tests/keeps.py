# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Two rooms on one key, with made-up weights on the CPU: renewals, and exits that blame no card.

python3 run/tests/keeps.py DIR    after make -C cpu, and ./build.sh verifier
"""

import os
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
from faults import Halt, Shift
from plan import link, master
from plan.function import Function, axes
from run import keeps

TOP, LINKS = Path(sys.argv[1]).resolve(), {"weights": "link", "safeguard": "guard-link"}
CODES = """code=$(head -1 $0); sed -i 1d $0
case $code in "") exec "$@";; 5) "$@" | sed -u "4s/.*/dropped a proof/";; 55) "$@" | sed -u "4s/.*/dropped a proof/;6s/.*/dropped a proof/"; exit 5;; 9) read line; echo $line | "$@"; read line; esac; exit $code"""


def plan(room, tails=1280):
    F = Function(room, 2, weight_running=384, running_width=1, weight_tails=tails)
    F.program.header["safeguard"] = "matrices none"
    for name in "both", "safeguard":
        F.fetch(w := F.weights(name, {"words": ((F.card, axes(line=5)), axes(entry=320), 1)}))
        F.wait(w)
    for w in F.commitments:
        F.engine.open_weights(w.handle)
    F.engine.open_all()
    F.program.write(TOP / room)
    return F


def words(program, proof, keep):
    second = ["--second", keep / "guard"] * (program in ("short", "long"))
    keep = keep / "guard" if program in ("guard.setup", LINKS["safeguard"]) else keep
    (keep / "key").exists() or (keep / "key").write_bytes(os.urandom(32) + b"keyed streams".ljust(72, b"\0"))
    return [
        TOP / program,
        proof,
        "--weights",
        TOP,
        "--keep",
        keep,
        "--weights-key",
        keep / "key",
        "--master-key",
        next(keep.glob("master/key"), keep / "key"),
        *second,
    ]


def verified(program, proof, *more):
    return not subprocess.run(
        [ROOT / "verifier/target/release/verifier", "--toy", TOP / program, proof, *more], stdout=subprocess.DEVNULL
    ).returncode


class Plain(Shift):
    plain, files, links, known = True, [], LINKS, b"known"

    def command(self, name, proof, keep):
        """The first starts end as the file "codes" says."""
        if name != "proof":
            return [ROOT / "cpu/prove", *words(name, proof, keep)]
        return [
            "sh",
            "-c",
            CODES,
            TOP / "codes",
            sys.executable,
            ROOT / "cpu/batches.py",
            *words(self.room, proof, keep),
        ]

    def requests(self, batch):
        return b""

    def linked(self, name, proof, keep):
        return verified(name, proof)

    def judge(self, folder, batch, keep):
        return verified(
            self.room, folder / "proof", "--keep", keep, "--head", f"safeguard={keep}/guard/safeguard.index"
        ), ""

    def release(self, folder, batch, keep, said):
        released.append((self.room, keep.name))


class Rooms(keeps.Kept, Plain):
    paths = TOP / "short", TOP / "long"

    def take(self, room, batches, codes=""):
        (TOP / "codes").write_text(codes.replace(" ", "\n"))
        self.room = room
        self.read(TOP / room)
        self.prove(batches)

    def fresh(self, keep):
        return super().fresh(keep) - 39  # The plain prover books trials.


for name in "both", "safeguard":
    TOP.mkdir(mode=0o700, exist_ok=True), (TOP / name).mkdir()
    (TOP / name / "words").write_bytes(os.urandom(2 * 5 * 320))
plan("other", 256), plan("long"), plan("short").setup().write(TOP / "whole")
for stack, start, home in ("weights", "", "keep"), ("safeguard", "guard.", "keep/guard"):
    master.write(master.alone(TOP / "whole", stack, TOP / f"{start}setup"), TOP / f"{start}master")
    link.plan(TOP / "whole", stack).write(TOP / LINKS[stack])
    (TOP / home / "master").mkdir(parents=True)
    for name, keep in (f"{start}master", f"{home}/master"), (f"{start}setup", "keep"), (LINKS[stack], "keep"):
        subprocess.run([ROOT / "cpu/prove", *words(name, TOP / "unused", TOP / keep)], check=True)
shutil.copytree(TOP / "keep/guard/public", TOP / "keep/public", dirs_exist_ok=True)

keeps.time.sleep, released = lambda seconds: None, []
shift = Rooms(TOP, Path(tempfile.mkdtemp(dir=TOP)), TOP / "keep", TOP / "short", [], TOP / "mark")
shift.refused = []
shift.take("short", [0])
shift.take("short", [1, 2], "10 11 5")
shift.take("short", [1, 2, 3], "9")
assert len(released) == 4 and len(shift.refused) == 2 and not shift.shift
shift.twice = 1
shift.take("short", [4], "55")
shift.twice = 0
assert (
    len(released) == 4 and len(shift.refused) == 3 and not shift.shift
), "a refused batch that is proved twice halts nothing"
for room in ("long", "short") * 2:
    shift.take(room, [1, 2])
assert len(released) == 12 and released[-1][1] != "keep" and not [*TOP.glob("keep/**/key")][2:], released
try:
    shift.read(TOP / "other")
    sys.exit("other tails were taken")
except Halt:
    shift.strict = True
try:
    shift.take("short", [1, 2], "1")
    sys.exit("no halt")
except Halt:
    shift.stop()
assert (
    len(released) == 12
    and len(shift.settle()) == 2
    and [*shift.work.glob("start*/0/requests")]
    and [*TOP.glob("PROVING.*")]
)
(TOP / "HALTED").unlink()
shift = Rooms(TOP, Path(tempfile.mkdtemp(dir=TOP)), TOP / "keep", TOP / "short", [], TOP / "mark")
shift.take("short", [1])
used, booked = shift.copy(), shift.booked
shift.booked = lambda keep: booked(keep) * (keep != used)
shift.take("short", [1])
assert (
    released.pop()[1] != used.name and not (used / "key").exists() and not [*TOP.glob("keep*/*.unchecked")]
), "a copy without tails loses its key"
print("ok")
