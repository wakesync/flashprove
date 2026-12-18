# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Who holds the cards when rooms and a sleeping writer take turns: turns.py DIR [CASE...], behind rooms.sh DIR ten
Stand-ins prove and check nothing, on copies of the site."""

import fcntl
import json
import os
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from contextlib import suppress
from itertools import count
from pathlib import Path

sys.path[0] = str(ROOT := Path(__file__).resolve().parents[2])
from run.seeds import H, hand

told = Path(os.environ.get("TOLD", "."))


def note(*words):
    with open(told / "events", "a") as file:
        print(*words, file=file)


def writer():
    return ["down", *(x for x in (told / "events").read_text().split() if x in ("up", "down", '"sleep"', '"wake"'))][-1]


def prove(room, proof, *words):
    """As the GPU prover under --late and --sleeps. A proof is its room and seed."""
    note("start", room, *["late"] * ("--late" in words))
    print("ready in 0 s", flush=True)
    number = count()
    for line in sys.stdin:
        if line == "sleep\n":
            note("sleep", room), print("asleep after 0 s", flush=True)
            continue
        if (state := writer()) not in ("down", '"sleep"' * ("PROVE_BESIDE" in os.environ)):
            sys.exit(note("CLASH", room, state) or 1)
        if state != "down" and (told / f"no room {room}").exists():
            sys.exit(note("no room", room) or 10)
        if "trial" not in line and "--no-fuse" not in words and (told / "heap").exists():
            sys.exit((told / "heap").unlink() or 8)
        note("trial" if "trial" in line else "batch", room, *["slow", state] * ("--no-fuse" in words))
        folder, made = Path(proof.replace("%", str(next(number)))).parent, f"{room} {line[:64]}"
        (folder / "proof").write_text(H(9, made.encode()).hex() if "trial" in line else made)
        (folder / "openings").touch()
        shutil.copyfile(folder / "requests", folder / "receipts")
        print("batch 0\nwrote it", flush=True)
    note("end", room)


def renew(name, proof, keep):
    note(name, writer(), *["CLASH"] * ("PROVE_BESIDE" in os.environ))
    shutil.copytree(Path(keep).with_name("keep") / "public", Path(keep, "public"), dirs_exist_ok=True)
    Path(keep, "guard" * name.startswith("guard"), "key").write_bytes(os.urandom(32))
    Path(proof).touch()


def serve(*words):
    from run import hall, keeps, shift

    made, sit, deal, opened = shift.Site.__init__, hall.Seats.sit, hall.Hall.deal, subprocess.Popen

    def init(self, site, work, words, *more, **named):
        made(self, site, work, words, *more, **named | {"hold": 2})
        self.words = [x for x in words if x in ("--late", "--sleeps")]

    def seated(self, room, late=False):
        assert room is self.room or not (self.at or self.owes())
        sit(self, room, late)
        self.words = ["--late", "--sleeps"] * late

    def dealt(self, waiting, *more):
        """The second room waits for the first, and perhaps a signal comes then."""
        later = [r for r in waiting if r["room"] == "2k"] * any(r["room"] == "1k" for r in waiting)
        later or waiting and "STOPS" in os.environ and signal.raise_signal(signal.SIGTERM)
        turn, left = deal(self, [r for r in waiting if r not in later], *more)
        return turn, left + later

    def popen(words, **how):
        logged = ["sh", "-c", 'echo up >> $0; tee -a $0 | "$@"; e=$?; echo down >> $0; exit $e', told / "events"]
        return opened([*logged * ("serve" in words), *words], **how)

    shift.Site.__init__, hall.Seats.sit, subprocess.Popen = init, seated, popen
    shift.Site.command = lambda self, name, proof, keep: [
        sys.executable,
        __file__,
        *(("prove", self.room.name, proof) if name == "proof" else ("renew", name, proof, keep)),
    ]
    shift.Site.judge = lambda self, folder, *_: (True, ["YES", H(9, (folder / "proof").read_bytes()).hex()])
    shift.Site.linked, keeps.Kept.crowded = lambda *_: True, lambda self: self.clear(for_good=True)
    if (told / "last").exists():  # The first copy has room for one batch.
        shift.Site.fresh = lambda self, keep: 9 if keep != self.first else not (keep / "served").exists()
    if (told / "brief").exists():  # Replies end early, and the rooms count as tied.
        span = hall.Hall.span
        hall.Hall.span = lambda self, *x: setattr(self, "alike", 10**6) or span(self, *x)
        hall.Hall.seat = lambda self, r: r["span"][0]
    hall.Hall.deal = dealt if (told / "later").exists() else deal
    os.environ["PROVE_BESIDE"], sys.argv = "2.6", [
        "run/service.py",
        told / "site",
        told / "spool",
        *["--drain"] * ("--turns" not in words),
        *words,
    ]
    sys.argv = [*map(str, sys.argv), "--mark", str(told / "mark")]
    runpy.run_path(str(ROOT / sys.argv[0]), run_name="__main__")


def visit(site, _, *words):
    """As service.py under run/both.py."""
    global told
    os.environ["TOLD"] = str(told := Path(site).parent)
    note("visit", time.time())
    serve(*words)


def laid(name, short, long, files):
    told = Path(tempfile.mkdtemp(prefix=f"turns.{name}.", dir=top))
    skipped = shutil.ignore_patterns("replay", "alone*", "programs", "turn.*", "watched", "spool", "due*", "trial.*")
    shutil.copytree(top / "site", told / "site", symlinks=True, ignore=skipped)
    (told / "site/private/programs").symlink_to("plans")
    take(told / "site"), begun(told / "spool"), (told / "spool/in").mkdir(0o770)
    (told / "site/private/keep/served").unlink(missing_ok=True)
    for path, content in files.items():
        (told / path).write_text(content)
    (told / "spool/in" / ("0" * 16)).write_text(
        "".join(
            json.dumps({"text": f"t{i}", "temperature": 0, "limit": 8 if i < short else most, "hand": x, "mine": x})
            + "\n"
            for i, x in enumerate(hand(told / "site", short + long).read_text().split())
        )
    )
    return told


def road(name, short, long, words, files):
    """The events of the calls, but for the writer's requests."""
    told = laid(name, short, long, files)
    if name == "both":  # Two sites with one key take turns, until no line is open.
        (key := (other := laid(name, short, long, files)) / "site/private/keep/master/key").unlink()
        key.symlink_to(told / "site/private/keep/master/key")
        (other / "site/private/group").symlink_to(told / "site/private"), (other / "site/private/place").write_text("a")
        (told / "site/private/keep/master/sites").write_text(f"a {2**20}")
        (other / "site/private/name").write_text("other")
        both.SERVICE = sys.executable, __file__, "visit"
        call = lambda x: [str(x / "site"), str(x / "spool"), "--batches", *words.split()]
        fcntl.flock(lock := os.open(told / "site/private/keep", os.O_RDONLY), fcntl.LOCK_EX)
        assert "still runs" in both.serve([*call(told), "--", *call(other)]) and not (told / "spool/SHUT").exists()
        os.close(lock)
        with suppress(SystemExit):
            raise AssertionError(both.serve(["--drain", *call(told), "--", call(other)[0], str(told)]))
        threading.Timer(4, os.kill, [os.getpid(), signal.SIGTERM]).start()
        assert not both.serve([*call(told), "--", *call(other)]) and not (other / "events").exists()
        (told / "events").unlink()
        assert not both.serve(["--drain", *call(told), "--", *call(other)])
        times = [re.findall("visit (.*)", (x / "events").read_text()) for x in (told, other)]
        assert times[0][0] < times[1][0] < times[0][1] < times[1][1] and not both.undone(other / "spool")[0]
        (watched := other / "site/private/watched").write_text("[]")
        assert not both.serve(["--drain", *call(told), "--", *call(other)]) and "spool/in" in watched.read_text()
        (other / "spool/in/no ask").touch()  # It is looked at once.
        assert both.serve(["--drain", *call(told), "--", *call(other)]) == 5
        (other / "spool/out/replies/no ask").write_text("{}\n")  # This never moves.
        assert both.serve(["--drain", *call(told), "--", *call(other)]) == 5
        for file, size in ("served", 10**5), ("master/tried", 1022):  # A spent site doesn't end the others.
            (other / "site/private/keep" / file).write_text("." * size)
        (other / "spool/in" / ("2" * 16)).touch()
        assert both.serve(["--drain", *call(other), "--", *call(told)]) == 5 and not (told / "spool/SHUT").exists()
        assert both.serve(["--drain", *call(other), "--", *call(told)]) == 5  # Its door stays shut.
        assert "of its own" in both.serve(["--drain", *call(told), "--", call(other)[0], str(told / "spool")])
        assert "another" in both.serve(["--drain", call(told)[0], call(other)[1], "--", call(other)[0], call(told)[1]])
        (told / "spool/SHUT").touch()  # An older file doesn't make a failure look spent.
        assert "failed" in both.serve(["--drain", *call(told), "--lengths", str(told / "none"), "--", *call(other)])
        (other / "spool/SHUT").unlink(), (told / "spool/SHUT").unlink()
        (told / "site/private/HALTED").touch(), (other / "spool/in" / ("1" * 16)).touch()
        visits = (other / "events").read_text()
        assert "failed" in both.serve(["--drain", *call(other), "--", *call(told)])
        assert (told / "spool/HALTED").exists() and (other / "events").read_text() == visits
        (told / "site/private/HALTED").unlink()  # The next call opens the doors.
        assert both.serve(["--drain", *call(told), "--", *call(other)]) == 5 and not (told / "spool/HALTED").exists()
    if name == "shared":  # A halt reaches the site whose key it shares, and stays while that one has it.
        (other := begun(told / "other") / "private/keep/master").mkdir(0o700, parents=True)
        (key := told / "site/private/keep/master/key").rename(other / "key")
        key.symlink_to(other / "key")
        (told / "site/private/group").symlink_to(told / "other/private"), (told / "site/private/place").write_text("a")
        (other / "sites").write_text(f"a {2**20}")
        (told / "other/private/site.json").touch()
        (told / "log").write_text(f"{'7' * 64}\n")
        for log in True, False:
            (path := told / "site/private/logs").write_text(str(told / "log")) if log else path.unlink()
            call = [sys.executable, __file__, "serve", "--batches", "1"]
            assert subprocess.run(call, env=os.environ | {"TOLD": str(told)}, cwd=ROOT).returncode
            (told / "site/private/HALTED").unlink(missing_ok=True)
        assert (told / "spool/HALTED").exists()
        (told / "other/private/HALTED").unlink()
    if name == "spent":  # The last copy's proofs leave, and the next call doesn't start.
        for _ in range(2):
            call = [sys.executable, __file__, "serve", "--batches", "2"]
            assert subprocess.run(call, env=os.environ | {"TOLD": str(told)}, cwd=ROOT).returncode
        assert (told / "spool/SHUT").exists() and any(told.glob("spool/out/batches/*"))
        assert (told / "events").read_text().split().count("up") == 1
    for stops in [{"STOPS": "1"}] * (name == "stop") + [{}] * (name != "both"):
        own = os.environ | stops | {"TOLD": str(told)}
        subprocess.run([sys.executable, __file__, "serve", "--batches", *words.split()], env=own, check=True, cwd=ROOT)
    for i, r in enumerate(lines(told / "spool/out/replies" / ("0" * 16))):
        at = told / "spool/out/batches" / r["proofs"][0]["batch"]
        assert {(at / "room").read_text(), (at / "proof").read_text()[:2]} == {
            "1k" if i < short or name == "fills" else "2k"
        }
    print(name, found := ", ".join(x for x in (told / "events").read_text().splitlines() if x[0] != "{"), flush=True)
    assert "CLASH" not in found
    return found


if __name__ == "__main__":
    if step := {"prove": prove, "renew": renew, "serve": serve, "visit": visit}.get(sys.argv[1]):
        sys.exit(step(*sys.argv[2:]))
    from own import begun, take
    from run import both
    from run.ask import lines
    from run.hall import Hall

    small, _ = Hall((top := Path(sys.argv[1]).resolve()) / "site", "1").rooms
    most, n, fit = small.most, len(small.places), "site/private/plans/2k/proof.jsonl.fit"
    served = f"site/private/{max(top.glob('site/private/keep*/key')).parent.name}/served"
    ahead = lambda found, *words: [*map(found.index, words)] == sorted(map(found.index, words))
    last = {"last": "", "site/private/keep/master/tried": "." * 9, "site/private/keep/master/sites": "first 0\n"}
    cases = {
        "one": (3 * n, 0, "1k=1", {}, lambda x: x.count("up") == 1 and x.count("sleep 1k") > x.count("start")),
        "two": (3 * n, 1, "1", {}, lambda x: x.count("up") == 1 and x.startswith("up, start 1k late")),
        "tight": (2 * n, 1, "1", {fit: '{"beside": 0, "weights": 0}'}, lambda x: ahead(x, "down", "start 2k")),
        "cold": (
            n,
            1,
            "1",
            {fit: '{"beside": 3e9, "asleep": 0, "heap": 0, "words": {}, "weights": 1e11}'},
            lambda x: ahead(x, '"sleep"', "down", "start 2k"),
        ),
        "full": (3 * n, 1, "1", {"no room 2k": ""}, lambda x: x.count("no room") == 1 and x.count('"sleep"') == 1),
        "paced": (
            2 * n,
            1,
            "1k=1,2k=1 --pace 25",
            {},
            lambda x: x.count("up") == 1 and x.count("batch 1k") == x.count("batch 2k"),
        ),
        "ticks": (2 * n, 0, "1k=1 --pace 25", {}, lambda x: "sleep 1k" in x and "batch 1k, batch 1k" not in x),
        "slow": (2 * n, 1, "1", {"heap": ""}, lambda x: "batch 1k slow down" in x),
        "idle": (1, 0, "1 --turns 3", {}, bool),
        "shared": (1, 1, "1", {}, bool),
        "spent": (2 * n, 0, "1 --go-on", last, bool),
        "closes": (1, 0, "1 --turns 2", {}, bool),
        "fills": (n, 3 * n, "1k=1,2k=1", {"brief": ""}, lambda x: "start 2k" not in x and x.count("batch 1k") == 4),
        "both": (6 * n, 1, "1 --turns 2", {}, bool),
        "later": (2 * n, 1, "2", {"later": ""}, lambda x: "sleep 1k, trial 1k, end 1k, start 2k" in x),
        "stop": (2 * n, 1, "2", {"later": ""}, bool),
        "renewal": (2 * n, 1, "1", {served: "." * 10**5}, lambda x: "setup down" in x),
        "alone": (2 * n, 0, "1k=1", {served: "." * 10**5}, lambda x: "setup down" in x),
    }
    for name in sys.argv[2:] or cases:
        *how, holds = cases[name]
        assert holds(road(name, *how)), name
    print("passed")
