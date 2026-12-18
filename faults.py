# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a server does about faults (spec/MACHINE.md, section 9). serve.py and run/ prove through this.

    python3 faults.py vouch FOLDER POINTS [MARK [lost]]

takes the PRF key in FOLDER back into use, after a move or a restore. POINTS are added to its counts. They must cover all
that any other state of this file has shown, or proofs will show the weights. MARK is the folder of --mark, and "lost" says that the key's mark is gone.
The safeguard's keys lie in keep/guard and keep.N/guard, and count for themselves. From 15 POINTS on, a key takes no further commitment, commit proof or link of its own copy, since these count too; batches go on.
A folder keep or keep.N can also lose its key file: the next one then takes its place. Never do so in a copy of a site.
"""

import ctypes
import fcntl
import json
import os
import re
import secrets
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import time
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from contextlib import suppress
from dataclasses import dataclass, field
from itertools import count, takewhile
from pathlib import Path
from queue import Empty, Queue
from threading import Thread

from erase import erase, later, sweep
from own import MADE, STATE, sheltered, private as closed, usage
from run.seeds import H

ROOT = Path(__file__).resolve().parent
NAMED = _, _, CHECK_FAILS, HEAP_IS_FULL = 0, 3, 4, 8  # the prover's exit codes that need no person
LONG = DROPPED, ROW_REFUSED, NO_ROOM, TAILS_ARE_USED = 5, 9, 10, 11  # Subclasses may go on behind these.
NO_TEXT = 2, 10, 11, 12  # No text can cause these, nor a kill from outside, so the next call proves the batch.
SIGNALLED = 15, -signal.SIGTERM, -signal.SIGINT, -signal.SIGHUP
AHEAD, ANY, GRACE, MARKED = 3, 2**60, 900, b"marked".ljust(72, b"\0")
GUARD = "guard"  # the safeguard's folder in that of a copy
SLOW, STOPPED = "--no-fuse --one-track --no-wait --host-heap 64".split(), "the server stopped"
COUNTERS = (
    "--query-gpu=uuid,ecc.errors.uncorrected.aggregate.total",
    "--query-remapped-rows=gpu_uuid,remapped_rows.pending,remapped_rows.failure",
)


class Halt(Exception):
    pass


def asked(verifier, *waits):
    """One that was told to stop has refused nothing, and one that lacked the means is asked again."""
    for wait in waits or (5, 60, 0):
        if (
            done := subprocess.run(verifier, stdout=subprocess.PIPE, text=True, start_new_session=True)
        ).returncode not in (3, -signal.SIGKILL):
            break
        time.sleep(wait)
    if done.returncode in SIGNALLED[1:]:
        raise Halt("The verifier was told to stop.")
    return done


def busy(cards):
    """Whether another program still holds 2 GiB of a card after a minute."""
    chosen, most = os.environ.get("CUDA_VISIBLE_DEVICES"), 2048 + 1000 * float(os.environ.get("PROVE_BESIDE", 0))
    with suppress(OSError, ValueError, subprocess.SubprocessError):
        for _ in range(60):
            used = subprocess.check_output(
                [
                    "nvidia-smi",
                    "--query-gpu=memory.used",
                    "--format=csv,noheader,nounits",
                    *[f"--id={chosen}"] * bool(chosen),
                ],
                timeout=60,
            )
            if max(map(int, used.split()[:cards])) < most:
                return False
            time.sleep(1)
        return True


def local(*folders):
    """Counts rest on locks and writes that network disks don't promise."""
    for folder in folders:
        there = next(x for x in (folder, *folder.parents) if x.exists())
        kind = subprocess.run(["stat", "-fc", "%T", there], stdout=subprocess.PIPE, text=True).stdout.strip()
        if kind.startswith(("nfs", "cifs", "smb", "v9fs", "lustre", "ceph", "gpfs", "afs")):
            sys.exit(f"{folder} lies on {kind}. PRF keys and marks need local disks.")


def homes(keep):
    """The folders of a copy that have a key."""
    return [keep, *filter(Path.is_dir, [keep / GUARD])]


def secret(lines):
    """The opens that spend tails."""
    return [x for x in map(json.loads, lines) if x["op"] == "open" and "keep" in x and x["stack"] != "index"]


def place(key):
    return struct.pack("<3Q", (x := key.stat()).st_ino, *divmod(x.st_ctime_ns, 10**9))


def pad(tails):
    """The part of kept tails that hides no positions."""
    return max(16, tails // 256)


def records(key, mark):
    """The key file's records and its mark's, or None if the file was copied or put back."""
    with open(key, "rb") as file, suppress(FileNotFoundError):
        fcntl.flock(file, fcntl.LOCK_SH)
        if MARKED not in (data := file.read()):
            return data[32:]
        if (outside := (mark / f"{H(26, data[:32]).hex()}.key").read_bytes())[:24] in (bytes(24), place(key)):
            return data[32:] + outside[24:]


def vouch(folder, points, mark=STATE, *lost):
    with open(key := Path(folder) / "key", "rb") as file:
        fcntl.flock(file, fcntl.LOCK_EX)
        data, most = file.read(), {}
        if not (path := Path(mark) / f"{H(26, data[:32]).hex()}.key").exists() and lost != ("lost",) or int(points) < 0:
            usage(__doc__)
        for name, shown in struct.iter_unpack("<64sQ", data[32:] + (path.read_bytes()[24:] if path.exists() else b"")):
            most[name] = max(most.get(name, 0), shown)
        path.parent.mkdir(mode=0o700, parents=True, exist_ok=True)
        with open(new := path.with_suffix(".new"), "wb", opener=lambda *x: os.open(*x, 0o600)) as out:
            out.write(
                place(key)
                + b"".join(
                    struct.pack("<64sQ", name, shown + int(points) * any(name[32:])) for name, shown in most.items()
                )
            )
            out.flush()
            os.fsync(out)
        MADE.add(path.absolute())
        new.replace(path)


def logged(log, feed, ahead, *command):
    """Runs where the GPUs are. The prover's times can name the model, so they go to a private file."""
    with open(log, "a", buffering=1) as out, open(os.open(feed, os.O_RDONLY | os.O_NONBLOCK)) as lines:
        os.set_blocking(lines.fileno(), True)
        print("began", time.time(), file=out)
        if ahead and (
            code := subprocess.run([sys.executable, "-Es", ROOT / "run/cache.py", ahead], stdout=out).returncode
        ):
            sys.exit(print("ended", time.time(), code, file=out) or 1)
        running = subprocess.Popen(
            command, stdin=lines, stdout=out, stderr=subprocess.PIPE, errors="replace", close_fds=False
        )
        for kind in signal.SIGINT, signal.SIGTERM, signal.SIGHUP:
            signal.signal(kind, lambda *_: running.terminate())

        def tell():
            for line in running.stderr:
                with suppress(OSError):
                    out.write("stderr: " + line), sys.stderr.write(line)

        (telling := Thread(target=tell, daemon=True)).start()
        telling.join(2 if (code := running.wait()) == 13 else None)  # Then a helper may hang. Else it is leaving.
        try:
            print("\nended", time.time(), code, file=out)
        finally:
            os._exit(bool(code))


def waits(command, proof):
    """Odd values can slow one card by half a minute, so the others wait two. The caller's number stands, and a fit's."""
    with suppress(ValueError, OSError):  # without a fit
        fit = str(command[command.index("--fit") + 1])
        fit = f"{command[command.index(proof) - 1]}.fit" if fit.startswith("--") else fit
        command = [*command, *(f"--{word}" for word in json.loads(Path(fit).read_text())["words"])]
    return ["--patience", "10"] * ("--patience" not in command)


@dataclass(eq=False)
class Job:
    """A seed gives one file at most. Further runs under it are trials."""

    batch: object
    seed: str = field(default_factory=lambda: os.urandom(32).hex())
    keep: Path = None
    held: Path = None  # its files
    twice: bool = False
    slow: bool = False
    suspect: bool = False  # The prover refused it.
    crashed: bool = False
    said: object = None


@dataclass(eq=False)
class Run:
    job: Job  # None for the known batch, and for a dropped one
    trial: bool  # It writes the proof's digest alone.
    folder: Path
    good: bool = None


class Start:
    """One process of the prover."""

    def __init__(self, shift, folder, command, keep=None, slow=False):
        self.folder, self.keep, self.slow, self.runs, self.lines = folder, keep, slow, [], Queue()
        self.wrote = self.ended = self.passed = self.staged = 0
        self.code, self.hung = None, False
        self.sleeps = self.asleep = "--sleeps" in command
        os.mkfifo(folder / "feed", 0o600)
        self.feed = os.open(folder / "feed", os.O_RDWR)
        (folder / "log").touch(0o600)
        ahead = shift.weights if "--pin" in command else ""
        self.process = subprocess.Popen(
            [*shift.turn, sys.executable, "-Es", __file__, "logged", folder / "log", folder / "feed", ahead, *command],
            cwd=shift.cwd,
            stdin=subprocess.DEVNULL,
            pass_fds=[shift.lock] * bool(shift.lock),
            start_new_session=True,
        )
        Thread(target=self.follow, daemon=True).start()

    def follow(self):
        with open(self.folder / "log", errors="replace") as file:
            line = last = ""
            while not last.startswith("ended "):
                over, line = self.process.poll() is not None, line + file.readline()
                if over and not line.endswith("\n"):
                    line = f"ended {time.time()} {self.process.returncode or 1}\n"
                if line.endswith("\n"):
                    self.lines.put(last := line)
                    line = ""
                else:
                    time.sleep(0.01)

    def close(self):
        self.feed = self.feed if self.feed is None else os.close(self.feed)


class Cards:
    """How programs reach the GPUs."""

    turn, plain, cwd, weights, lock = [], False, None, "", None

    def __init__(self, **how):
        self.__dict__ |= how

    def alone(self, command, line=""):
        start = Start(self, Path(tempfile.mkdtemp(prefix="alone", dir=self.work)), command)
        os.write(start.feed, line.encode())
        while not (line := start.lines.get()).startswith("ended "):
            start.close()
        if (code := int(line.split()[2])) in SIGNALLED:
            self.told()
        return code

    def told(self):
        raise Halt("The prover was told to stop.")

    def once(self, command, proof):
        """A one-time proof or link counts only if the cards give it again in another order."""
        if self.plain:
            return not self.alone(command(proof))
        seed, again = Job(None).seed, self.work / f"{proof.name}.{os.urandom(4).hex()}"
        return not (
            self.alone([*command(proof), "--batches", "-"], seed + "\n")
            or self.alone([*command(again), "--batches", "-", "--shift", "1"], seed + " trial\n")
            or again.read_text().strip() != H(9, proof.read_bytes()).hex()
        )


class Shift(Cards):
    """Proves batches. A proof leaves once the verifier has accepted it, and either the next "hold" proofs too, or a trial has given the expected digest.
    A patient shift lets proofs out only at a trial or in settle(). A prover that sleeps between turns has a trial once in "every" batches.
    A strict shift halts at any fault, keeps its files and sends no signal. Subclasses say how to prove, judge, release and link.
    """

    links, known, ending, marked, halting, unasked = None, None, "", False, False, None

    def __init__(
        self,
        private,
        work,
        keep,
        program,
        words,
        mark=STATE,
        hold=2,
        twice=0,
        patient=False,
        every=64,
        abreast=3,
        strict=False,
    ):
        assert not ctypes.CDLL(None).prctl(4, 0, 0, 0, 0)  # It holds the seeds, so it can't be traced.
        self.plain or local(keep, mark)
        self.private, self.work, self.first, self.words, self.mark = (
            closed(private),
            work,
            keep,
            [*words],
            sheltered(mark),
        )
        self.hold, self.twice, self.patient, self.pool = hold, twice, patient, ThreadPoolExecutor(abreast)
        self.waiting, self.staged, self.lost, self.names = deque(), [], [], count()
        self.at, self.shift, self.proved, self.tried, self.every, self.strict = None, 0, 0, 0, every, strict
        self.read(program)
        if (path := private / "HALTED").exists():
            raise Halt(f"{path} says: {path.read_text()}Mend that, and then remove this file.")
        try:
            self.doubt, self.untested = bool(left := sweep(private, wait=True)), True
        except OSError as why:
            raise Halt(f"What a server left can't be erased: {why}")
        if not (self.plain or self.turn) and busy(self.cards):
            raise Halt("Another program uses the GPUs.")
        for key in (x / "key" for x in homes(keep) * (not self.plain)):
            if key.exists() and MARKED not in key.read_bytes():
                print(f"The PRF key in {key.parent} has no mark, so nothing stops a copy of it.", flush=True)
        self.counters, self.lock = self.count(), os.open(
            own := private / f"PROVING.{work.name}", os.O_CREAT | os.O_WRONLY | os.O_TRUNC, 0o600
        )
        fcntl.flock(self.lock, fcntl.LOCK_EX)
        os.write(self.lock, b"strict" * strict)
        (work / "spare").write_text("The disk took no reason.\n")  # Laid ahead, since a full disk may take no new file.
        later(private, 24, *(private / path.name[8:] for path in {*left} - {own}))  # Their logs stay for a look.
        [*map(erase, {*left} - {own})]
        if self.links and None in (records(x / "master/key", mark) for x in homes(keep)):
            self.halt("A first table's key file was moved, copied or put back; see faults.py.")

    def read(self, program):
        with open(program) as file:
            self.plan, self.cards = map(json.loads(next(file)).get, ("plan", "cards"), ("", 1))
            opens = secret(text for text in file if '"keep"' in text)
        self.tails, self.t = min((x["tails"] for x in opens), default=ANY), max((x["t"] for x in opens), default=1)

    def mark_halt(self, why):
        self.marked = self.untested = True
        for step in (
            lambda: (self.work / "spare").rename(self.private / "HALTED"),
            lambda: (self.private / "HALTED").write_text(why + "\n"),
            self.halted,
        ):
            with suppress(OSError):
                step()

    def halt(self, why):
        self.mark_halt(why)
        self.halting = True
        self.stop()
        raise Halt(f"HALTED: {why}")

    def stop(self):
        """Nothing that is still held may leave, since its seed is lost."""
        if self.at:
            self.waiting = {*self.owes()} - {*self.staged}
            with suppress(Halt):
                self.leave()
        self.lost += [(job.batch, "the server halted on it" if job.crashed else STOPPED) for job in self.owes()]
        self.staged, self.waiting = [], deque()
        for folder in self.work.glob("start*/*/"):
            self.strict and self.untested or erase(folder)
        self.untested or self.doubt or erase(self.private / f"PROVING.{self.work.name}")
        self.lock = self.lock and os.close(self.lock)

    def settle(self):
        """Waits for the last checks behind a sleeping prover. Returns the batches given up."""
        while self.at and self.at.asleep and self.at.passed < len(self.at.runs):
            self.listen()
            self.let_out() if self.sound() else self.mend()
        if self.at and self.at.asleep and self.at.process.poll() is None and not self.doubt:
            self.flush()
        lost, self.lost = self.lost, []
        return lost

    def owes(self):
        """Batches that need the cards once more."""
        return [
            *self.waiting,
            *self.staged,
            *(run.job for run in (self.at.runs[self.at.staged :] if self.at else []) if run.job),
        ]

    def told(self):
        self.untested = True
        self.stop()
        super().told()

    def halted(self):
        pass

    def heard(self, line):
        pass

    def count(self):
        with suppress(OSError, subprocess.SubprocessError):
            return [
                subprocess.run(
                    ["nvidia-smi", "--format=csv,noheader", x], timeout=60, check=True, capture_output=True
                ).stdout
                for x in COUNTERS * (not self.plain)
            ]

    def test(self):
        """Fills the cards and reads them back, which also clears what a killed prover left."""
        self.plain or self.turn or busy(self.cards)  # Another program may be leaving.
        if not self.plain and (
            self.alone([*self.prover, "--test-cards", "--gpus", str(self.cards)])
            or self.count() != self.counters
            or re.search(rb", [1-9Y]", (self.counters or [b""])[-1])
        ):
            self.halt(f"The GPUs failed their test, or count new errors. See the last log in {self.work}.")
        self.plain or self.counters or print("nvidia-smi gave no counts of memory errors.", flush=True)
        self.untested = False

    def usable(self, t=None):
        return self.tails

    def booked(self, keep):
        """How many batches the tails still hide."""
        return min(map(self.left, homes(keep)))

    def left(self, keep):
        if not (keep / "key").exists():
            return 0 if self.links else ANY
        if (known := records(keep / "key", self.mark)) is None:
            self.halt(f"The key file in {keep} was moved, copied or put back; see faults.py.")
        return (self.usable(self.dearest(keep)) - pad(self.tails) - max((x for _, x in struct.iter_unpack("<64sQ", known)), default=0)) // self.t

    def fresh(self, keep):
        """A copy serves a fixed number of batches, so that links don't show lost proofs."""
        most = (self.usable(t := self.dearest(keep)) - pad(self.tails) - 2) // t if self.links else ANY
        return most - max(2, most // 32) - path.stat().st_size if (path := self.served(keep)).exists() else most

    def copy(self, renew=True, after=-1):
        """The first copy with tails to spare, which is made and linked if there is none. One that is spent or unfinished loses key and trees."""
        for i in count(after + 1) if self.links else [0]:
            if not (keep := Path(f"{self.first}.{i}") if i else self.first).exists():
                if not renew:
                    return None
                self.renew(keep)
            own = [
                not i
                or (link := keep / x.relative_to(self.first) / "master").is_symlink()
                and link.resolve() == (x / "master").resolve()
                for x in homes(self.first)
            ]
            if not own[0] or not all(own) and os.path.lexists(keep / GUARD):
                continue
            whole = not i or all(own) and all((keep / f"public/{stack}.link").exists() for stack in self.links)
            if whole and min(self.booked(keep), self.fresh(keep)) > 0:
                return keep
            if (
                renew
                and self.links
                and (
                    not whole
                    or self.fresh(keep) <= 0
                    or keep not in [job.keep for job in self.owes() if job.held or job.suspect]
                )
            ):
                [*map(erase, [y for x in self.spent(keep) for y in (x / "key", *x.glob("[!i]*.tree.*"), *x.glob("*.unchecked"))])]  # but an index
        self.halt(f"The tails of {keep} are used up.")

    def dearest(self, keep):
        """Of the sites that open this copy."""
        return max([self.t, *(int(x.read_text()) for x in self.served(keep).parent.glob("dearest"))])

    def served(self, keep):
        return keep / "served"

    def spent(self, keep):
        return homes(keep)

    def renew(self, keep):
        self.leave()
        if shutil.disk_usage(self.first).free < 1.1 * sum(
            path.stat().st_size for x in homes(self.first) for path in x.glob("master/*")
        ):
            self.halt("The disk has no room for a further copy.")
        keep.mkdir(mode=0o700)
        (keep / "master").symlink_to(f"../{self.first.name}/master")
        if apart := homes(self.first)[1:]:
            (keep / GUARD).mkdir(mode=0o700)
            (keep / GUARD / "master").symlink_to(f"../../{self.first.name}/{GUARD}/master")
        for stack, name in *((None, f"{x.name}.setup") for x in apart), (None, "setup"), *self.links.items():
            self.untested, proof, command = (
                True,
                keep / f"{stack}.unchecked",
                lambda proof: self.command(name, proof, keep),
            )
            if not (
                self.once(command, proof) and self.linked(name, proof, keep)
                if stack
                else not self.alone(command(proof)) and (name != "setup" or self.booked(keep))
            ):
                erase(proof)
                self.halt(f"The link to the copy in {keep} failed.")
            self.untested = False
            stack or erase(proof)
        for path in keep.glob(f"{GUARD}/public/*"):
            shutil.copyfile(path, keep / "public" / path.name)
        for stack in self.links:
            (keep / f"{stack}.unchecked").rename(keep / f"public/{stack}.link")

    def start(self, keep=None, slow=False):
        """Without a copy, ahead of time, for a prover that waits to take the cards."""
        if keep := keep or not self.untested and self.copy(renew=False):
            (folder := self.work / f"start{next(self.names)}").mkdir()
            files = [word for kind in self.files for word in (f"--{kind}", folder / "%" / kind)]
            words = [x for x in self.words if not slow or x not in ("--defer", "--late", "--sleeps")]
            route = [*SLOW * slow, *["--shift", str(self.shift)] * bool(self.shift)]
            command = [*self.command("proof", proof := folder / "%/proof", keep), *files, *words, "--batches", "-"]
            own = lambda before, x: slow and before == "--fit" and Path(f"{x}.slow").exists()  # This route has its own fit.
            command = [f"{x}.slow" if own(before, x) else x for before, x in zip(["", *command], command)]
            self.at = Start(self, folder, [*command, *route, *waits(command, proof)], keep, slow)
            self.at.room = self.booked(keep)
        return keep

    def leave(self):
        if self.at:
            self.drain()
            at, self.at = self.at, None
            self.untested |= bool(at.code) or False in [run.good for run in at.runs]
            self.explain(at)

    def explain(self, at):
        """A crash, a lost mask, a key in doubt or a GPU's error waits for a person. The next start tests the cards."""
        if at.code in SIGNALLED:
            self.told()
        if (self.marked or at.code not in NAMED) and not self.halting:
            self.halt(
                f"A proof got no yes, a trial failed, or the prover did (code {at.code}). See {at.folder}, of which no file may leave."
            )

    def add(self, batch):
        self.waiting.append(Job(batch, twice=bool(self.twice) and not secrets.randbelow(self.twice)))

    def prove(self, batches=(), more=lambda: False):
        """Returns once the cards are free, and but for a prover that sleeps every proof has left or is given up. While more() holds, add() may bring further batches."""
        if not (batches or self.owes() or more() or self.waiting):
            return
        [*map(self.add, batches)]
        self.closing = not batches or self.proved + len(batches) >= self.tried + self.every
        while self.owes() or more() or self.waiting:
            if not self.owes():
                time.sleep(0.01)
            elif self.stretch(more):
                return
        if self.at and not self.at.asleep:
            self.leave()
        self.untested and self.test()

    def stretch(self, more):
        """Batches on one copy and one route. Says whether the prover has gone to sleep."""
        job = self.owes()[0]
        if job.keep and not (job.held or job.suspect or self.booked(job.keep)):
            job.keep = None
        slow = job.slow
        if (
            self.at
            and self.at.staged == len(self.at.runs)
            and (
                self.at.process.poll() is not None
                or self.at.keep != (job.keep or self.copy(renew=False))
                or not self.fits(job)
            )
        ):
            self.leave()
        self.untested and self.test()
        keep = self.at.keep if self.at else job.keep or self.copy()
        if self.known and self.hold and not self.trial(keep).exists():
            self.walk(keep)
        self.at or self.start(keep, slow)
        at, first = self.at, len(self.at.runs)
        at.asleep = False
        if self.known and self.hold and (self.doubt or not first):
            self.send([self.run(None, True)])
        while self.sound():
            self.send([*iter(lambda: self.next_run(more), None)])
            self.listen()
            self.let_out()
            if (
                at.sleeps
                and at.wrote == len(at.runs)
                and (at.runs[-1].trial or not self.closing)
                and not self.waiting
                and self.sound()
            ):
                self.send(["sleep\n"])
                while not at.asleep and at.code is None:
                    self.listen()
                if at.asleep:
                    return True
            if at.staged == len(at.runs) > first and not (self.waiting and self.fits(self.waiting[0])):
                return
        self.mend()

    def sound(self):
        return self.at.code is None and all(run.good is not False for run in self.at.runs[self.at.passed :])

    def fits(self, job):
        at = self.at
        return (
            job.slow == at.slow
            and (job.held or job.suspect or at.room > 0)
            and (job.keep == at.keep if job.keep else self.fresh(at.keep) > 0)
        )

    def trial(self, keep=None):
        return (keep or self.at.keep) / f"trial.{H(9, self.plan.encode() + self.known).hex()[:16]}{self.ending}"

    def next_run(self, more):
        at, last = self.at, (self.at.runs or [Run(None, not self.staged, None)])[-1]
        if len(at.runs) - at.ended >= AHEAD:
            return None
        if not last.trial and last.job and last.job.twice:
            return self.run(last.job, True)
        if self.waiting and self.fits(self.waiting[0]):
            return self.run(job := self.waiting.popleft(), bool(job.held or job.suspect))
        if (
            self.hold
            and not last.trial
            and (self.waiting or (self.closing or not at.sleeps) and (not more() or at.passed == len(at.runs)))
        ):
            return self.run(None if self.known else last.job, True)

    def run(self, job, trial):
        at = self.at
        (folder := at.folder / str(len(at.runs))).mkdir()
        (folder / "requests").write_bytes(self.requests(job.batch) if job else self.known)
        if not job and not self.trial().exists():
            self.trial().write_text(Job(None).seed)
        if not trial:
            if not job.keep and self.links:
                with open(self.served(at.keep), "a") as file:
                    file.write(".")
            job.keep, job.held, at.room = at.keep, folder, at.room - 1
        at.runs.append(Run(job, trial, folder))
        return f"{job.seed if job else self.trial().read_text()[:64]}{' trial' * trial}\n"

    def send(self, lines):
        os.write(self.at.feed, "".join(lines).encode())

    def listen(self):
        at = self.at
        with suppress(Empty):
            self.heard(line := at.lines.get(timeout=0.02))
            at.ended += line.startswith("batch ")
            at.asleep |= line.startswith("asleep")
            if line.startswith("ended "):
                at.code = int(line.split()[2])
                at.code in (*NAMED, *LONG, *SIGNALLED) or self.mark_halt(
                    f"The prover ended with code {at.code}. See {at.folder}."
                )
            if line.startswith("wrote "):
                run, at.wrote = at.runs[at.wrote], at.wrote + 1
                self.compare(run) if run.trial else self.pool.submit(self.check, run)

    def check(self, run):
        try:
            good, said = self.judge(run.folder, run.job.batch, run.job.keep)
        except Exception as why:
            good, said = None if isinstance(why, Halt) else False, repr(why)
            self.unasked = why
        good or good is None or self.mark_halt(f"{run.folder} got no yes.")
        good or print(f"{run.folder} is WITHHELD: {said}", flush=True)
        run.job.said, run.good = said, bool(good)

    def compare(self, run):
        if run.job and run.job.suspect:
            run.good = print(f"{run.folder}: the prover now takes what it refused", flush=True) or False
            return self.mark_halt(f"{run.folder} passed, which the prover had refused.")
        digest = (run.folder / "proof").read_text().strip()
        if not run.job and len(known := self.trial().read_text()) == 64:
            self.trial().write_text(known := known + digest)
        held = run.job and run.job.held / "proof"  # A dropped proof has no file.
        run.good = digest == (held.exists() and H(9, held.read_bytes()).hex() if held else known[64:])
        run.good or self.mark_halt(f"{run.folder} gave another proof.")
        print(f"{run.folder}: a trial gave {'the expected' if run.good else 'ANOTHER'} proof", flush=True)
        erase(run.folder)

    def let_out(self):
        at = self.at
        for run in takewhile(lambda run: run.good, at.runs[at.passed :]):
            at.passed += 1
            later = lambda: sum(bool(x.job) for x in at.runs[at.staged + 1 : at.passed])  # A dropped batch is no yes.
            while at.staged < at.passed and (run.trial or later() >= self.hold):
                older, at.staged = at.runs[at.staged], at.staged + 1
                if older.job and older.trial == older.job.twice:
                    self.staged.append(older.job)
            self.doubt &= not run.trial
            if run.trial or not self.patient or not self.hold:
                self.flush()
            if not run.job:
                self.tried = self.proved if run.trial else self.tried - 1

    def flush(self):
        while self.staged and not self.marked:
            self.release((job := self.staged.pop(0)).held, job.batch, job.keep, job.said)
            (job.held / "proof").unlink(missing_ok=True)  # It needs no zeros.
            job.batch = job.seed = erase(job.held)
            self.proved += 1

    def drain(self):
        """A prover that doesn't end is told to, and then killed."""
        self.at.close()
        ends = [
            (time.time() + GRACE * (i + 1), kind)
            for i, kind in enumerate([signal.SIGTERM, signal.SIGKILL] * (not self.strict))
        ]
        while self.at.code is None or None in [run.good for run in self.at.runs[: self.at.wrote]]:
            self.listen()
            if ends and time.time() > ends[0][0] and self.at.process.poll() is None:
                self.mark_halt("The prover hung.")
                self.at.hung = True
                with suppress(PermissionError):
                    os.killpg(self.at.process.pid, ends.pop(0)[1])

    def mend(self):
        """Only texts may be to blame: for long sums, or if the prover refuses a batch again on other cards. All else halts."""
        self.drain()
        at, full = self.at, self.at.code == HEAP_IS_FULL
        print(f"{at.folder}: a FAULT; the prover ended with code {at.code}", flush=True)
        stuck = at.wrote if at.code == CHECK_FAILS else at.ended  # That check ends during later batches.
        [blamed] = [
            run.job for run in at.runs[stuck : stuck + 1] if run.job and (run.job.suspect or not run.trial)
        ] or [None]
        self.untested |= not full
        if at.code in SIGNALLED:
            self.told()
        if self.unasked and not (at.code or self.marked or self.strict or any(x.trial and x.good is False for x in at.runs)):  # No check has said no.
            self.stop()
            raise self.unasked
        if self.strict or not blamed or at.code not in NAMED[1:] or False in [run.good for run in at.runs]:
            if blamed:
                blamed.crashed = at.code not in (*NAMED, *NO_TEXT, *[-signal.SIGKILL] * (not at.hung))
            self.halt(
                f"A proof got no yes, a trial failed, or the prover did (code {at.code}). See {at.folder}, of which no file may leave."
            )
        jobs = [
            *dict.fromkeys(
                run.job
                for run in at.runs[max(at.staged - 1, 0) :]
                if run.job and run.job.batch is not None and run.job not in self.staged
            )
        ]
        jobs, self.staged, self.at, checked = self.staged + jobs, [], None, {run.folder for run in at.runs if run.good}
        for run in at.runs[at.wrote :]:
            erase(run.folder)
        if blamed.suspect or full and at.slow:
            jobs.remove(blamed)
            self.lost.append((blamed.batch, "no route proves it"))
        for job in jobs:
            if job is blamed:  # These have no file yet. The heap also follows the coins, so new seeds would skew them.
                job.held, job.suspect, job.slow = None, not full, job.slow or full
            elif job.held and job.held.parent == at.folder and job.held not in checked:
                job.held = None
            job.twice = True
        self.waiting.extendleft(sorted(reversed(jobs), key=lambda job: job.suspect - job.slow))
        self.shift, self.doubt = self.shift + (not full), self.doubt or not full

    def walk(self, keep=None):
        """A copy's known batch must give one proof with the cards in two orders. A new site also tries the slow route and a renewal."""
        self.leave()
        keep or self.test()
        final, self.ending = self.trial(keep or self.first), ".new"
        erase(new := self.trial(keep or self.first))
        for slow, self.shift in [(False, self.shift + 1), (False, self.shift), (True, self.shift)][: 2 if keep else 3]:
            self.start(keep or self.first, slow)
            self.send([self.run(None, True), self.run(None, True)])
            while self.at.code is None and self.at.wrote < 2:
                self.listen()
            runs, self.untested = self.at.runs, True
            self.leave()
            if not all(run.good for run in runs):
                self.halt(f"A route failed, or gave another proof. See the last log in {self.work}.")
            self.untested = False
        self.ending = ""
        new.rename(final)
        keep or self.walk(self.copy(after=0))


if __name__ == "__main__":
    if sys.argv[1:2] not in (["vouch"], ["logged"]):
        usage(__doc__)
    {"vouch": vouch, "logged": logged}[sys.argv[1]](*sys.argv[2:])
