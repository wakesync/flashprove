# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A site's prover and the checks ahead of a release (faults.py)."""

import json
import os
import re
import sys
import time
from contextlib import suppress
from itertools import cycle, groupby, islice
from pathlib import Path
from queue import Queue

from record import STACKS
from faults import Halt, ROOT, STATE, Shift, asked, pad
from functions.ends import revealed
from functions.ends.shape import EVERY
from own import sheltered
from proved import door
from run.ask import add, lines
from run.board import lay, noted, unlogged
from run.keeps import opens
from run.rooms import Room
from run.setup import FIRST, UNFIT, USUAL as FIFTH, booked, counts, drawn, head, maker, origin, proving
from run.text import Chat

MOST = 256  # renewals of a site that is told to go on
USUAL = "--check --defer --pin --padding skip --searchers 8"
READ = "number prompt reply seed temperature score receipt bits opening".split()  # all that a proof is checked with


class Spent(Halt):
    """No fault."""


def over_quota():
    """CPUs that a container sees and may not fill. Past its quota the prover's threads are stopped too."""
    quota, period = path.read_text().split() if (path := Path("/sys/fs/cgroup/cpu.max")).exists() else ("max", 1)
    return 0 if quota == "max" else max(os.cpu_count() - int(quota) // int(period), 0)


def known(room):
    """A full batch of this tree's texts, for trials."""
    if not (path := room.first / "known").exists():
        chat, shape = Chat(room.site / "text"), room.shape
        chat.most = room.most - shape.judge
        words = cycle(chat.encode(" ".join(path.read_text() for path in sorted(ROOT.glob("run/texts/*")))))
        texts = room.read(
            [
                {
                    "prompt": [chat.start, *islice(words, chat.most // 2)],
                    "reply": [*islice(words, chat.most // 2 - 1)],
                    "seed": f"{i + 1:064x}",
                    "temperature": i % 2 * min(256, shape.hottest),
                    "stops": chat.stops,
                }
                for i in range(shape.slots)
            ]
        )
        add(path, room.laid(texts) if shape.ahead else shape.take(texts)[0])
    return path.read_bytes()


class Site(Shift):
    """release(folder, batch, keep, name) takes a proof's files out of the folder, which is then erased."""

    goes_on, logs = False, True
    cwd, prover, links = ROOT, [ROOT / "build/prove"], {stack: link for stack, (_, link) in STACKS.items()}

    def __init__(self, site, work, words, release=None, mark=STATE, turn=(), cpus=8, log=None, committed=None, room=None, **more):
        private, self.public, self.hand_out, self.turn, self.cpus, self.log = (
            site / "private",
            site / "public",
            release,
            turn,
            cpus,
            log or (path := site / "private/logs").exists() and Path(path.read_text()),
        )
        self.committed = committed
        if not self.log and (private / "done/logs").exists():
            raise Halt(f"{private}/logs is gone. Put the name of the site's log back there.")
        self.log or print("This site has no log (run/setup.py --log).", flush=True)
        self.site, self.weights = json.loads((private / "site.json").read_text()), private / "weights"
        self.plain = self.site["plain"]
        if origin(private) != private.resolve() and (path := origin(private) / "HALTED").exists():
            raise Halt(f"{path} is there, and this site shares PRF keys with that. Mend the cause, and remove that file.")
        self.enter(room := room or Room("", site))
        self.ids = {stack: (private / f"keep/public/{stack}.id").read_bytes().hex() for stack in STACKS}
        self.everything, self.seated, self.seats, self.spare = os.sched_getaffinity(0), set(), Queue(), None
        super().__init__(
            private,
            work,
            private / "keep",
            room.path,
            words * (not self.plain),
            mark,
            **{"patient": True, "abreast": 64, "hold": 2 * (not self.plain)} | more,
        )  # Trials are for cards.

    def mark_halt(self, why):
        super().mark_halt(why)
        with suppress(OSError, SystemExit), open(origin(self.private) / "HALTED", "x") as file:
            print(f"{self.private}/HALTED says why.", file=file)

    def usable(self, t=None):
        """Beside a twin, Lean counts fewer batches a copy."""
        ties = [opens(self.private / f"programs/0/{x.stem}.jsonl")[2] for x in self.private.glob("apart/*.proof")]
        own = t or self.t
        left = lambda t: pad(self.tails) + own * ((self.tails - pad(self.tails)) // max(t, own) - 3)
        told = re.findall(r"^  (?:commitment = .*, proofs|linked) = (\d+)", par.read_text() if (par := self.private / "kit/par").exists() else "", re.M)
        most = [pad(self.tails) + 2 + own * int(n) for n in told]  # of the protocol parameters
        return min([self.tails, *map(left, ties * (not self.site["toy"])), *most])

    def share(self):
        """Each site has a fixed share, in which failed tries count. Returns how many copies are left behind the next."""
        near = lambda *names: any(os.path.lexists(self.private / x) for x in names)
        made = [int(x.suffix[1:]) for x in self.private.glob("keep.*") if x.suffix[1:].isdigit()]
        tried = max(path.stat().st_size if (path := counts(self.private) / "tried").exists() else 0, *made, 0)
        each = self.tails // min([self.t, *(int(x.read_text()) for x in path.parent.glob("least"))]) + 3
        with booked(origin(self.private)) as (found, _):
            most = found.get(drawn(self.private), 0)
        if self.room.shape.judge or near("judge"):
            most = min(most, FIFTH)
        if tried >= max(MOST * self.goes_on, proved := min(1022, (most - FIRST) // each)):
            raise Spent(
                f"This site has had its {tried} links. It takes a new site, --beside this one or under new PRF keys"
                + ", or service.py --go-on, past its share, where hiding is argued. Only that proves the open lines."
                * (tried < MOST)
            )
        return proved - tried - 1

    def renew(self, keep):
        if (left := self.share()) < 4:
            print(f"{left} links are left." if left >= 0 else "Past its share, hiding is argued.", flush=True)
        if left < 0:  # Less is left for sites to come.
            with booked(origin(self.private)) as (found, book):
                book("past", found.get("past", 0) + self.tails // self.t + 3)
        with open(counts(self.private) / "tried", "ab", 0) as file:
            file.write(b".")
            os.fsync(file)
        super().renew(keep)

    def served(self, keep):
        return maker(keep) / "served"

    def spent(self, keep):
        """A copy that another site made loses its files there too."""
        return [*{maker(keep)} - {keep}, *super().spent(keep)]

    def enter(self, room):
        self.room, self.known, self.filler = room, known(room), lines(room.first / "filler")[0]
        self.fv = not room.shape.judge and door.held(room.site, room.verifier(room.program)[1], room.ahead)
        self.fv or print(f"The clients' verifier ISN'T ASKED on {room.ahead}{room.program}, only the unproved tool: a judge, or no programs.", flush=True)
        self.files = "requests", "receipts", "openings", *["layout"] * (room.shape.spans > 1)

    def command(self, name, proof, keep):
        prover, *words = proving(self.private, self.room.path if name == "proof" else name, proof, keep, self.mark)
        return [sys.executable, ROOT / "cpu/batches.py", *words] if self.plain and name == "proof" else [prover, *words]

    def requests(self, batch):
        return "".join(json.dumps(r) + "\n" for r in self.room.laid(batch)).encode()

    def heard(self, line):
        if line.startswith("spare CPUs: "):
            self.spare = self.everything & {*map(int, line.split()[-1].split(","))}
        if line.startswith("wrote "):
            self.seated or self.seat(self.spare or self.everything, idle=2)
            self.waiting or self.at.ended < len(self.at.runs) or self.seat(self.everything)

    def pinned(self):
        """The prover ends by itself if this crawls."""
        while (
            self.at
            and self.at.sleeps
            and not self.at.wrote
            and self.at.process.poll() is None
            and "ready in" not in (self.at.folder / "log").read_text()
        ):
            time.sleep(0.5)
        if self.at and not self.at.runs and self.at.process.poll() is not None:
            self.leave()

    def ready(self):
        """A prover may load while vLLM writes."""

    def walk(self, keep=None):
        """The plain prover has one route."""
        self.plain or super().walk(keep)

    def logged(self):
        self.log and sheltered(self.log, stop=self.halt)
        if (left := unlogged(self.private, self.log, self.logs) if self.log else ()) is None:
            self.halt(f"{self.log} {UNFIT}")
        [noted(self.log, x) for x in left]

    def watched(self):
        """Further sites whose logs count, each behind the folder that must have their names. Counts go by the PRF keys."""
        listed = origin(self.private) / "keep/master/plans"
        sites = {Path(json.loads(x)[0]) for x in (listed.open() if listed.exists() else ())} - {self.private.resolve()}
        return [(x, x) for x in sites]

    def all_logged(self):
        self.logged()
        for private, site in self.watched():
            if self.log and not site.exists():
                self.halt(f"{site} is gone, which shares PRF keys or this judge. If you have ended that site, make this folder, empty.")
            if (path := site / "logs").exists() and unlogged(private, log := Path(path.read_text()), False) is None:
                self.halt(f"{log}, the log of a site on these PRF keys or this judge, {UNFIT}")

    def prove(self, *batches):
        self.all_logged()
        self.seated, self.seats = set(), Queue()
        super().prove(*batches)

    def seat(self, cpus, idle=0):
        """Deals these CPUs, less those over the quota, out to the checks, by the caches that they share. What is left of several caches makes further seats."""
        cache, left = lambda cpu: Path(f"/sys/devices/system/cpu/cpu{cpu}/cache/index3/shared_cpu_list").read_text(), []
        groups = [[*near] for _, near in groupby(sorted(cpus - self.seated, key=lambda cpu: (cache(cpu), cpu)), cache)]
        for near in *groups, left:
            while (
                len(near) >= self.cpus
                and len(self.seated) + self.cpus <= len(cpus) - over_quota() - idle
                or near is left
                and near
                and not self.seated
            ):
                self.seats.put(",".join(map(str, near[: self.cpus])))
                self.seated.update(near[: self.cpus])
                del near[: self.cpus]
            left += near * (near is not left)

    def verified(self, cpus, name, proof, *more):
        toy = self.site["toy"]
        done = asked(["taskset", "-c", cpus, "nice", "-n19", *self.room.verifier(name), proof, *more, *["--toy"] * toy])
        last, told = ["no word", *done.stdout.splitlines()][-1], re.findall(
            r"^(weights|safeguard) (\w+) ", done.stdout, re.M
        )
        return (
            not done.returncode
            and last.startswith("YES" + ":" * (not toy))
            and told
            and all(self.ids[stack] == ID for stack, ID in told),
            last,
            done.stdout,
        )

    def linked(self, name, proof, keep):
        return self.verified(",".join(map(str, self.everything)), name, proof)[0]

    def objection(self, cpus, folder, keep, requests):
        """The clients' verifier takes their requests. Gives its no."""
        words = [*self.fv, f"batch={folder}/proof", *[f"packed={folder}/layout"] * ("layout" in self.files)]
        for g, stack in zip(("", "g"), STACKS):
            words += f"{g}weights={self.public}/keep/{stack}.proof", f"{g}names={keep}/public/{stack}.names"
            words += f"{g}id={self.ids[stack]}", *(f"{g}linked={x}" for x in keep.glob(f"public/{stack}.link"))
        add(both := folder / "told", [{key: r[key] for key in READ} for r in requests])
        done = asked(["taskset", "-c", cpus, "nice", "-n19", *words, f"receipts={both}", f"requests={both}"])
        last = ["no word", *done.stdout.splitlines()][-1]
        if done.returncode in (0, 2, 4, 5) and last.startswith("YES: "):
            return ""
        if done.returncode != 1:
            raise Halt(f"The clients' verifier gives no verdict, so no proof leaves: {last}")
        return f"fv says {last}"

    def judge(self, folder, batch, keep):
        files = [word for kind in self.files[2:] for word in (f"--{kind}", folder / kind)]
        for stack in STACKS:
            files += "--head", f"{stack}={head(keep, stack, self.public / 'keep')}", "--names", f"{stack}={keep}/public/{stack}.names"
        receipts, places = {r["number"]: r for r in lines(folder / "receipts")}, {r["number"]: r for r in batch}
        shape = self.room.shape
        listed = [r for r in receipts.values() if not (shape.narrow() and shape.lists(r, EVERY)) or shape.lists(r)]  # The others never leave.
        add(folder / "own", [places.get(r["number"]) for r in listed])
        add(folder / "listed", listed)
        files += ["--receipts", folder / "listed", "--requests", folder / "own"] * (bool(listed and not self.fv) or not receipts)
        cpus = (seats := self.seats).get()
        try:
            accepted, said, told = self.verified(cpus, self.room.program, folder / "proof", *files)
            if accepted and self.fv and listed and receipts.keys() == places.keys():
                own = revealed.told(listed, (folder / "openings").read_text(), told)
                if refused := self.objection(cpus, folder, keep, [r | places[r["number"]] for r in own]):
                    return False, refused
        finally:
            seats.put(cpus)
        if receipts.keys() != places.keys() or any(
            f"request {r['number']}: bits 0\n" not in told for r in batch if self.filler.items() <= r.items()
        ):
            return False, f"{said}, but a receipt is missing, or a filler isn't cleared"
        if accepted:  # What the clients get.
            own = revealed.told(listed, (folder / "openings").read_text(), told)
            (folder / "receipts").write_text("".join(json.dumps(r) + "\n" for r in own))
            self.committed and (folder / "committed").write_text(revealed.every((folder / "openings").read_text(), told))
        return accepted, [said, *re.findall("^batch (\\w+)$", told, re.M)]

    def release(self, folder, batch, keep, said):
        self.logged()
        [noted(path, said[1]) for path in (self.private / "released", *[self.log] * bool(self.log and self.logs))]
        if self.committed:  # Dates would tell when it was proved.
            lay(path := self.committed / said[1], (folder / "committed").read_bytes())
            [os.utime(x, (0, 0)) for x in (path, self.committed)]
        self.hand_out(folder, batch, keep, said[1])
        print(f"{folder} is released: {said[0]}", flush=True)
