# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A site whose batches leave only with those of its judge (spec/ENDS.md, section 11). The judge has a site of its own, to which SITE/private/judge links.

Place j of a batch has place j of the judge's batches, so the pairs and their number don't follow the load. The two provers take turns, and neither sleeps.
"""

import fcntl
import json
import os
import shutil
import sys
from pathlib import Path

import erase
from faults import STOPPED, Halt
from run.ask import lines
from run.board import joined, noted
from run.rooms import Room
from run.setup import links_of
from run.shift import Site


class Judge(Site):
    hours, text, logs, serves = 24, None, False, None

    def __init__(self, site, start, release=None, mark=None, **named):
        try:
            self.alone_here = os.open(site / "private/keep", os.O_RDONLY)
            fcntl.flock(self.alone_here, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except (BlockingIOError, FileNotFoundError):
            sys.exit(f"The judge's site {site} is missing, or another call uses it.")
        (work := site / f"private/turn.{os.urandom(4).hex()}").mkdir(mode=0o700)
        mark = Path(json.loads((site / "private/site.json").read_text()).get("mark", mark))
        self.begins = start
        super().__init__(site, work, Room("", site).words, release, mark, **named)

    def watched(self):
        """Also all sites that it has served."""
        old = {*map(Path, filter(None, path.read_text().splitlines()))} if (path := self.private / "serves").exists() else set()
        if self.serves and self.serves not in old:
            joined(old, self.halt), noted(path, self.serves)
        return super().watched() + [(self.private, x) for x in old]

    def attend(self, filler):
        """Empty places have this text."""
        self.text = filler
        self.enter(self.room)

    def enter(self, room):
        super().enter(room)
        self.filler = room.shape.judged(self.text, self.begins) if self.text else self.filler

    def dealt(self, batch):
        """The judge's batches, and for each number its place, if the judge takes the text."""
        n, asked = self.room.shape.slots, [self.room.shape.judged(r, self.begins) for r in batch]
        places = [(r or self.filler) | {"number": j % n} for j, r in enumerate(asked + [None] * (-len(asked) % n))]
        return [places[j : j + n] for j in range(0, len(places), n)], {
            r["number"]: divmod(j, n) for j, (r, x) in enumerate(zip(batch, asked)) if x
        }

    def verified(self, *words):
        *_, self.told = said = super().verified(*words)
        return said

    def stop(self):
        super().stop()
        erase.later(self.private, self.hours, self.work)


def cleared(site, start, texts, **named):
    """Those that the judge clears, by a batch that never leaves."""
    try:
        (judge := Judge(site, start, hold=0, strict=True, **named)).release = lambda *_: None
        [batch], places = judge.dealt([r | {"number": i} for i, r in enumerate(texts)])
        judge.prove([batch])
    except Halt as why:
        sys.exit(str(why))
    judge.stop()
    os.close(judge.alone_here)
    return [texts[i] for i in places if f"request {i}: bits 0\n" in judge.told]


class Judged(Site):
    def __init__(self, site, work, *more, **named):
        self.other = None
        super().__init__(site, work, *more, **named)
        try:
            self.other = Judge((self.private / "judge").resolve(), self.room.shape.start, self.join, more[-1], **named | {"log": self.log})
        except Halt as why:
            self.halt(str(why))
        self.other.halted = lambda: self.mark_halt(f"The judge has halted, and {self.other.private}/HALTED says why.")
        self.held, self.other.serves = [], self.private.resolve()
        [self.name] = json.loads((self.private / "kit/facts").read_text())["judges"]
        (work / "start.held").mkdir()

    def start(self, keep=None, *more):
        return keep and super().start(keep, *more)

    def release(self, folder, *more):
        self.held.append((folder.rename(self.work / "start.held" / more[-1][1]), *more))

    def join(self, folder, batch, keep, name):
        home, k, done = self.asked[id(batch)]
        files = {f"joined/{self.name}/{k}/proof": folder / "proof"} | {
            f"joined/{self.name}/keep/{path.name}": path for path in links_of(keep)
        }
        for file, source in files.items():
            (home / file).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, home / file)
        done[k] = (
            name,
            keep,
            {
                r["number"]: {key: r[key] for key in ("number", "score", "receipt", "bits", "opening")} | {"at": k}
                for r in lines(folder / "receipts")
            },
        )

    def prove(self, batches):
        super().prove(batches)
        self.other.attend(self.filler)
        held, self.held = [(*x, *self.other.dealt(x[1]), {}) for x in self.held], []
        self.asked = {id(own): (folder, k, done) for folder, *_, dealt, _, done in held for k, own in enumerate(dealt)}
        erase.due(self.other.private)
        try:
            self.other.prove([own for *_, dealt, _, _ in held for own in dealt])
            self.other.prove(
                [own for *_, dealt, _, done in held for own in dealt * (len({x[1] for x in done.values()}) > 1)]
            )  # A batch names one copy of its judge.
        except Halt:
            blamed = {self.asked[id(own)][0] for own, why in self.other.lost if why != STOPPED}
            self.lost += [(batch, "its judge halted on it") for folder, batch, *_ in held if folder in blamed]
            raise
        self.other.settle()
        for folder, batch, keep, said, dealt, places, done in held:
            if len(done) == len(dealt) and len({x[1] for x in done.values()}) == 1:
                (folder / f"joined/{self.name}/batches").write_text(
                    "".join(f"batch {done[k][0]}\n" for k in sorted(done))
                )
                (folder / f"joined/{self.name}/pairs").write_text(
                    json.dumps([*map(places.get, range(self.room.shape.slots * self.room.shape.spans))])
                )
                own = [
                    r | {"judge": done[at[0]][2][at[1]]} if (at := places.get(r["number"])) else r
                    for r in lines(folder / "receipts")
                ]
                (folder / "receipts").write_bytes(self.other.requests(own))
                noted(self.other.private / "released", said[1])  # So the log also shows a judge's site that was put back.
                super().release(folder, batch, keep, said)
            else:
                self.lost.append((batch, "its judge has no proof"))
            erase.erase(folder)

    def stop(self):
        super().stop()
        self.other and self.other.stop()
