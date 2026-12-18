# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What length keys add to faults.py.

With PROVE_NO_CACHE set (--no-cache), run/cache.py isn't called.
"""

import json
import os
import shutil
import sys
import time
from contextlib import contextmanager, nullcontext
from functools import cache
from pathlib import Path

from erase import erase
from faults import ANY, DROPPED, NO_ROOM, ROW_REFUSED, TAILS_ARE_USED, Halt, homes, secret
from plan.named import plan_of

PATIENCE = 20  # starts in a row that end for want of room or tails


@cache
def opens(program):
    """Its plan, the safeguard's frame and the caps of its counts, and what a batch spends."""
    with open(program) as file:
        header = json.loads(next(file))
        lines = secret(text for text in file if text.startswith('{"op":"open"'))
    return (
        header.get("plan") or plan_of(program),
        (header.get("safeguard"), *sorted({(x["stack"], x["tails"]) for x in lines})),
        max((x["t"] for x in lines), default=1),
    )


def words(parser):
    """It goes by the environment to all programs that this one starts."""
    parser.add_argument("--no-cache", action="store_true")
    if "--no-cache" in sys.argv:
        os.environ["PROVE_NO_CACHE"] = "1"


class Drops:
    """Goes ahead of a faults.Shift. If self.refused is a list, it gets the batches with a refused row, and what the prover said."""

    refused = None

    def heard(self, line):
        super().heard(line)
        if line.startswith("dropped "):
            run, self.at.wrote = self.at.runs[self.at.wrote], self.at.wrote + 1
            run.good = self.refused is not None and not run.trial
            run.good and run.job and self.pull(run, line)

    def pull(self, run, said=""):
        """A refused batch gives no proof, and its trial, if it has one, is void."""
        job = run.job
        self.refused.append((job.batch, said))
        erase(run.folder)
        for other in self.at.runs:
            if other.job is job:
                other.job, other.trial = None, False

    def check(self, run):
        if run.job:
            return super().check(run)
        self.mark_halt(f"{run.folder} passed, which the prover had refused.")
        run.good = False

    def drain(self):
        super().drain()
        self.at.code *= self.at.code != DROPPED


class Kept(Drops):
    """self.paths are all programs that spend its key. Refused batches are listed where a total program stands behind."""

    paths, route, spared = (), "", (0, 0)

    def read(self, program):
        """All programs count their batches together, at the price of the dearest."""
        found = [*map(opens, (program, *self.paths))]
        if len({counts for _, counts, _ in found}) > 1:
            raise Halt(
                "The keys' programs differ in the safeguards' commit key, so one copy can't serve them."
            )
        self.cards = json.loads(next(open(program))).get("cards", 1)
        self.plan, self.tails, self.t = (
            found[0][0],
            min((tails for _, tails in found[0][1][1:]), default=ANY),
            max(t for *_, t in found),
        )

    def renew(self, keep):
        self.share()
        need = max(
            sum(path.stat().st_size for x in homes(folder) for path in x.glob("*.tree.*") if path.exists())
            for folder in keep.parent.glob(f"{self.first.name}*/")
        )
        if shutil.disk_usage(keep.parent).free < (
            need := max(need, sum(y.stat().st_size for x in homes(self.first) for y in x.glob("master/*.tree.*")))
        ):
            self.halt(f"A new copy needs {need / 1e9:.0f} GB in {keep.parent}, and the disk lacks them.")
        with self.whole():
            super().renew(keep)

    @contextmanager
    def whole(self):
        """For programs that weren't fitted beside a sleeping vLLM."""
        self.leave()
        self.clear()
        beside = os.environ.pop("PROVE_BESIDE", None)
        try:
            yield
        finally:
            beside and os.environ.update(PROVE_BESIDE=beside)

    def share(self):
        return super().share() if hasattr(super(), "share") else None

    def clear(self, for_good=False):
        """The service ends vLLM."""

    def crowded(self):
        self.clear(for_good=True)
        time.sleep(30)

    def start(self, keep=None, slow=False, *more):
        self.route = ".slow" * slow
        try:
            with self.whole() if slow else nullcontext():
                return super().start(keep, slow, *more)
        finally:
            self.route = ""

    def walk(self, keep=None):
        """A walk starts when the machine has room for each of its routes, since a start without it would halt the site."""
        self.leave()
        for self.route in ["", ".slow"][: 1 if keep else 2]:
            command = self.command("proof", self.work / "asked", keep or self.first)
            for _ in range(PATIENCE * ("--fit" in command and not self.strict)):
                if self.alone([*command, "--ask"]) != NO_ROOM:
                    break
                print(f"{self.work}: the machine lacks room for a walk, and asks again in 30 seconds", flush=True)
                self.crowded()
        self.route = ""
        super().walk(keep)

    def command(self, *words):
        """The slow route has a fit of its own."""
        command = super().command(*words)
        if "--fit" in command and "pin" in json.loads(Path(command[command.index("--fit") + 1]).read_text())["words"]:
            command.append("--pin")  # which calls run/cache.py
        self.weights = "" if os.environ.get("PROVE_NO_CACHE") else self.weights
        return [f"{x}{self.route}" if before == "--fit" else x for before, x in zip(["", *command], command)]

    def explain(self, at):
        at.code in (NO_ROOM, TAILS_ARE_USED) and not (self.strict or self.marked) or super().explain(at)

    def mend(self):
        """A machine without room, tails that another room has used or a refused row blame no card."""
        self.drain()
        at = self.at
        stuck = [
            run
            for run in at.runs[at.ended : at.ended + 1]
            if at.code == ROW_REFUSED and self.refused is not None and not run.trial
        ]
        if (
            not stuck
            and (self.strict or at.code not in (NO_ROOM, TAILS_ARE_USED))
            or any(run.good is False for run in at.runs)
        ):
            return super().mend()
        [*map(self.pull, stuck)]
        self.at, self.spared = None, (self.proved, 1 + self.spared[1] * (self.spared[0] == self.proved))
        print(f"{at.folder}: the prover ended with code {at.code}, and starts again", flush=True)
        for job in (*self.staged, *(run.job for run in at.runs[at.staged : at.wrote] if run.job)):
            job.twice = True
        for run in at.runs[at.wrote :]:
            erase(run.folder)
            if run.job and not run.trial:
                run.job.held = None  # It keeps its seed, as in faults.py.
        jobs, self.staged = [*self.staged, *(run.job for run in at.runs[at.staged :] if run.job)], []
        self.waiting.extendleft(reversed([*dict.fromkeys(jobs)]))
        if self.spared[1] >= PATIENCE:
            self.halt(f"The prover can't start. See {at.folder / 'log'}.")
        at.code == NO_ROOM and self.crowded()
