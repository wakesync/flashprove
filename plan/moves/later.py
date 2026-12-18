# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Searches whose result the replay doesn't wait for. Forked processes run them in batches, while cores and memory are free."""

import os
import pickle
from contextlib import suppress
from functools import partial
from itertools import accumulate, islice, pairwise
from math import inf
from tempfile import TemporaryFile
from time import monotonic

import numpy as np

from plan.moves.algebra import STOOD, Cell, Ragged, Work, nothing, pairs_of_steps, pattern_of
from plan.moves.syntax import (
    EXACT,
    FIELD,
    GIVEN,
    LEAVES,
    NUMBER,
    NUMBERS,
    SWEEP,
    TERM,
    THINGS,
    WORDS,
    Aff,
    Claim,
    Factor,
    Label,
    Leaf,
    Packed,
    Ring,
    Variable,
    factor,
    in_field,
    number,
    numbered,
)
from plan.progress import forked, spare

PAUSE = 2  # seconds between forks, at least


class Later:
    """Like kind(terms, by, expand).finish(adding), but .used and .steps are empty until wait().
    With 'places', the terms lie there among others, and give way to the new ones. A goal that may serve itself doesn't wait.
    """

    on, where, queue, running, due, goal = False, "", [], {}, 0, None

    def __init__(self, kind, terms, by=(), adding=(), expand=0, places=None, new=(), goal=None):
        by, adding = list(map(pattern_of, by)), copied(adding)
        self.task = kind, terms, by, adding, expand, places, new, kind.standing, FIELD[-1], self.where
        self.used, self.steps = {}, [Packed()] * bool(terms or adding or new)
        if not self.on or goal in STOOD or {number(x[0]) for x in by + adding} & {NUMBERS.get(goal)}:
            return self.run()
        self.goal = goal
        self.queue.append(self)
        if monotonic() > Later.due:
            hand_out()

    def run(self):
        kind, terms, by, adding, expand, places, new, standing, field, where = self.task
        with in_field(field):
            work = kind(terms, by, expand)
            work.standing = standing
            if places is not None:
                work.todo, work.cells = work.cells, [None] * (max(places, default=-1) + 1)
                for i, cell in zip(places, work.todo):
                    work.cells[i] = cell
                work.todo += [work.use(nothing(), t)[1] for t in new]
            try:
                work.finish(adding, places is not None)
            except Exception as error:
                error.add_note(where)
                raise
        assert self.goal not in work.used
        for cell in filter(None, work.cells):
            cell.term = None
        for packed in self.steps:
            packed.fill(pairs_of_steps(work.steps))
        self.used.update(work.used)
        del self.task


class Guess(Later):
    """A search that will most likely be asked for, and may fail. It changes nothing until then."""

    offered = {}

    def __init__(self, claim, by, adding, expand):
        self.by, self.adding = [x if hasattr(x, "let") else pattern_of(x) for x in by], copied(adding)
        self.task, self.used, self.steps, self.standing = (claim, adding, expand), {}, [Packed()], Work.standing
        for x in (x for x in (*self.by, *adding) if type(x) is tuple):
            number(x[0])

    def run(self):
        (claim, adding, expand), steps = self.task, ()
        with in_field(claim.field), suppress(Exception):
            self.used, steps = (work := either(claim, self.by, adding, expand)).used, pairs_of_steps(work.steps)
        self.steps[0].fill(steps)

    def serves(self, by, adding):
        if "task" in vars(self) or self.steps[0].first == self.steps[0].end or self.standing is not Work.standing:
            return False
        if [*map(pattern_of, by)] == [*map(pattern_of, self.by)] and copied(adding) == self.adding:
            GIVEN.update((x, self.offered[x]) for x in self.used if x in self.offered and x not in GIVEN)
            return self


def copied(adding):
    return [(*x[:2], *map(dict, x[2:3]), *x[3:]) for x in adding]


def either(claim, by, adding, expand):
    try:
        return Work(claim.terms, by, expand).finish(adding)
    except ValueError:
        return Ragged(claim.terms, by, expand).finish(adding)


def share_out(jobs, ways):
    """Returns the number of processes."""
    for child in [*Later.running]:
        take(child, os.WNOHANG)
    ways, began = min(ways, -(-len(jobs) // 8), spare(1 / 8) - len(Later.running)), monotonic()
    for some in (jobs[i::ways] for i in range(ways)):
        file = TemporaryFile()
        Later.running[forked(partial(work_off, some, file))] = some, file
    Later.pause = max(PAUSE, 30 * (monotonic() - began))
    return ways


def hand_out(ways=1):
    jobs, Later.queue = Later.queue, []
    for job in jobs * (share_out(jobs, ways) < 1):
        job.run()
    Later.due = monotonic() + Later.pause


def wait(kind=Later):
    Later.queue and hand_out(16)
    for child in [child for child, (jobs, _) in Later.running.items() if type(jobs[0]) is kind]:
        take(child)


def work_off(jobs, file):
    """What this process numbers goes back as values."""
    SWEEP[0], first, had, names = inf, len(THINGS), len(GIVEN), len(LEAVES) + len(WORDS)
    del Cell.__setattr__  # No search looks for cells by their terms.
    for job in jobs:
        job.run()
    assert len(LEAVES) + len(WORDS) == names and Label not in map(type, THINGS[first:])
    packs = [x for job in jobs for x in job.steps]
    used = np.array([number(x) << 3 for job in jobs for x in job.used], np.uint32)
    codes = np.frombuffer(b"".join([*(x.codes for x in packs), used.tobytes()]), np.uint32)
    at = np.flatnonzero((codes >= first << 3) & (codes & 7 != NUMBER) & (codes & 7 != TERM))
    new, which = np.unique(codes[at] >> 3, return_inverse=True)
    found = (
        codes,
        at,
        which,
        [THINGS[n] for n in new],
        [*islice(GIVEN.items(), had, None)],
        np.array([x.serial for pack in packs for x in pack.leaves], int),
        *(np.array([*map(len, xs)], int) for xs in ([x.codes for x in packs], [x.leaves for x in packs])),
        np.array([len(job.used) for job in jobs]),
    )
    Sender(file, 5).dump(found)
    file.flush()


def take(child, how=0):
    ended, failed = os.waitpid(child, how)
    if not ended:
        return
    jobs, file = Later.running.pop(child)
    with file:
        if failed:
            return [job.run() for job in jobs if type(job) is Later]
        file.seek(0)
        codes, at, which, new, given, leaves, *sizes = pickle.load(file)
    codes = codes.copy()
    codes[at] = np.array([*map(number, new)], np.uint32)[which] << 3 | codes[at] & 7
    for claim, reason in given:
        getattr(jobs[0], "offered", GIVEN).setdefault(claim, reason)
    of_codes, of_leaves, of_used = (pairwise(accumulate(x.tolist(), initial=0)) for x in sizes)
    leaves = [*map(LEAVES.__getitem__, leaves.tolist())]
    used = [*map(THINGS.__getitem__, (codes[sizes[0].sum() :] >> 3).tolist())]
    for pack, (a, b), (c, d) in zip((x for job in jobs for x in job.steps), of_codes, of_leaves):
        pack.codes, pack.first, pack.end, pack.leaves = codes, a, b, tuple(leaves[c:d])
    for job, (a, b) in zip(jobs, of_used):
        job.used.update(dict.fromkeys(used[a:b]))
        del job.task


class Sender(pickle.Pickler):
    def reducer_override(self, x):
        if isinstance(x, Leaf):
            return again, ("leaf", x.serial)
        if (kind := type(x)) in (Label, Ring):
            return again, ("thing", x.number)
        if kind is Variable:
            return again, ("variable", x.top, x.name)
        if kind is Claim:
            return again, ("claim", x.terms, x.pending, x.field)
        return (Aff, tuple(x)) if kind is Aff else (factor, (x.head, x.args)) if kind is Factor else NotImplemented


def again(kind, x, *more):
    if kind == "claim":
        with in_field(EXACT if more[1] == EXACT else more[1]):
            return Claim(x, more[0])
    return numbered(x, *more) if more else (LEAVES if kind == "leaf" else THINGS)[x]
