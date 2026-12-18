# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Writes many lines with several processes. They go through the shares twice: to list what these name, and, given the numbers, to write."""

import os
import pickle
import sys
from concurrent.futures import ThreadPoolExecutor
from itertools import islice
from math import inf
from numbers import Integral
from shutil import copyfileobj
from tempfile import TemporaryFile
from time import sleep

import numpy as np

from plan.moves.syntax import LEAVES, Aff, Claim, Factor, Gap, Label, Term, digest, marks
from plan.progress import forked, spare, told

FEW, EACH = 5000, 8  # lines that one process writes alone; shares for each


def write_lines(writer, lines, what):
    """The writer can go on at once with another file. Returns a function that waits for this one."""

    def name(share, file):
        had = [*map(dict.__len__, piles := [*old.values(), ids, seen])]
        for x in share:
            writer.words = []
            writer.put(x)
        *keys, leaves, words = ([*islice(pile, n, None)] for pile, n in zip(piles, had))
        pickle.dump(([*map(halves, old, keys)], [x.serial for x in leaves], words), file, 5)

    def write(share, *numbered):
        for kind, (first, keys, numbers) in zip(old, numbered):
            if kind in (Factor, Term):
                writer.numbers[kind], keys = old[kind], keys[before := numbers < first].tolist()
                keys = [high << 64 | low if kind is Term else high for low, high in keys]
                old[kind].update(zip(keys, numbers[before].tolist()))
            pile = writer.numbers[kind]
            pile.below, pile.earlier = first, first - dict.__len__(pile)
        with open(numbered[-1].fileno(), "w", closefd=False) as writer.file:
            for x in share:
                writer.line(x)

    def gather(parts, file):
        for _, part in zip(told(what, shares), parts, strict=True):
            copyfileobj(part, file, 2**26)

    if (ways := spare(1 / 30)) < 3 or len(lines) < FEW:
        for x in told(what, lines):
            writer.line(x)
        return lambda: None
    writer.file.flush()
    old, ids, seen, folder = dict(writer.numbers), writer.ids, writer.words_seen, os.path.dirname(writer.file.name)
    shares = [lines[len(lines) * i // (n := ways * EACH) : len(lines) * (i + 1) // n] for i in range(ways * EACH)]
    keys, leaves, words = zip(*map(pickle.load, abreast(name, [*zip(shares)], ways, folder)))
    for n in (n for own in leaves for n in own):
        ids.setdefault(LEAVES[n], writer.skipped + len(ids))
    for n in (n for own in words for n in own):
        seen.setdefault(n, len(seen))
    jobs = [*zip(shares, *(merged(writer, *x) for x in zip(old, zip(*keys))))]
    return ThreadPoolExecutor().submit(gather, abreast(write, jobs, ways, folder), writer.file.buffer).result


def abreast(work, jobs, ways, folder):
    """work(*job, file) runs in a process of its own, which soon gives its memory back. Returns the files in turn, each once it is whole."""

    def in_turn(far, own):
        for *job, file in own:
            for pause in range(0, 100, 20):  # It may have been ended for want of memory.
                sleep(pause)
                file.seek(0)
                file.truncate()
                if not os.waitpid(forked(lambda: work(*job, file) or file.flush()), 0)[1]:
                    break
            else:
                break
            os.write(far, b".")

    def whole():
        for i, (*_, file) in enumerate(jobs):
            if not os.read(helpers[i % ways][0], 1):
                sys.exit("A process that writes the schedule broke off, most likely for want of memory.")
            with file:
                file.seek(0)
                yield file
                file.truncate(0)
        for near, child in helpers:
            os.close(near)
            os.waitpid(child, 0)

    jobs, helpers = [(*job, TemporaryFile(dir=folder or None)) for job in jobs], []
    for k in range(ways):
        near, far = os.pipe()
        helpers.append((near, forked(lambda: os.close(near) or in_turn(far, jobs[k::ways]), 0)))
        os.close(far)
    return whole()


def mark(kind, x):
    """A number of 128 bits that is the same in all processes."""
    return x if kind is Term else x << 64 if kind is Factor else spelled(x)


def spelled(x):
    if isinstance(x, Claim):
        return digest(x.field, spelled(x.pending), *map(spelled, x.terms))
    if isinstance(x, Term):
        coef, bound, fs = marks(x)
        return digest(coef, *bound, -1, *fs)
    if isinstance(x, tuple) and type(x) is not Aff:
        return digest(*map(spelled, x))
    return x.number if type(x) is Label else str(int(x)) if isinstance(x, Integral) else x


def halves(kind, keys):
    keys = b"".join([mark(kind, x).to_bytes(16, "little") for x in keys])
    return np.frombuffer(keys, np.uint64).reshape(-1, 2)


def merged(writer, kind, lists):
    """For each list, the first number that is new in it, its keys and their numbers."""
    low, high = np.concatenate(lists).T
    for order in (np.argsort(high) if quick else np.lexsort((low, high)) for quick in (True, False)):
        other = [np.diff(x[order], prepend=x[order[:1]] + np.uint64(1)) != 0 for x in (low, high)]
        if not (other[0] > other[1]).any():
            break
    starts = np.flatnonzero(other[0] | other[1])
    is_new = np.zeros(len(low) + 1, int)
    is_new[1 + (firsts := np.minimum.reduceat(order, starts))] = 1
    counts, numbers = is_new.cumsum() + len(pile := writer.numbers[kind]), np.empty(len(low), int)
    numbers[order] = np.repeat(counts[firsts], np.diff(starts, append=len(low)))
    writer.numbers[kind] = Merged(kind, pile, high[firsts], low[firsts], counts[firsts])
    ends = np.cumsum([*map(len, lists)])
    return [(int(counts[end - len(x)]), x, numbers[end - len(x) : end]) for x, end in zip(lists, ends)]


class Merged(Gap):
    below = inf

    def __init__(self, kind, pile, *columns):
        self.update(pile)
        self.kind, (self.high, self.low, self.numbers) = kind, columns
        self.earlier = pile.earlier + len(self.high)

    def get(self, x):
        if (n := super().get(x)) is None:
            high, low = map(np.uint64, divmod(mark(self.kind, x), 2**64))
            for i in range(*(self.high.searchsorted(high, side) for side in ("left", "right"))):
                if self.low[i] == low and self.numbers[i] < self.below:
                    n = self[x] = self.numbers[i]
                    self.earlier -= 1
        return n
