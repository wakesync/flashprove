# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A model's words, by name (spec/HIDING.md, section 6). All programs on one file of words number them alike."""

import json
import os
from copy import copy
from hashlib import blake2b
from pathlib import Path

import numpy as np

from plan.rooms import Mask

DIGITS = 8


def digest(x):
    return blake2b(json.dumps(x).encode(), digest_size=32).hexdigest()


class Words:
    closed = None  # the names that a one-time program has tested
    framed, given = False, None  # whether the frame names the numbering; then a setup is written after its program

    def __init__(self, path=None, like=None):
        """With a path, it starts from the words beside that program. It may number them like another."""
        self.like = json.load(open(f"{like}.names")) if like else {}
        self.axes = (
            json.load(open(f"{path}.axes")) if os.path.exists(f"{path}.axes") else {}
        )  # of those that a function reads
        self.at, self.runs, self.count, self.room, self.share = {}, {}, 0, 0, 0
        if path:
            digits = np.fromfile(f"{path}.words", np.int8).reshape(DIGITS, -1).astype(np.int64)
            for name, (first, n, limits, *form) in json.load(open(f"{path}.names")).items():
                self.add(name, sum(digits[d, first : first + n] << 8 * d for d in range(DIGITS)), limits, first)
                self.at[name] += tuple(form)  # what labels of pages point to
            self.given = self.numbering()

    def numbering(self, once=False):
        """A digest of a batch's whole list, or of the one that a one-time program was given and tests. So a batch with other names has another frame.
        Several batches are planned each from the one before, and then again from the last."""
        return self.given if once else digest(self.at)

    def next(self, n):
        """A run lies within one card's share of the room, if it can."""
        left = -self.count % self.share if n <= self.share else 0
        return self.count + left * (left < n)

    def add(self, name, data, limits=None, first=None):
        """Returns the first one's number. The one-time proof shows the limits. Words without any have tests of their own."""
        data = np.asarray(data, np.int64).flatten()
        if name not in self.at:
            first = self.like[name][0] if self.like else self.next(data.size) if first is None else first
            self.at[name], self.runs[name], self.count = (
                (first, data.size, limits),
                data,
                max(self.count, first + data.size),
            )
        assert np.array_equal(self.runs[name], data) and (
            not limits or [*limits] == [*self.at[name][2]]
        ), f"two runs of words are named {name}"
        return self.at[name][0]

    def ahead(self, path):
        """Writes a member's words early, so that its one-time program can begin. members.py tests what comes of it."""
        (new := copy(self)).at, new.runs = dict(self.at), dict(self.runs)
        new.write(path)

    def labels(self, n, bits, *form):
        """Those of a room that isn't planned here follow from the masks (pages.py)."""
        live, rows = lambda room, masks: range(min([room, *(Mask.of(self, *x).live for x in masks)])), []
        for base, axes, switches in form[:-1]:
            own = [base for _ in live(1, switches)]
            for room, first, masks in axes:
                own = [x + (k << first) for x in own for k in live(room, masks)]
            rows += own
        assert (blank := n // bits // 2 - len(rows)) >= 0, f"{len(rows)} chunks don't fit another room's pages"
        return np.array(rows + [form[-1][0]] * blank)[:, None, None] >> np.arange(bits)[:, None] & 1 == [0, 1]

    def write(self, path, masks=(), apart=False):
        for name in masks or sorted(self.like.keys() - self.at.keys()):  # Only the schedule reads these, or other rooms.
            if name.startswith("pages"):
                self.add(name, self.labels(self.like[name][1], *self.like[name][3]))
                self.at[name] = tuple(self.like[name])
            elif not name.startswith("mask/"):  # of a family that this room lacks, and that is off
                self.add(name, np.zeros(self.like[name][1]), self.like[name][2])
            else:
                self.add(name, np.arange(Mask.made[name].room) < Mask.made[name].live)
        self.room *= not apart
        self.at = dict(sorted(self.at.items(), key=lambda item: item[1][0]))
        assert not self.closed or self.closed == self.at.keys(), f"nothing tests {self.at.keys() - self.closed}"
        assert self.count <= self.room or not self.room, f"{self.count} words pass their room"
        x = np.zeros(max(self.room, self.count), np.int64)
        for name, (first, n, *_) in self.at.items():
            x[first : first + n] = self.runs[name]
        assert not (np.abs(x) >> 62).any(), "a word is too large"
        with open(part := f"{path}.words.part", "wb") as file:
            for _ in range(DIGITS):
                file.write(x.astype(np.int8).tobytes())
                x = x + 128 >> 8
        os.replace(part, f"{path}.words")
        for ending, own in ("names", self.at), ("axes", self.axes):  # The last shows that all are whole.
            Path(part).write_text(json.dumps(own))
            os.replace(part, f"{path}.{ending}")


def unite(path, parts, like=None, share=0):
    """Writes the words of several rooms as one list. It numbers them by size and name, or like that of another model."""
    (all := Words(like=like)).share, parts = share, [*map(Words, parts)]
    for _, name, n in sorted((-x[1], name, n) for n, part in enumerate(parts) for name, x in part.at.items()):
        _, _, limits, *form = parts[n].at[name]
        all.add(name, parts[n].runs[name], limits)
        assert [*all.at[name][3:]] in ([], form), "two forms have one name"
        all.at[name] = (*all.at[name][:3], *form)
    for part in parts:
        assert all.axes | part.axes == part.axes | all.axes, "the rooms lay a word differently"
        all.axes |= part.axes
    assert not like or digest(dict(sorted(all.at.items(), key=lambda x: x[1][0]))) == digest(all.like)
    all.write(path)
