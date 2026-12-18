# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a commitment holds: weights by file, and in a class words and masks by name (spec/semantics/class.md)."""

import json
from functools import cache
from math import prod
from pathlib import Path

import numpy as np

LIMB = 48  # A longer word is committed as two.


def joined(digits):
    return sum(x.astype(np.int64) << 8 * d for d, x in enumerate(digits))


@cache
def mapped(path):
    return np.memmap(path, np.int8, "r").view(np.ndarray)


class Opening:
    def __init__(self, folder, words=None):
        """A file has signed bytes, the lowest digits of all entries first. 'words' is a dict, or the path before .words, .names and .axes."""
        self.folder, self.words = Path(folder), words or {}
        notes = self.folder / "private.json"  # It says where zeros pad a file, and which parts repeat.
        self.padding = json.loads(notes.read_text())["config"].get("padding", {}) if notes.exists() else {}
        if words and not isinstance(words, dict):
            digits = np.memmap(f"{words}.words", np.int8, "r").reshape(8, -1)
            names, axes = (json.loads(Path(f"{words}.{x}").read_text()) for x in ("names", "axes"))
            self.words = Listed(digits, names, axes)

    def __getstate__(self):
        return vars(self) | {"words": {}}

    def lines(self, name, digits, length, rows=None):
        """Rows of so many entries: a range, a list of numbers, or all."""
        return joined(self.planes(name, digits, length, rows))

    def planes(self, name, digits, length, rows=None):
        """The same by digit, as bytes."""
        if not (padding := self.padding.get(name)):
            x = mapped(self.folder / name).reshape(digits, -1, length)
            return x if rows is None else x[:, slice(rows.start, rows.stop) if type(rows) is range else rows]
        blocks, (lines, own), (room, wide) = np.reshape(padding["blocks"], (digits, -1)), padding["own"], padding["room"]
        if rows is None:
            rows = range(blocks.shape[1] * room * wide // length)
        if length < wide:
            raise ValueError(f"{name} has rows of {wide}")
        short = (np.asarray(rows)[:, None] * (n := length // wide) + np.arange(n)).ravel()
        block, line = blocks[:, short // room], short % room
        x = np.zeros((*block.shape, wide), np.int8)
        if (live := (block >= 0) & (line < lines)).any():
            file, stride = np.memmap(self.folder / padding["file"], mode="r"), own + padding.get("gap", 0)
            file = np.ndarray(((blocks.max() + 1) * lines, own), np.int8, file, padding.get("at", 0), (stride, 1))
            x[live, :own] = file[(block * lines + line)[live]]
        return x.reshape(digits, -1, length)

    def blank(self, name):
        """Whether zeros pad all of a file."""
        return max(self.padding.get(name, {}).get("blocks", [0])) < 0

    def digits(self, name, entries):
        """How many a file of so many entries has."""
        if padding := self.padding.get(name):
            return len(padding["blocks"]) * padding["room"][0] * padding["room"][1] // entries
        return (self.folder / name).stat().st_size // entries

    def word(self, name):
        """On the class's rooms, of which only live entries count. A single one is an int."""
        if name + "/low" in self.words:
            x = np.asarray(self.words[name + "/low"], object) + (np.asarray(self.words[name + "/high"], object) << LIMB)
        else:
            x = np.asarray(self.words[name])
        return x if np.ndim(x) else int(x)

    def names(self):
        return getattr(self.words, "names", self.words)

    def live(self, name):
        """How many entries of an axis are live. A switch has one, and none if its kind isn't laid."""
        return int(np.sum(self.words["mask/" + name])) if "mask/" + name in self.words else 0

    def __getitem__(self, name):
        """A word under "words/", or else all bytes of a file."""
        if name.startswith("words/"):
            return self.word(name.removeprefix("words/"))
        if not (padding := self.padding.get(name)):
            return np.memmap(self.folder / name, np.int8, "r")
        return self.lines(name, 1, padding["room"][1]).astype(np.int8).ravel()

    def family(self):
        """Of a class's member: ints, super or wide."""
        [family] = [x for x in ("ints", "super", "wide") if f"mask/start/{x}/family" in self.words and self.live(f"start/{x}/family")]
        return family


class Weights:
    """An array in a file, which is read when it is used. The last axis is summed."""

    def __init__(self, opening, name, shape, digits=None):
        self.opening, self.name, self.shape, self.digits = opening, name, shape, digits or opening.digits(name, prod(shape))

    def planes(self, rows):
        return self.opening.planes(self.name, self.digits, self.shape[-1], rows)

    def rows(self, rows):
        return joined(self.planes(rows))

    def whole(self):
        return self.rows(range(prod(self.shape[:-1]))).reshape(self.shape)


class Listed:
    def __init__(self, digits, names, axes):
        self.digits, self.names, self.axes = digits, names, axes

    def __contains__(self, name):
        return name in self.names

    def __getitem__(self, name):
        first, n, *_ = self.names[name]
        x = joined(self.digits[:, first : first + n])
        return x.reshape([*self.axes[name].values()]) if name in self.axes else x
