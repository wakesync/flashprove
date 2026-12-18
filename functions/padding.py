# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a converted model into a larger frame. Its files stay where they are, and are padded on their way to the cards. See spec/HIDING.md, section 5."""

import json
import os
import re
from math import prod
from pathlib import Path

import numpy as np

from functions.ends.patterns import STATES
from plan.tensors import Table, aligned, flat, size

ZERO, CONSTANT = -1, -2


def spare_from(own, room, label=ZERO):
    return [*range(own), *[label] * (room - own)]


class Filler:
    def __init__(self, weights, folder):
        self.weights, self.folder = Path(weights).resolve(), Path(folder).resolve()
        self.private = {"config": {"padding": {}, "alike": []}}
        assert self.weights != self.folder, "the frame needs a folder of its own"

    def path(self, name):
        (path := self.folder / name).parent.mkdir(parents=True, exist_ok=True)
        path.unlink(missing_ok=True)  # It may be a link to the model's file.
        return path

    def pad(self, name, source, own, room):
        """The source is an array of bytes, with the digits first, or None for zeros. In place of any size but the
        last two, 'room' may list the source's indices, with -1 for zeros."""
        file = os.path.relpath(self.weights / (source or name), self.folder)
        packed = (
            source and Path(f"{self.weights / source}.packed").exists() and not (self.weights / source).exists()
        )  # Experts may be kept in that form alone.
        assert not source or packed or (self.weights / source).stat().st_size == prod(own), f"{source} has another size"
        if source and list(own) == list(room):
            return self.path(name).symlink_to(self.weights / source)
        assert all(isinstance(b, list) or a <= b for a, b in zip(own, room, strict=True)), f"{source} is too large"
        blocks = [0 if source else -1]
        for n, places in zip(own[:-2], room):
            places = places if isinstance(places, list) else range(places)
            blocks = [b * n + i if b >= 0 and 0 <= i < n else -1 for b in blocks for i in places]
        self.private["config"]["padding"][name] = {"file": file, "blocks": blocks, "own": own[-2:], "room": room[-2:]}

    def ends(self, words, width, room, lines, used, stops, start, features=1):
        """The embedding and the head of a model, for Ends with the settings 'words'. The head has so many features a channel."""
        embedding = np.fromfile(self.weights / "embedding/lines", np.int8).reshape(-1, lines, width)
        embedding = np.pad(embedding, [(0, 0), (0, words["lines"] - lines), (0, 0)])
        embedding[:, words["start"]] = embedding[:, start]
        embedding.tofile(narrow := self.path("embedding/narrow"))
        self.pad("embedding/lines", narrow, embedding.shape, (*embedding.shape[:2], room))
        digits = (self.weights / "head/lines").stat().st_size // (lines * features * width)
        self.pad(
            "head/lines", "head/lines", (digits, lines * features, width), (digits, words["lines"] * features, room)
        )
        np.array([used <= v < words["vocabulary"] for v in range(words["lines"])], np.int8).tofile(
            self.path("head/unused")
        )
        if (file := self.weights / (name := "safeguard/steps")).exists():
            own = np.fromfile(file, np.int8).reshape(
                lines, -1, STATES
            )  # The frame's further tokens have no text, like the first.
            np.concatenate([own, own[[start] * (words["lines"] - lines)]]).tofile(self.path(name))
        self.private["ends"] = {"used": used, "stops": list(stops)}

    def safeguard(self, layers, width, room):
        """The model's safeguard, if it has one. 'layers' has its layer, or -1, for each of the frame's."""
        if (file := self.weights / (name := "safeguard/words")).exists():
            n, spare = max(layers) + 3, -(len(layers) + 2) % 8
            probes = file.stat().st_size // (2 * (n + -n % 8) * width)
            self.pad(
                name, name, (2, n + -n % 8, probes, width), (2, [*layers, n - 2, n - 1] + [-1] * spare, probes, room)
            )
        if (file := self.weights / (name := "safeguard/prompt")).exists():
            self.path(name).symlink_to(file)

    def alike(self, F, names, on, labels):
        """Labels features of the tables and stores whose names match, so that the prover can skip some (spec/MACHINE.md)."""
        for x in (x for x in F.tables + F.stores if re.fullmatch(names, x.name)):
            axes = x.chunk + x.slots + x.lanes if isinstance(x, Table) else x.axes[x.axes.index("pos") + 1 :]
            parts = size(x.chunk) if isinstance(x, Table) else size(axes) // 64
            entries = aligned(np.reshape(labels, [a.size for a in flat(on)]), flat(on), axes)
            first, entries = {}, np.broadcast_to(entries, [a.size for a in axes]).reshape(parts, -1)
            self.note(
                x.name,
                size(axes),
                [
                    int(part[0]) if part.min() == part.max() < 0 else first.setdefault(part.tobytes(), len(first))
                    for part in entries
                ],
            )

    def note(self, name, row, labels):
        self.private["config"]["alike"].append(
            {"buffers": [name], "row": row, "labels": labels, "constant": max(labels) < 0}
        )

    def finish(self):
        self.path("private.json").write_text(json.dumps(self.private))
