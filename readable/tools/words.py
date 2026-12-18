# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""words.py NAMES SHARE: a class's file of words (Protocol/Hiding/Batch.lean), from the names of its commit proof.
The lines tiles/ and rows/ of the page oracles are added to it."""

import json
import sys

names, share = json.load(open(sys.argv[1])), int(sys.argv[2])


def stride(name, room, unit, step):
    """Card, first word and step, or no step for a switch."""
    if unit:
        card, first, own = stride(*unit)
        return card, first, own * step
    return *divmod(names["mask/" + name][0], share), int(room > 1)


for name, (first, n, *_, form) in names.items():
    if not name.startswith("pages"):
        print(name, first, n)
        continue
    bits, *members, (blank, *_) = form
    print(name, first, n, bits, blank)
    for base, axes, switches in members:
        masks = [(stride(*m), i) for i, own in enumerate([*(x[2] for x in axes), switches]) for m in own]
        masks = dict.fromkeys((card, at, step or 1, i if step else len(axes)) for (card, at, step), i in masks)
        print(name, base, len(axes), *(x[0] for x in axes), *sum(sorted(masks, key=lambda x: x[1]), ()))
