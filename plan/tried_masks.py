# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Settings of a class's masks and labels, at which the kernel's tapes must equal the programs (verifier/README.md, --masks).

Its compiler uses what the one-time proof shows: masks are bits, and 0 if their first one is; in a batch also that a bit of a page's label
has a one-hot, that labels are one to one on the live chunks, and that the head reads a byte.
"""

import json
from itertools import dropwhile
from pathlib import Path

import numpy as np

draw, LIVE = np.random.default_rng(), "mask/head_byte"


def ties(program):
    """The line of the coins under which a batch ties labels to masks, and their number. Bundles of pages may share a list of labels."""
    lines = dropwhile(
        lambda x: not (x[1].startswith('{"op":"sumcheck"') and "pages by address" in x[1]),
        enumerate(open(f"{program}.class"), 1),
    )
    line, name = next(((i, json.loads(x)["out"]) for i, x in lines if x.startswith('{"op":"coins"')), (0, None))
    buffers = (json.loads(x) for x in open(f"{program}.class") if x.startswith('{"op":"buf"'))
    return line, line and next(x["n"] for x in buffers if x["name"] == name)


def labels(masks, n, bits, *form):
    """For these masks, in a random order, or None if the pages are too few."""

    def bits_of(name, room, unit, step):
        return bits_of(*unit)[step * np.arange(room)] if unit else masks[f"mask/{name}"]

    on, live = lambda own, room: np.all([np.ones(room, bool), *(bits_of(*x)[:room] for x in own)], 0), []
    for base, axes, switches in form[:-1]:
        at = np.full(int(on(switches, 1)[0]), base)
        for room, first, own in axes:
            at = np.add.outer(at, np.flatnonzero(on(own, room)) << first).ravel()
        live += at.tolist()
    if (blank := n // bits // 2 - len(live)) >= 0:
        return (
            draw.permutation(live + [form[-1][0]] * blank)[:, None, None] >> np.arange(bits)[:, None] & 1 == [0, 1]
        ).ravel()


def masked(program):
    """Whether it is a class's, with the kernel's tape. The schedules may be left out."""
    batch = Path(program).with_name("proof.jsonl.thin")
    batch = batch if batch.exists() else next(batch.parent.glob(f"*/{batch.name}"), batch)  # or a room's
    return Path(f"{program}.class").exists() and (
        Path(f"{program}.moves").exists() or batch.exists() and "texts" in json.loads(next(batch.open()))
    )


def write(program, path):
    """Returns the verifier's options."""
    if not masked(program):
        return []
    names, (line, coins) = json.load(open(f"{program}.names")), ties(program)
    read = {((y := json.loads(x))["first"], y["n"]) for x in open(f"{program}.class") if x.startswith('{"op":"words"')}
    masks, pages = (  # A room ties its own labels alone.
        {name: x for name, x in names.items() if name.startswith(kind) and (kind == "mask/" or (*x[:2],) in read)}
        for kind in ("mask/", "pages" if line else "none")
    )
    at = np.concatenate(
        [np.arange(first, first + n, dtype="<u4") for first, n, *_ in (*masks.values(), *pages.values())]
    )
    some = lambda on, most: {
        name: (draw.random() < on or name == LIVE and line > 0) & (draw.random(n) < [1, *[min(on, most / n)] * (n - 1)])
        for name, (_, n, *_) in masks.items()
    }
    top, name = Path(program).parent, Path(program).name
    if (top / "../ranges.jsonl.class").exists():  # It is a room's.
        top, name = top.parent, f"{top.name}/{name}"
    rows = [np.memmap(x, np.int8, "r")[at] for x in top.glob(f"**/{name}.words")]
    rows += (
        np.concatenate([*some(on, 2**20).values(), *([2, 3] * (n // 2) for _, n, *_ in pages.values())])
        for on in (1, 0, *(0.9, 0.8, 0.6) * 8)
    )
    on, fitting = 0.9, len(rows) + 8 * bool(pages)
    while len(rows) < fitting:
        x, on = some(on, on), 0.97 * on
        own = [labels(x, n, *form) for _, n, _, form in pages.values()]
        if all(y is not None for y in own):
            rows.append(np.concatenate([*x.values(), *own]))
    path.write_bytes(
        np.array([line, coins, at.size], "<u4").tobytes() + at.tobytes() + np.array(rows, np.uint8).tobytes()
    )
    return ["--masks", path]
