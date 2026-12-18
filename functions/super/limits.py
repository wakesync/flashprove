# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Counts how often the function's limits act, and how often a value passes half of its limit. See FUNCTION.md."""

import re
from collections import Counter, defaultdict

from functions.super.format import GAIN, LOG_STEP
from functions.super.gadgets import Box, Clamp, Rectifier, Silu, Step
from functions.super.recipes import Part
from functions.super.rules import Super
from plan.tensors import size


def conditions(t):
    """For each limit in this part of a table: the part, and when half of it and all of it is passed, as in tally.cu."""

    def on(name):
        return [plane + 1 for plane in t.table.fields[t.prefix + name]]

    def either(literals):
        return [[literal] for literal in literals]

    g = t.gadget
    if isinstance(g, Silu):
        yield t, [[on("offset")[g.cut + g.held - 1], -on("sign")[0]], on("past")], [on("past")]
    elif isinstance(g, Box):
        yield t, [], [[sign * on("top")[-1], sign * bit] for bit in on("excess") for sign in (1, -1)]
    elif isinstance(g, Rectifier) and "held" in g.fields:
        yield t, [on("plus")[-1:]], [on("held")]
    elif isinstance(g, Step):
        yield t, [on("step")[-1:]], either(on("excess"))
    elif isinstance(g, Clamp):
        a, b = on("box_top")
        yield t, [[-a, -b], [a, b]], []
    elif g is LOG_STEP:
        yield t, [], [on("argument_marker")[-1:]]
    elif isinstance(g, dict) and g.get("power") is GAIN:
        held = on("power_octave_marker")[-1]
        yield t, [[held]], [[held, bit] for bit in on("power_octave_offset")]
    for part in vars(t).values():
        if isinstance(part, Part):
            yield from conditions(part)


class Tallied(Super):
    parts = ()

    def table(self, *args):
        self.parts += (super().table(*args),)
        return self.parts[-1]

    def tick(self, *kept):
        for part, *levels in (limit for part in self.parts for limit in conditions(part)):
            t = part.table
            shape = {
                "places": size(t.place),
                "R": t.planes.size // size(t.place),
                "slots": size(t.slots),
                "width": t.width,
                "words": int(self.pos in t.lanes),
            }
            for level, terms in zip(("half", "past"), levels):
                if terms:
                    args = {
                        "name": f"{t.name}/{part.prefix}".rstrip("/_") + " " + level,
                        "condition": [x for term in terms for x in (*term, 0)],
                    }
                    self.F.call("super_tally", shape | args, {"table": t})
        self.parts = ()
        super().tick(*kept)


def report(paths):
    counts = defaultdict(lambda: defaultdict(Counter))
    for name, level, first, later, *_ in (line.split() for path in paths for line in open(path)):
        layer, name = re.fullmatch(r"(?:layer(\d+)/)?(.*)", name).groups("0")
        counts[name][level][layer] += int(later)
        counts[name]["past at position 0"][layer] += int(first) * (level == "past")
    print("Entries past half of each limit, and past it (layer: entries):")
    for name, levels in counts.items():
        print(
            f"  {name}:",
            "; ".join(
                f"{level} {found.total()} in {len(+found)} layers ({', '.join('%s: %d' % x for x in (+found).most_common(3))})"
                for level, found in sorted(levels.items())
                if found.total()
            )
            or "none",
        )
