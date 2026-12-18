# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Settings of the planner that follow from the function, the batching and a key's length (spec/PARAMETERS.md)."""

from dataclasses import astuple

from plan.matrices import ladder

# For ten bits and bf16 past 1,024 positions or in rooms: the planner's settings by function, shared slots and positions,
# and the check matrices (slots, g, width, sides) among which rooms pick.
BY_LENGTH = {
    ("ints", False): {4096: dict(ahead=1), 8192: dict(room=68, frugal=True)},
    ("ints", True): {
        2304: dict(ahead=1),
        4096: dict(ahead=1),
        8192: dict(room=68, frugal=True),
    },
    ("exact", False): {8192: dict(byte_price=80_000)},
    ("exact", True): {8192: dict(byte_price=83_200)},
    ("hybrid", False): {n: dict(byte_price=x) for n, x in ((1024, 65_000), (2048, 70_000), (4096, 58_000), (8192, 72_000))},
}
MATRICES = {
    "ints": [
        (2646016, 32, 23, 2),
        (5292032, 64, 22, 2),
        (15843328, 64, 24, 2),
        (19955712, 64, 24, 2),
        (21151744, 64, 24, 2),
        (25149440, 64, 24, 2),
        (28229632, 64, 24, 2),
        (37666816, 64, 26, 2),
    ],
    "exact": [
        (2097152, 16, 23, 2),
        (7479296, 32, 24, 2),
        (17776640, 64, 24, 2),
        (19955712, 64, 24, 2),
        (22396928, 64, 25, 2),
        (28229632, 64, 24, 2),
    ],
    "hybrid": [
        (2646016, 16, 24, 2),
        (8388608, 32, 24, 2),
        (15843328, 64, 24, 2),
        (21151744, 64, 24, 2),
        (25149440, 64, 24, 2),
        (28229632, 64, 24, 2),
        (37666816, 64, 26, 2),
    ],
}


def by_length(model):
    kind, positions = (
        (model["function"], bool(model.get("packed"))),
        model.get("positions", 1024),
    )
    if (
        model.get("spread")
        or kind not in BY_LENGTH
        or not ("rooms" in model or positions > 1024)
    ):
        return {}
    return BY_LENGTH[kind].get(positions, {}) | (
        {"index_list": MATRICES[kind[0]]} if "rooms" in model else {}
    )


def chosen(own, model):
    """What the parameters set for a program. A lone key takes its matrices first, and one of several picks among them."""
    found = {key: own[key] for key in own.keys() & {"byte_price"}}
    if named := own.get("matrices"):
        several = "rooms" in model or model.get("spread")
        found |= {"index_list": named} if several else {}
        if not several or model["function"] == "menu":
            found["index_lines"] = [(False, astuple(x)) for x in ladder("fixed.txt") if [x.slots, x.g, x.width, x.sides] in named]
    return found
