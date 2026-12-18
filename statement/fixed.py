# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The fixes strict and pins (FIXES.md)."""

from statement.choices import fixes

STRICT = "groups", "routers", "width"


def strict(F, part):
    own = fixes(F, "strict") or []
    assert own == [x for x in STRICT if x in own], f"strict lists some of {STRICT}"
    return part in own


def has_menu(F):
    return type(fixes(F, "rotary")) is list


def pinned(F, c):
    if pins := fixes(F, "pins"):
        assert len(pins["layers"]) == c["layers"] and pins["width"] <= c["width"] and pins["epsilon"] < 2**80
        assert strict(F, "width") or not (pins["width"] or pins["epsilon"]), "these pins rest on strict"
        assert strict(F, "groups") or not pins["groups"], "these pins rest on strict"
        assert all(type(n) is int and n >= 0 for n in numbers(pins))
    return pins


def numbers(pins):
    found = [pins["width"], pins["epsilon"], pins["used"], len(pins["groups"]), *pins["groups"]]
    for x in pins["layers"]:
        found += x.get("dense", 2), sum(1 << j for j in x.get("rows", ())), *x.get("picks", (0, 0))
    return found


def pin_words(F, c):
    """For the line-up."""
    return ["pins", len(own := numbers(pins)), *own] if (pins := pinned(F, c)) else []


def in_four(x):
    """Four numbers of eight bits each, from the top. They add up to x if any such do."""
    found = []
    for _ in range(4):
        found.append(x >> (cut := max(x.bit_length() - 8, 0)) << cut)
        x -= found[-1]
    return found
