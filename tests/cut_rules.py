# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where do the menu's rules hold? None may be cut by a switch but those that are meant to, no axis may have the masks of two sizes,
and a model's live rules and tables are those of its open program.

    [LONG=0] python3 tests/cut_rules.py
"""

import re
from collections import Counter
from math import prod

import menu as toys
import broad
from functions.menu import classes
from functions.menu.rules import Menu
from plan.rooms import alive, meet, parts_of, switches
from plan.tensors import Form, Virtual, joined_axes, own_sizes

# The stream's code is pinned by the kind that is on, and a Mamba block's end lies within its start.
MEANT = r"((ints|wide)/(family|block)|all/identity) cuts (start/)?stream|super/state_space cuts mamba/(narrow|wide)/gate/length"


def holds(a):
    return getattr(a, "holds", None) or joined_axes(a.axes, a.terms, meet)


def rules(F):
    return [(a, None) for a, bits in F.joined + F.waiting if bits is None] + [
        (a, t) for t in F.tables for a in (*t.rules, *(w for w, _ in t.wholes))
    ]


def cuts(F):
    seen = set()

    def visit(a):
        for term in a.terms:
            for n in own_sizes(term.factors).values():
                assert all(
                    sum((m.unit or m).room > 1 for m in masks) < 2 for masks, *_ in parts_of(n) or ()
                ), f"two sizes meet in {a}"
            for x in (
                x for x in term.factors if x[0].name == "sum"
            ):  # Its switches cut those of its terms that lack them.
                others = switches(own_sizes([y for y in term.factors if y is not x]).values())
                cut = switches(a.size for a in x[0].axes) - others - set(map(F.part_of.get, others))
                assert all(
                    cut <= switches(own_sizes(y.factors).values()) for y in x[0].definition.terms
                ), f"a term of {x[0].definition} is cut"
            for leaf in {leaf for leaf, _ in term.factors if isinstance(leaf, Virtual)} - seen:
                seen.add(leaf)
                visit(leaf.definition)

    for a, t in rules(F):
        visit(a)
        needs = switches(x.size for x in holds(a))
        assert not t or needs <= switches(x.size for x in t.axes), f"a rule of {t} is cut"
        for term in a.terms if not t else ():
            for leaf in (leaf for leaf, _ in term.factors if leaf.reads):
                for unit in needs - switches(own_sizes(term.factors).values()):
                    yield re.sub(
                        r"layer\d+/|^start/",
                        "",
                        f"{unit.name} cuts {leaf.table.name if isinstance(leaf, Form) else leaf.name}",
                    )


def live(F):
    return Counter((t and t.name, n) for a, t in rules(F) if (n := prod(alive(x.size) for x in holds(a)))) + Counter(
        (t.name, "entries", n) for t in F.tables if (n := prod(alive(x.size) for x in t.axes))
    )


ends = {"ends": {"used": 1248, "stops": [7]}}
finer = lambda name: classes.finer(toys.CLASS, toys.settings_of(name))
c = classes.made(toys.CLASS, *({"family": "ints", "settings": finer(name)} | ends for name in toys.INTS))
c |= {"rooms": c["rooms"] | {"parts": 4}, "usual": c["usual"] | {"gained": c["usual"]["ints"] | {"parts": 2}}}
wider = broad.with_family(c, ["plainer", "broader"], toys.ROOT / "out/cut")
if "finer" in c:  # the shorter of two rooms
    wider = classes.in_room(wider | {"lengths": {"64": {"positions": 64}, "128": {"positions": 128}}}, 64)
for name in *toys.INTS, *toys.SUPERS, "near", "odd", "plainer", "broader":
    own = toys.write(wider, name, toys.ROOT / "out/cut" / name)
    F, alone = (Menu(wider, own, is_open, trial=True, plan=False).F for is_open in (False, True))
    assert not (odd := {x for x in cuts(F) if not re.fullmatch(MEANT, x)}), odd
    assert live(F) == live(alone), f"{name}: {live(F) - live(alone)}, {live(alone) - live(F)}"
print("ok")
