# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Runs plan/unique.py and plan/forced.py on a function's first layers, at their real widths.

python3 tests/forced.py super|FRAME|SETTINGS.json      FRAME is a name in functions/ints/frames
"""

import json
import re
import sys
from functools import partialmethod
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from functions.ints.frame import Framed, listed
from functions.ints.wide import FramedWide, Wide
from functions.ints.small import Small, SmallLlama
from functions.super import rules as quick
from plan.equation import SHORT
from plan.forced import Forcing
from plan.unique import check_tables

# The functions' pages argue these. Nemotron's edge and the order of its picks are free, but the set that they choose is checked.
BY_HAND, FREE = r".*/([oh]_words.shift_piece|choice\d/table.on|steps/state\.(?!gain)\w+)", r".*/route/words.edge"


class SmallFramed(Small, Framed):
    __init__ = partialmethod(Small.__init__, late=True, at_once=16, layers_a_tree=2)


class SmallWide(FramedWide, SmallFramed):
    pass


def function(name):
    if name == "super":
        return quick.Super(
            quick.SUPER | {"pattern": "MEM*E", "downs": "FE", "slots": 1, "safeguard": {}}, **quick.engine({})
        ).F
    if name.endswith(".json"):  # the settings of functions.ints
        settings = json.loads(Path(name).read_text())
        return SmallLlama(settings | {"layers": settings["layers"][:2]}, 8, 1, 1024, safeguard={}, toy=True, **SHORT).F
    frame = listed(name)
    kind = SmallWide if "block" in frame["shape"] else SmallFramed
    return kind(frame | {"layers": frame["layers"][:2]}, 8, 1, 1024, safeguard={}, toy=True, **SHORT).F


if __name__ == "__main__":
    F = function(sys.argv[1])
    assert not (unread := [w for w in F.unread() if not w.name.endswith(Wide.READ_ONCE)]), f"no rule reads {unread}"
    print(check_tables(F, "/steps/marks"))  # Its rules add over the slots.
    for name in Forcing(F).unforced(BY_HAND):
        print("not shown:", name)
        assert re.fullmatch(f"{BY_HAND}|{FREE}", name), f"{name}, or a word that it waits for, may have two values"
    print("ok")
