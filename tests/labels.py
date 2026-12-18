# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Listed labels fill whole digests, and none passes for another program's where they are compared as a start: python3 tests/labels.py"""

import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
rows, written = ([x.split() for x in (ROOT / y).read_text().splitlines()[1:]] for y in ("client/src/road/labelled.txt", "plan/written.txt"))
twins = {x[1] for x in written if x[4] == "twin"}


def apart(rows):
    programs, links = ([x[2] for x in rows if x[1] == kind] for kind in ("program", "link"))
    return (
        all(re.fullmatch("([0-9a-fF]{64}){1,2}", x[2]) for x in rows)
        and len({x[0] for x in rows}) == len(rows)
        and len({x[:64] for x in programs}) == len(programs)
        and sorted(links) == sorted(x for x in programs if x[64:])  # A link has the label of its one-time program.
        and not twins & {x[2][:64] for x in rows if x[2][64:]}
    )


assert apart(rows) and twins
short, long = min(x[2] for x in rows if x[1] == "program" and not x[2][64:]), min(x[2] for x in rows if x[1] == "link")
for kind, label in ("index", ""), ("index", short[:63]), ("program", short), ("program", long[:64]), ("link", long), ("link", short), ("index", min(twins) * 2):
    assert not apart([*rows, ["0" * 64, kind, label]]), (kind, label)
print("ok")
