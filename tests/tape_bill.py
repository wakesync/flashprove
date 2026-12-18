# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where a tape's gates go.

    verifier PROGRAM --tape FOLDER; python3 tests/tape_bill.py PROGRAM FOLDER [layer|tag|op|shape|line[,...] [PATTERN [ROWS]]]

Columns: gates, products, cells, inputs, terms left out as not polynomial, lines. A sum-check pays for its public operands.
"""

import json
import re
import sys
from collections import defaultdict

from verifier_bill import shape


def bill(program, folder, by="op,tag", pattern="", rows=40):
    lines, totals = open(program).readlines(), defaultdict(lambda: [0] * 6)
    for row in open(f"{folder}/bill"):
        number, products, gates, *rest = map(int, row.split())
        x = json.loads(lines[number - 1]) if number > 1 else {"op": "start"}
        layer, _, tag = x.get("tag", "").partition("/")
        names = dict(
            layer=layer,
            tag=re.sub(r"\d+", "", tag)[:70],
            op=x["op"] + "*" * ("prime" in x),
            shape=shape(x),
            line=str(number),
        )
        for name in [" ".join(names[key] for key in by.split(",")), "(all)"] * bool(
            re.search(pattern, " ".join(names.values()))
        ):
            totals[name] = [a + b for a, b in zip(totals[name], [gates, products, *rest, 1])]
    for name, total in sorted(totals.items(), key=lambda x: -x[1][0])[: int(rows)]:
        print(*total, name)


if __name__ == "__main__":
    bill(*sys.argv[1:])
