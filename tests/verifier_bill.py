# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Where the verifier's CPU seconds go.

verifier PROGRAM ... --bill 2>&1 | python3 tests/verifier_bill.py PROGRAM [layer|tag|op|shape|line[,...] [PATTERN]]
"""

import json
import re
import sys
from collections import Counter


def view(x):
    return (
        x["b"].rpartition(".")[0][-7:]
        + str(x.get("s", ""))
        + "c" * ("c" in x)
        + (f"<{view(x['l'])}>" if "l" in x else "")
    )


def shape(x):
    views = [x["out"], *(x["in"] if x["op"] == "sum" else [x["in"]])] if x["op"] in ("sum", "copy") else []
    return " ".join(
        word.replace(" ", "")
        for word in [x["op"], str(x.get("dims", x.get("n", x.get("rounds", "")))), *map(view, views)]
    )


def bill(program, by="op", pattern=""):
    lines, seconds, counts = open(program).readlines(), Counter(), Counter()
    for us, number in re.findall(r"(\d+) us  line (\d+)", sys.stdin.read()):
        x = json.loads(lines[int(number) - 1])
        layer, _, tag = x.get("tag", "").partition("/")
        names = dict(layer=layer, tag=re.sub(r"\d+", "", tag)[:90], op=x["op"], shape=shape(x), line=number)
        for name in [" ".join(names[key] for key in by.split(",")), "(all)"] * bool(
            re.search(pattern, " ".join(names.values()))
        ):
            seconds[name] += int(us) / 1e6
            counts[name] += 1
    for name, total in seconds.most_common(40):
        print(f"{total:.3f} {counts[name]} {name}")


if __name__ == "__main__":
    bill(*sys.argv[1:])
