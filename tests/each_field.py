# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Each number and word of a spec counts: another one is refused, or gives the planner another record.

python3 tests/each_field.py [PLAN ...]    plans of examples/, or paths without ending.
"""

import json
import re
import sys
from concurrent.futures import ProcessPoolExecutor
from multiprocessing import get_context

from functions.menu import crowd
from run.examples import files_of
from statement import derive, limits, narrow, required, spec, specified
from statement.values import LANGUAGES

crowd.least_line, limits.check = bool, lambda _: None  # These take long, and only refuse.
ALIKE = [{x[:-1] for x in f.types if x[-1] == "."} for own in LANGUAGES.values() for node in own.nodes.values() for f in node.values()]
KNOWN = {}
# Under keygen a context may only bound keys, and bf16 reads its members at the bounds and in the longest stack.
IDLE = dict(keygen=r"context = \d+$", bf16=r"private 1$|]] \| \[.*$")


def record(text, par, files):
    found = derive.derive(spec.whole(text, files), par)
    if c := found.get("frame"):
        found["frame"] = [{key: x for key, x in c.items() if key not in ("pattern", "files", "sizes", "written", "require")}, narrow.lines(c), required.lines(c)]
    return json.dumps(found, default=str)


def others(x):
    if re.fullmatch(r"-?\d+", x):
        return {str(y) for y in (int(x) + 1, int(x) - 1, 2 * int(x), int(x) // 2)} - {x} | {"private"}
    if x[0].isdigit():
        return {"3" + x}
    if x[0] in ",|":
        return {""}
    return {y for own in ALIKE if x in own for y in own - {x}} | ({"1", "2"} if x == "private" else set())


def same(job):
    try:
        return record(job, *KNOWN["given"]) == KNOWN["record"]
    except spec.Error:
        return False


for plan in sys.argv[1:] or ["toy", "bf16", "bf16-alone", "hidden"]:
    paths = [f"{plan}.{x}" for x in ("model", "constraints", "par")] if "/" in plan else files_of(plan)
    s, par = specified.given(*paths)
    text = "".join((spec.texts(s) | {"model": spec.full(s)}).values())
    KNOWN.update(given=(par, s.files), record=record(text, par, s.files))
    places = re.finditer(r"(?<![\w-])-?\d+(e-?\d+)?\b|(?<=[=|] )[a-z]\w*\b(?![(\[])|, \w+(?=[,)\]])|\| \w+\b(?!\()", text)
    changes = [(x, y) for x in places for y in sorted(others(x[0]))]
    with ProcessPoolExecutor(mp_context=get_context("fork")) as pool:
        found = pool.map(same, [text[: x.start()] + y + text[x.end() :] for x, y in changes])
        idle = [f"{text[max(x.start() - 50, 0) : x.end()]!r} -> {y}" for (x, y), z in zip(changes, found) if z and not any(re.search(b, text[: x.end()]) for a, b in IDLE.items() if f"= {a}" in text)]
    assert not idle, (plan, idle)
print("ok")
