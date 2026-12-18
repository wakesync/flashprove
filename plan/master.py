# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes a master's setup from a copy's. A master has only the first coset (spec/MACHINE.md, section 14).

    python3 -m plan.master SETUP MASTER_SETUP [STACK [STACK_SETUP]]

With both, it writes the master's and the copy's setups of that stack alone. With STACK alone, the program only seals that stack's tree again,
for weights that stay under other settings, and writes STACK.head.
"""

import json
import re
import sys
from pathlib import Path

from plan.program import named_label

OWN = dict(  # the keys of a header that speak of one stack
    weights=["model", "form"], safeguard=["safeguard", "guards", "guarded", "block"], index=["index", "described", "holds", "block"]
)


def only(lines, wanted):
    """The lines that commit these stacks."""
    header, *lines = lines
    kept, waiting = [header], []
    for x in lines:
        waiting.append(x)
        if x["op"] == "save":
            kept += (y for y in waiting if wanted(x["stack"]) or y["op"] in ("buf", "const"))
            waiting = []
    return kept


def master_lines(setup):
    """The index has no master."""
    lines, done = [], 0
    for line in only(map(json.loads, open(setup)), lambda stack: stack != "index"):
        lines.append(line)
        if "coset" in line:
            lines[done:] = [earlier for earlier in lines[done:] if earlier["op"] == "buf"]
        if "cosets" in line:
            line["n"] //= line.pop("cosets")
            done = len(lines)
    return lines


def own_key(line):
    return line | {"key": "weights2"} if line.get("key") == "master2" else line


def seal_lines(lines, stack):
    last, end = (
        max(i for i, line in enumerate(lines) if (line.get("op"), line.get("stack")) == (op, stack))
        for op in ("commit", "save")
    )
    lines[last] = {key: x for key, x in lines[last].items() if key not in ("parts", "tail", "leaves")} | {"again": True}
    return [line for i, line in enumerate(lines) if not i or line["op"] in ("buf", "const") or last <= i <= end]


def write(setup, path, stack=None):
    path.parent.mkdir(parents=True, exist_ok=True)
    lines = seal_lines(master_lines(setup), str(stack)) if stack else master_lines(setup)
    path.write_text("".join(json.dumps(line, separators=(",", ":")) + "\n" for line in map(own_key, lines)))
    return path


def follows(path):
    """Whether a master's setup is that of the copy beside it, and their seals show no other stream."""
    setup = path.with_name(path.name.replace("master", "setup"))
    return [*map(own_key, master_lines(setup))] == [*map(json.loads, open(path))] and all(
        x.get("salt") == named_label(f"{x.get('stack')} salts") and "again" not in x
        for x in map(json.loads, open(setup))
        if x.get("op") == "commit" and x["stack"] != "index"
    )


def alone(setup, stack, path):
    header, *lines = only(map(json.loads, open(setup)), lambda x: x == stack)
    others = {key for x, keys in OWN.items() if x != stack for key in keys} - {*OWN.get(stack, ())}
    used = {*re.findall(r'"([^"]+\.\d+)"', json.dumps([x for x in lines if x["op"] not in ("buf", "const")]))}
    lines = [x for x in lines if x["op"] not in ("buf", "const") or x.get("name", x.get("out")) in used]
    header = {key: x for key, x in header.items() if key not in others}
    header |= {"name": "index/setup", "config": {}} if stack == "index" else {}
    path.write_text("".join(json.dumps(x, separators=(",", ":")) + "\n" for x in (header, *lines)))
    return path


if __name__ == "__main__":
    setup, path, *one = sys.argv[1:]
    write(alone(setup, one[0], Path(one[1])) if one[1:] else setup, Path(path), *one * (len(one) == 1))
