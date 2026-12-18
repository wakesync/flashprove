# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Cuts out of a proof's program the lines that lead from tokens to the safeguards' verdicts. No commitment is left, and no value depends on the prime."""

import json

PLAIN = "call const words zero sum copy index values formula layout spread pick unpack prime".split()
HEADER = "format", "name", "cards", "toy", "config"


def named(x, buffers):
    if type(x) in (dict, list):
        return {b for y in (x.values() if type(x) is dict else x) for b in named(y, buffers)}
    return {x} & buffers.keys() if type(x) is str else set()


def written(line, buffers):
    if line["op"] == "call":
        return {line["bufs"][role] for role in line.get("writes", ())} | named(line.get("coded"), buffers)
    keys = ("out", "depth", "parent", "last") if line["op"] == "layout" else ["out"]
    return {x["b"] if type(x) is dict else x for key in keys if type(x := line.get(key)) in (dict, str)}


def cut(path, more=()):
    """The last line sends them, one for each number. 'more' names buffers that are wanted too."""
    header, lines, buffers, last = json.loads(next(file := open(path))), [], {}, None
    for line in map(json.loads, file):
        if line["op"] == "reveal" and (last := line) and not more:
            break
        buffers.update({line["name"]: line}) if line["op"] == "buf" else lines.append(line)
    if not last:
        return None
    (values, k), kept = (last[key]["b"] for key in ("values", "k")), []
    needed, send = {values, *more}, {"op": "send", "who": "pv", "in": {"b": values}, "n": buffers[values]["n"]}
    for line in reversed(lines):
        if not (out := written(line, buffers) & needed) or "p" not in line["who"] and out != {values}:
            continue
        if line["op"] == "random":  # the masks
            line = {"op": "zero", "out": out.pop()}
        elif line["op"] == "coins" and out == {k}:
            line = {"op": "const", "out": k, "data": [1] * buffers[k]["n"]}
        assert line["op"] in PLAIN, f"the verdicts depend on a line {line}"
        kept.append(line := {key: x for key, x in line.items() if key not in ("tag", "clear")} | {"who": "p"})
        needed |= named({key: x for key, x in line.items() if key not in ("args", "data", "name")}, buffers)
    assert needed <= {b for line in kept for b in written(line, buffers)}, "a buffer is read and not written"
    return [{key: header[key] for key in HEADER}, *map(buffers.get, sorted(needed)), *reversed(kept), send]
