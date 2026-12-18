# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What a card holds as a program runs, with the scratch of the instructions that need most. See spec/MACHINE.md, section 2.

    python3 -m plan.memory PROGRAM [TAG ...]

prints the peak under each tag of two levels, and what is live at the peak of the given ones.
The variable LIVE may hold the config's "live", the runs of buffers that aren't idle.
"""

import json
import os
import sys
from collections import Counter
from math import prod

import numpy as np

ENTRY_BYTES = {"field": 16, "bits": 16, "planes": 4, "list": 4, "ext": 16, "g127": 16}


def names(item):
    if isinstance(item, str):
        yield item
    elif isinstance(item, (dict, list)):
        for part in item.values() if isinstance(item, dict) else item:
            yield from names(part)


def coded(line):
    """A call's outputs that take no memory, and the codes that stand for them."""
    return {line["bufs"][role]: how["codes"] for role, how in line.get("coded", {}).items()}


def buffer_bytes(line, live={}):
    n = line.get("n", 0)
    if (units := line.get("units")) and units[1] in live:
        first, own, stride = [*units[2:], 0, 1, 1][:3] if len(units) > 3 else (sum(units[2:]), 1, 1)
        n = units[0] * len(
            {first + i // own * stride + i % own for i in range(n // units[0])}.intersection(live[units[1]])
        )
    return n * ENTRY_BYTES.get(line["kind"], 2 if "bf16" in line else line.get("digits") or 1)


def tree_bytes(commit, cards):
    rows = sum(part["rows"] for part in commit["parts"])
    return (
        ("away" not in commit)
        * commit["n"]
        // (cards if "woven" in commit else 1)
        * (16 * rows * ("drop" not in commit) + 64 // cards)
    )


def matrix_bytes(matrix):
    return 9 * matrix["slots"] + 24 * sum((d["k"] + 1) * (matrix["slots"] >> d["k"]) for d in matrix["dealings"])


def kept_apart(lines):
    """Fixed matrices stay on the cards, which share them."""
    fixed = {
        json.dumps(line.fields | {"out": 0}): line.fields
        for line in lines
        if line.op == "matrix" and "fixed" in line.fields
    }
    return sum(matrix_bytes(x) for x in fixed.values()) // 8


def commit_bytes(commit):
    """The scratch of a long woven code: two turns of a block, their hashes and the twiddles."""
    return min(commit["n"], commit.get("block", 0)) * (2 * 8 * 16 + 64 + 16)


def scratch_bytes(op, line, cards):
    if op == "bitcommit":  # a block of the code word, and room for the rows that cross to other cards
        return 670 * line.get("block", line["n"]) // cards
    return SCRATCH[op](line) if op in SCRATCH else 0


def lanes_bytes(lanes):
    """An element for each lane of each place, or for a quarter of them, and one more on its way to another card."""
    tables = lanes["tables"]
    return 16 * (
        sum((9 if "twice" in t else 33) * t["J1"] * t["A"] * t["J2"] + 33 * t["A"] for t in tables)
        + 66 * max(t["A"] for t in tables)
    )


def sumcheck_bytes(sumcheck):
    """Roughly. The largest summands are integers, and reach the field only after five rounds."""
    sizes = (prod(dim["n"] for dim in summand["dims"]) for summand in sumcheck["summands"])
    return sum(n if n > 2**26 else 4 * n for n in sizes)


def sums_bytes(sums):
    """Roughly, the first sums of one dealing or two."""
    if "slots" in sums:  # of its matrices, in own files
        return 11 * -(-sums["rows"] // 32) * sums["slots"] * (1 if sums.get("lean") else 2)
    return sums["rows"] * sum(t["places"] for t in sums["tables"]) * 3 // (8 if sums.get("lean") else 4)


SCRATCH = {"commit": commit_bytes, "lanes": lanes_bytes, "sumcheck": sumcheck_bytes, "sums": sums_bytes}


def lives(path):
    """The prover's lines' tags, and for each buffer [its first line, its last, its bytes]."""
    header, *lines = map(json.loads, open(path))
    declared, spans, tags, codes = {}, {}, [], {}
    live = json.loads(os.environ["LIVE"]) if "LIVE" in os.environ else header["config"].get("live", {})
    for line in lines:
        if line["op"] == "buf":
            declared[line["name"]] = buffer_bytes(line, live)
        elif "p" in line["who"]:
            used = declared.keys() & set(
                names([x for key, x in line.items() if key not in ("data", "args", "regions")])
            )
            codes |= coded(line)
            for name in used | {codes[name] for name in used & codes.keys()}:
                spans.setdefault(name, [len(tags), 0, declared[name]])[1] = len(tags)
            for name in [line["out"]["b"]] if line.get("lazy") else coded(line):
                spans[name][2] = 0
            if line["op"] == "commit":
                spans[line["tree"]][2] = tree_bytes(line, header["cards"])
            if line["op"] == "matrix":
                spans[line["out"]][2] = matrix_bytes(line)
            if scratch := scratch_bytes(line["op"], line, header["cards"]):
                spans[f"scratch.{len(tags)}"] = [len(tags), len(tags), scratch]
            tags.append(line["tag"])
    return tags, spans


def main(path, *wanted):
    tags, spans = lives(path)
    change = np.zeros(len(tags) + 1)
    for first, last, size in spans.values():
        change[first] += size
        change[last + 1] -= size
    peaks = {}
    for i, (tag, held) in enumerate(zip(tags, change.cumsum())):
        tag = "/".join(tag.split("/")[: 3 if "/pass/" in tag else 2])
        peaks[tag] = max(peaks.get(tag, (0, 0)), (held, i))
    print(", ".join(f"{tag} {held / 1e9:.1f}" for tag, (held, _) in peaks.items()))
    for held, i in [peaks[tag] for tag in wanted] or [max(peaks.values())]:
        live = Counter()
        for name, (first, last, size) in spans.items():
            if first <= i <= last:
                name = name.rsplit(".", 1)[0]
                live[name if "/" in name else f"{name} of {'/'.join(tags[first].split('/')[:3])}"] += size
        print(
            f"\n{held / 1e9:.1f} GB at {tags[i]}:",
            ", ".join(f"{name} {size / 1e9:.2f}" for name, size in live.most_common(70)),
        )


if __name__ == "__main__":
    main(*sys.argv[1:])
