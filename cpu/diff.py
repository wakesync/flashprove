# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Says where two provers part: diff.py CPU_TRACE OTHER_TRACE [CPU_PROOF OTHER_PROOF] (see TRACE.md)."""

import re
import sys


def read(path):
    """Names may have spaces."""
    lines = re.findall(r"^(\d+) (\S+) (.+?)((?: [0-9a-f]{16})+| \w+)$", open(path).read(), re.M)
    return {tuple(words[:3]): words[3].split() for words in lines}


def differences(cpu_trace, other_trace, *proofs):
    ours, theirs, found = read(cpu_trace), read(other_trace), []
    if not ours.keys() & theirs.keys():
        found.append("the traces have no line in common")
    for key, value in ours.items():
        if theirs.get(key, value) != value and len(found) < 3:
            cards = [card for card, x in enumerate(value) if [x] != theirs[key][card : card + 1]]
            what = "the transcript differs" if key[2] == "=" else f"{key[2]} differs on cards {cards}"
            found.append(f"line {key[0]} ({key[1]}): {what}")
    if proofs:
        a, b = (open(path, "rb").read() for path in proofs)
        if a != b:
            at = next((i for i, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
            start, where = 0, "past the end"
            for (line, op, name), value in ours.items():
                if name == "@":
                    if start <= at < int(value[0]):
                        where = f"byte {at - start} of line {line} ({op})"
                    start = int(value[0])
            found.append(f"the proofs ({len(a)} and {len(b)} bytes) first differ at byte {at}: {where}")
    return found


if __name__ == "__main__":
    found = differences(*sys.argv[1:])
    print("\n".join(found) or f"the same: {len(read(sys.argv[1]).keys() & read(sys.argv[2]).keys())} lines compared")
    sys.exit(bool(found))
