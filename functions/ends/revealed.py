# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The bits that a request reveals, and what opens them (spec/ENDS.md, sections 1 and 6).

python3 -m functions.ends.revealed RECEIPTS     prints these lines, or those in a door's replies, without their texts, for --committed
"""

import json
import re
import sys

import own


def every(openings, said):
    """All numbers, without texts."""
    return "".join(json.dumps(committed(r)) + "\n" for r in told(map(json.loads, openings.splitlines()), openings, said))


def told(receipts, openings, said):
    """Each receipt with the bits and the opening of its own number. 'said' is what a verifier printed under --openings."""
    bits = dict(re.findall(r"^request (\d+): bits (\d+)$", said, re.M))
    openings = {r["number"]: r["opening"] for r in map(json.loads, openings.splitlines())}
    return [r | {"bits": int(bits[str(r["number"])]), "opening": openings[r["number"]]} for r in receipts]


def committed(r):
    return {"number": r["number"], "commitment": r["opening"][8:72], "bits": r["bits"], "opening": r["opening"]}


if __name__ == "__main__":
    for r in map(json.loads, open(sys.argv[1])):
        [print(json.dumps(committed(x))) for x in r.get("proofs", [r] * ("opening" in r))]
