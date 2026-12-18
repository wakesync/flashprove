# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the client's road (client/src/road) reads of a kit's batch program and texts. See spec/ENDS.md, section 1.

python3 -m functions.ends.facts KIT
"""

import json
import re
import sys
from pathlib import Path

from functions.ends.shape import Shape, widest
from own import handed, loads
from record import STACKS, tagged as digest
from statement import joined, keys


def told(shape):
    return {key: x for key, x in vars(shape).items() if key != "config" and (x or key not in ("marked", "far"))}


def commit_key(kit, name):
    """Its digest covers all that the check of a commit proof reads."""
    files = (kit / f"{name}.{end}" for end in ("thin", "thin.late", "bound", "seal"))
    return digest("".join(digest(x.read_bytes() if x.exists() else b"") for x in files).encode())


def derived(kit, ahead, texts):
    """What follows from the program and the texts. Names of a length key's files begin with 'ahead'."""
    shape = Shape(program := kit / f"{ahead}proof.thin")
    facts = told(shape) | dict(far=shape.far or None, program=digest(program.read_bytes()), spec=None, token_bytes=None, total=None)
    if named := re.search(r", token_bytes (\w+)", (header := keys.header_of(program)).get("guards", "")):
        facts["token_bytes"] = named[1]
    for total in filter(Path.is_file, {kit / f"{ahead}total.thin", kit / "total.thin"}):  # It proves the same batches.
        assert told(Shape(total)) == told(shape), "the total program takes other requests"
        facts["total"] = digest(total.read_bytes())
    if texts:
        facts |= keys.digests(texts) | dict(states=header["states"], judges=joined.judges(texts), policy=joined.policy(texts))
    for name in facts.get("judges", ()):
        joined.compare(texts, name, own := keys.inputs(kit, of := f"judge-{name}."))
        theirs = loads(handed(kit, f"{of}facts", 2**20))
        assert all(theirs.get(key) == x for key, x in derived(kit, of, own).items()), f"{of}facts doesn't follow from the judge's program"
        assert keys.names_texts(kit / f"{of}proof.thin", own, ""), f"{of}proof.thin names other texts"
    return json.loads(json.dumps(facts))


def write(kit, largest=0, rooms=()):
    (kit / "facts").touch()
    shape, facts = Shape(kit / "proof.thin"), derived(kit, "", keys.inputs(kit))
    facts = {key: x for key, x in facts.items() if x is not None or key in ("start", "policy", "spec")}
    facts["commit"] = {stack: commit_key(kit, name) for stack, (name, _) in STACKS.items()}
    if (most := widest(rooms)) > shape.most:
        facts["widest"] = most
    if largest >> 26:  # bytes of a proof, where clients would refuse it
        facts["largest"] = largest
    if (twin := kit / "twin.thin").exists():  # whether the root's ID may stand for the weights'
        facts["rooted"] = not json.loads(next(twin.open()))["safeguard"].startswith("root: rows alone, ")
    (kit / "facts").write_text(json.dumps(facts, sort_keys=True) + "\n")


if __name__ == "__main__":
    write(Path(sys.argv[1]))
