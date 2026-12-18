# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lets a prover's own one-time program or link name the plan of the verifier's (spec/MACHINE.md, once).

python3 -m plan.named OWN PUBLIC
"""

import json
import sys
from hashlib import blake2b
from pathlib import Path

LATER = "a class"  # stands in a frame until laid_as puts the digest


def tagged(text):
    """H(text; 9), in hex."""
    return blake2b(text + (b"\0\x89" if len(text) % 2 else b"\x09")).digest()[:32].hex()


def name_frames(header, states):
    """Tools read what function and safeguard say of themselves under keys of their own. The frames then name the texts, if there are any (spec/ENDS.md, section 9)."""
    for key, own in ("model", "form"), ("safeguard", "guards"):
        if key in header:
            header[own] = header[key].partition(", for ")[0]
            header[key] = states.get(key, header[key])
    header |= {key: x for key, x in states.items() if key in ("reads", "states")}


def plan_of(path):
    text = Path(path).read_bytes()
    return json.loads(text.split(b"\n", 1)[0]).get("plan") or tagged(text)


def name_after(own, public):
    if Path(own).samefile(public):
        return
    plan, (first, rest) = plan_of(public), Path(own).read_text().split("\n", 1)
    Path(own).write_text(json.dumps(json.loads(first) | {"plan": plan}, separators=",:") + "\n" + rest)


def share(once, link):
    """For the kernel, a stack's one-time program and link name one plan, which covers both schedules."""
    if Path(f"{link}.moves.bound").exists():
        plan = blake2b(bytes.fromhex(plan_of(once) + plan_of(link)), digest_size=32).hexdigest()
        for path, old in [(path, plan_of(path)) for path in (once, link)]:
            for file in map(Path, (path, f"{path}.moves.texts")):
                file.write_text(file.read_text().replace(old, plan, 1))
        Path(f"{once}.moves.bound").write_text(plan.encode().hex() + "\n")
        Path(f"{link}.moves.bound").unlink()


def laid_as(digest, *programs):
    """Ends the frames of a class's programs, which must then be sealed."""
    for file in (
        Path(f"{path}{ending}") for path in programs for ending in ("", ".class", ".class.thin")
    ):
        if file.exists():
            first, rest = file.read_text().split("\n", 1)
            header = json.loads(first)
            open(file, "a").close()  # own.py looks at links.
            (part := Path(f"{file}.part")).write_text(
                json.dumps(header | {"model": header["model"].rpartition(" as ")[0] + f" as {digest}"}, separators=",:")
                + "\n"
                + rest
            )
            part.replace(file.resolve())


if __name__ == "__main__":
    name_after(*sys.argv[1:])
