# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Prints the short form of a verifier key: python3 run/key.py VK

The lines without # are the key, and its digest is their hash. The files that they name may come from anyone.
"""

import re
import sys
from hashlib import blake2b
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
from functions.ends.facts import commit_key
from own import No, handed, loads, usage
from record import tagged
from run.rooms import LARGEST


def index(frame, seal):
    x = frame.encode() + bytes.fromhex(tagged(seal))
    return blake2b(x + (b"\0\x87" if len(x) % 2 else b"\x07")).hexdigest()[:64]


def short(kit):
    files = {x.name: handed(kit, x.name, LARGEST) for x in kit.iterdir()}
    all(re.fullmatch(r"\w[\w.-]*", x, re.A) for x in files) or sys.exit("NO: a file has a strange name")
    lines = "".join(f"{name} {tagged(x)}\n" for name, x in sorted(files.items()))
    told = [f"key {tagged(lines.encode())}: {len(lines):,} bytes, for files of {sum(map(len, files.values())):,}"]
    for name in sorted(x[:-5] for x in files if x.endswith(".thin")):
        header = loads(files[f"{name}.thin"].partition(b"\n")[0])
        if name.rpartition(".")[2] in ("ranges", "guard"):
            told.append(f"commit key, {name}: {commit_key(kit, name)}")
        if f"{name}.seal" in files:
            told.append(f"index, {name}: {index(header['index'], files[f'{name}.seal'])}")
    return lines + "".join(f"# {x}\n" for x in told)


if __name__ == "__main__":
    len(sys.argv) == 2 and Path(sys.argv[1], "facts").is_file() or usage(__doc__)
    try:
        print(short(Path(sys.argv[1])), end="")
    except (No, KeyError, TypeError, ValueError, AttributeError) as why:
        sys.exit(f"NO: this is no verifier key ({ascii(why)})")
