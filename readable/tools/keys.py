# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""keys.py VERSION < lines of tools/Imports.lean: a sum for each module, of its source, what it reads, its compiled files and all compiled proofs under it."""
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import cache
from hashlib import sha256
from pathlib import Path

sys.setrecursionlimit(10**5)
rows = {m: (Path(f), i.split()) for m, f, i in (x.rstrip("\n").split("\t") for x in sys.stdin)}
ground = sys.argv[1].encode() + b"".join(f.read_bytes().split(b'name = "Top"')[0] for f in sorted([*Path("..").glob("*/lake*.*"), *Path("../lean-spec/rust").glob("lake*")]))


def own(m):
    name, file = m.split("."), rows[m][0]
    top = file.parents[len(name) + 3]
    [source] = [f for d in ("", "Library", "Runs", "out/aeneas", "out/written") if (f := top / d / ("/".join(name) + ".lean")).exists()]
    reads = name[:2] == ["Certs", "Run"] or name[0] == "Sets" and name[2] != "Run"
    return [sha256(f.read_bytes()).digest() for f in [file, source, top / ".lake/build/ir" / ("/".join(name) + ".c"), *reads * [Path("out/read", *name[1:2])], *(m == "Run.Lists") * [Path("Runs/Run/lists.json")]]]


parts = dict(zip(rows, ThreadPoolExecutor(8).map(own, rows)))
under = cache(lambda m: sha256(ground + parts[m][0] + " ".join(map(under, rows[m][1])).encode()).hexdigest() if m in rows else m)
print(*sorted(f"{m} {sha256(under(m).encode() + b''.join(parts[m])).hexdigest()}" for m in rows), sep="\n")
