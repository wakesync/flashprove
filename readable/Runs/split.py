# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""split.py CERTIFICATES.xz LADDER: cuts the certificates of the listed matrices into data/, and writes the files that check them."""
import lzma, re, sys
from pathlib import Path

words, at = lzma.open(sys.argv[1], "rt").read().split(), 0
sys.setrecursionlimit(10**5)


def take(n):
    global at
    at += n
    return words[at - n : at]


def many(f):
    return [f() for _ in range(int(take(1)[0]))]


def tree():
    [k] = take(1)
    return [k] + (take(2) + tree() + tree() if k == "n" else take(k == "l"))


def put(x):
    return " ".join(map(put, x)) if isinstance(x, tuple) else " ".join([str(len(x)), *map(put, x)]) if isinstance(x, list) else x


one = lambda: take(1)[0]
tables = many(lambda: (*take(6), many(one)))
box = lambda: (*take(6), *tree(), many(lambda: (*take(11), many(lambda: take(7)))), many(lambda: tuple(take(9))))
far = many(lambda: (*take(12), many(lambda: (*take(3), many(one), many(one))), *tree(), many(box)))
ladder = [x.split(", ") for x in re.findall(r"\[((?:\d+, ){8}\d+)\]", Path(sys.argv[2]).read_text())]
hashed = lambda f: 16 - (int(f[10]) >> 32)
lines = [next(f for f in far if [*f[:2], *f[4:10]] == x[:8] and hashed(f) == v) for x in ladder for v in (16, int(x[8]))]
runs = [r for f in lines for b in f[-1] for d in b[-2] for r in d[-1]]
used = {i: str(n) for n, i in enumerate(sorted({r[k] for r in runs for k in (2, 3)}, key=int))}
Path("data").mkdir(exist_ok=True), Path("Certs/Run").mkdir(parents=True, exist_ok=True)
head, firsts, work = "-- Written by split.py.\n", [0], 0
for n, i in enumerate(used):
    work += len(tables[int(i)][6]) ** 2
    if work > 100000:
        firsts, work = firsts + [n], 0
for a, b in zip(firsts, firsts[1:] + [len(used)]):
    Path(f"data/tables{a}").write_text(put([tables[int(i)] for i in list(used)[a:b]]) + " 0 0\n")
    Path(f"Certs/Run/Tables{a}.lean").write_text(f"{head}import Certs.Line\ntables {a}\n")
Path("Certs/Run/Tables.lean").write_text(head + "".join(f"import Certs.Run.Tables{a}\n" for a in firsts))
said = []
for n, f in enumerate(lines):
    assert all(x.isascii() and x.isdigit() for x in f[:12])
    for d in (d for b in f[-1] for d in b[-2]):
        d[-1][:] = [(*r[:2], used[r[2]], used[r[3]], *r[4:]) for r in d[-1]]
    Path(f"data/line{n}").write_text(f"0 {put([f])} 0\n")
    said.append("⟨⟨{}, {}, {}, {}, ({}, {}), ({}, {}), ({}, {})⟩, ".format(*f) + f"{int(f[10]) % 2**32}, {f[11]}, {hashed(f)}⟩")
    Path(f"Certs/Run/Line{n}.lean").write_text(f"{head}import Certs.Run.Tables\nset_option maxHeartbeats 0\ntheorem Certs.line{n} : Certs.Line.Holds {said[-1]} := certificate% {n}\n")
proof = "".join(f"all_cons _ _ _ line{n} <| " for n in range(len(said)))
Path("Certs/Lines.lean").write_text(head + "".join(f"import Certs.Run.Line{n}\n" for n in range(len(said))) + "namespace Certs\ndef lines : List Line := [\n  "
    + ",\n  ".join(said) + f"]\ntheorem lines_hold : ∀ r ∈ lines, r.Holds :=\n  {proof}all_nil _\nend Certs\n")
print(len(used), len(firsts), len(lines), len(runs))
