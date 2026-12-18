# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The prover's own file: the same proof, planned for the cards' memory (spec/LONG.md).

python3 -m plan.long.own PROGRAM    tests PROGRAM.own
"""

import json
import re
import sys
from collections import Counter
from pathlib import Path

from plan.early_rows import MOVABLE, fetch_sooner, start_sooner
from plan.long.packed import MARGIN, packed
from plan.memory import kept_apart
from plan.program import Buffer
from plan.remake import with_recipes
from plan.thin import digest

FETCH_COST = 60  # of fetching large weights again, as a last resort
OWN = "planes", "twice"  # keys of lanes that only the prover reads


def lines(p, sizes):
    def new(kind, name, n):
        return Buffer(f"{name}.{p.label()}", kind, n, True)

    out, unpacked = packed(p.assign(), sizes, new)
    slots = {line.fields["out"]: line.fields["slots"] for line in out if line.op == "matrix"}
    for line in (line for line in out if line.op == "sums"):
        line.fields["slots"] = slots[line.fields["matrix"]]
    last = {b: line.tag for line in out for b in line.reads["p"]}
    for line in (
        line
        for line in out
        if p.away and line.op == "commit" and "/tick/" in line.tag and last.get(line.writes[0], "").startswith("finish")
    ):
        line.fields["away"] = True
    fetched = {
        line.writes[0]: (line, FETCH_COST)
        for line in out
        if line.fields.get("name") == "fetch" and not line.fields.get("late") and line.writes[0].n >> 28
    }
    out = with_recipes(
        out,
        fetched | unpacked | p.recipes,
        p.cards,
        p.room - MARGIN * bool(unpacked) - kept_apart(out),
        p.thrifty,
        *p.lean,
        nearest=p.nearest,
        stubborn=True,
    )
    return fetch_sooner(start_sooner(out, p.sooner, p.long_read))


def write(p, path, sizes):
    public = p.header
    of = {"plan": digest(data := Path(path).read_bytes())}  # With the kernel's schedule the header has a plan already.
    failed = {key: x for key, x in json.loads(data.partition(b"\n")[0]).items() if key == "uncertified"}
    p.header = (
        public
        | failed
        | ({} if "plan" in public else of)
        | {"config": public["config"] | ({"of": of} if "plan" in public else {})}
    )
    p.packed_sizes = sizes or {}
    p.write(f"{path}.own")
    p.header, p.packed_sizes = public, None
    if "tape" in public:
        follow(path, digest)
    assert same_proof(path, f"{path}.own"), "the prover's own file would write another proof"


def follow(public, digest):
    """The prover's own file takes the numbers of strings and the header from a program with a tape."""
    data = Path(public).read_bytes()
    starts = tuple(
        f'{{"op":"{op}"' for op in ("coins", "coinbits", "bytes", "draw", "open", "bitopen", "handover")
    )  # With a schedule all of them have new numbers.
    named = lambda x: (x["op"], str(x.get("out") or x.get("tree") or x.get("trees")))
    header, *lines = (
        json.loads(row) for i, row in enumerate(data.decode().splitlines()) if not i or row.startswith(starts)
    )
    new = {named(x): {key: x[key] for key in ("first",) if key in x} for x in lines}
    with open(f"{public}.own") as file:
        config, rows = json.loads(next(file))["config"] | {"of": {"plan": digest(data)}}, [*file]
    with open(f"{public}.part", "w") as file:
        file.write(json.dumps(header | {"config": config}, separators=(",", ":")) + "\n")
        for row in rows:
            if '"~r"' in row or row.startswith(starts):
                x = {key: y for key, y in json.loads(row).items() if key[0] != "~"}
                row = json.dumps(x | new.get(named(x), {}), separators=(",", ":")) + "\n"
            file.write(row)
    Path(f"{public}.part").replace(f"{public}.own")


def same_proof(public, own):
    """Whether two files agree in the verifier's lines, in all lines on secret streams, and in the order of what meets the transcript."""

    def essence(path):
        ordered, others = [], Counter()
        for text in list(open(path))[1:]:
            line = json.loads(re.sub(r'(\.\d+)_\d+"', r'\1"', text))
            if line["op"] in ("buf", "feed") or not ("v" in line["who"] or '"random.' in text):
                continue
            if line["op"] == "lanes":
                line = {key: x for key, x in line.items() if key not in OWN} | {
                    "tables": [{key: x for key, x in t.items() if key not in OWN} for t in line["tables"]]
                }
            line.pop("away", None), line.pop("clear", None), [
                line.pop(key, None) for key in ("slots", "lean") if line["op"] == "sums"
            ]
            if (
                line["op"] in MOVABLE or line["op"] == "gram" and "v" not in line["who"]
            ):  # It reads planes, and takes no stream.
                others[json.dumps(line)] += 1
            else:
                ordered.append(line)
        return ordered, others

    return essence(public) == essence(own)


if __name__ == "__main__":
    from plan.audit import audit

    public, own = sys.argv[1], f"{sys.argv[1]}.own"
    told, mine = (json.loads(next(open(path))) for path in (public, own))
    mine["config"].pop("of", None)
    if {"plan": digest(Path(public).read_bytes())} | told != mine or not same_proof(public, own):
        sys.exit(f"{own} would write another proof")
    if "FAILS" in (report := audit(own)):
        sys.exit(report)
