# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The audit refuses a long program once a step of spec/LONG.md is planned wrongly in a way that an honest yes wouldn't show.

python3 tests/long/far.py D layers=2; PYTHONPATH=. python3 tests/long/long_faults.py D/program
"""

import json
import os
import re
import sys
from tempfile import NamedTemporaryFile

from plan.audit import audit


def found(pattern):
    return [
        x
        for x in lines[1:]
        if x["op"] != "buf" and re.search(pattern, json.dumps(x, separators=(",", ":")).replace('"', ""))
    ]


def terms(key):
    return [
        t
        for x in found("op:(gather|bitfold|bitweigh),")
        for root in x.get("roots", [x])
        for t in root["terms"]
        if key in t
    ]


def zero(views, d):
    for view in views:
        view["s"][d] = 0


def constant(view):
    return found(f"op:const.*out:{view['b']},")[0]["data"]


def swap_trees():
    (a, _, b, *_), [(c, d, *_), *_] = found("op:foldcommit"), [x["trees"] for x in found("op:foldopen")]
    a["in"], b["in"], c["in"], d["in"] = b["in"], a["in"], d["in"], c["in"]
    for t in (t for t in terms("folds") if a["tree"] in t["folds"]):
        t["folds"][:2] = t["folds"][1::-1]


def share_roots():
    a, b = (x["summands"][0]["in"] for x in found("op:sumcheck.*starts.*?in:..b:coins")[:2])
    for i in 0, 1, 4:
        b[i]["b"] = a[i]["b"]


def shorten(j):
    s = found("op:sumcheck.*tables,")[0]
    s["summands"][j]["dims"][1]["n"] -= 8
    found(f"tables.*in:..b:{s['coef']['b']},o:{j}")[0]["dims"][0] -= 8


def after(line, *more):
    lines[lines.index(line) + 1 : lines.index(line) + 1] = [{"who": "pv", "tag": line["tag"]} | x for x in more]


def copied(name, n, to):
    return {"op": "copy", "dims": [n], "out": {"b": name, "o": to, "s": [1]}, "in": {"b": name, "s": [1]}}


def renamed(old, new):
    lines[1:] = [
        x if x["op"] in ("buf", "coins") else json.loads(json.dumps(x).replace(f'"{old}"', f'"{new}"'))
        for x in lines[1:]
    ]


def one_class():
    x, power = lines[(i := lines.index(found("op:exponents")[11])) : i + 2]
    x["n"], power["dims"] = 1, [2]
    for key in "out", "base", "in":
        del power[key]["s"][0]


def listed_rounds():
    after(
        found("op:foldweigh")[1],
        {"op": "buf", "name": "m", "kind": "list", "n": 16},
        {"op": "const", "out": "m", "data": [0, *[1] * 14, 15]},
    )
    for view in (x["base"] for x in on_z()):
        view.update(ls=4, l={"b": "m", "s": [s // 4 for s in view["s"]]}, s=[0] * len(view["s"]))


def zero_roots():
    after(
        x := found("op:coins.*starts")[6],
        {"op": "buf", "name": "none", "kind": "g127", "n": 1},
        {"op": "const", "out": "none", "data": [0]},
    )
    renamed(x["out"], "none")


def old_end():
    sizes = {x["name"]: x.get("n") for x in lines[1:] if x["op"] == "buf" and not x.get("each")}
    renamed(
        found("op:coins.*finish/binary,")[1]["out"],
        max((x["out"] for x in found("op:coins.*finish/open")), key=lambda name: sizes.get(name, 0)),
    )


def wiped(x):
    return x | {"dims": [x["dims"][0], 8], "out": x["out"] | {"o": 112}, "in": [], "scale": 0}


on_M = lambda: found("finish/binary,dims:.64,128.,out:.b:weights[.0-9]*,o:8192")
on_z = lambda: found("op:power,who:pv,tag:run/tables.*base:.b:z")
on_rows = lambda: found("ends,dims.*out:.b:weights.*scale:-1")
FAULTS = {
    "a client ignores the mark": lambda: [x.pop("marked") for x in lines[1:] if x["op"] == "input"],
    "a round commits the next round's table": swap_trees,
    "all rounds read one z": lambda: zero((x["base"] for x in on_z()), 0),
    "a push reads another's z": lambda: [x["base"].pop("o") for x in on_z()[3:5]],
    "phi reads a later z": lambda: on_z()[5]["base"].update(o=4),
    "z has 64 bits": lambda: zero((x["in"] for x in found("op:power.*rounds/work,dims:.2,2")), 1),
    "two labels share an exponent": lambda: constant(on_z()[1]["in"]).__setitem__(5, constant(on_z()[1]["in"])[4]),
    "some labels lack their factor": lambda: shorten(2),
    "some labels lack their 1": lambda: shorten(1),
    "a term on a table is lost": lambda: lines.remove(found("tables.*in:..b:coef[.0-9]*,o:2")[0]),
    "the bases are one": lambda: zero([found("op:power.*starts,dims:.3,2.")[0]["in"]], 0),
    "rows share a shift": lambda: zero([found("op:index.*out:.b:moved")[1]["in"][0]["view"]], 1),
    "trials share a shift": lambda: zero([found("op:index.*out:.b:moved")[0]["in"][0]["view"]], 0),
    "a row falls in one bucket": lambda: zero(found("op:index.*out:.b:moved")[1:], 2),
    "items share their bits": lambda: zero(
        (y["l"] for x in found("op:sum,who:pv.*l:.b:flips") for y in x["in"] if "l" in y), 2
    ),
    "places share a line": lambda: found("sums,dims:.256.,out:.b:weights")[0]["in"][0].update(c=0),
    "two lots share their roots' coins": share_roots,
    "the halves of e share a coin": lambda: zero((x["in"][1] for x in on_rows()), 1),
    "two lots share a page's coin": lambda: on_rows()[1]["in"][2].update(o=on_rows()[0]["in"][2]["o"]),
    "items share a coin": lambda: zero([found("ends,dims:.64.,out:.b:t.*coins.*coins")[0]["in"][1]], 0),
    "S' has 128 bits modulo p": lambda: found("op:const.*ends.*8388608,0,0")[0].update(data=[2**i for i in range(32)]),
    "a high bit has another base": lambda: found("op:const.*ends.*data:.1701411")[0]["data"].__setitem__(-1, 1),
    "the switch drops high bits": lambda: found("op:eq.*switch,.*n:128")[0].update(n=112),
    "some sums meet no power rule": lambda: [
        t.update(count=40) for t in terms("len") if (t["count"], t["len"]) == (48, 2)
    ],
    "two sets of trees share weights": lambda: found("op:foldweigh")[1].update(first=found("op:foldweigh")[0]["first"]),
    "pads have no term": lambda: [t.update(count=0) for t in terms("folds") if t["from"] == 352],
    "pads count as coins": lambda: [t.update({"from": 320}) for t in terms("folds") if t["from"] == 352],
    "trees have no weights": lambda: lines.remove(found("op:foldweigh")[1]),
    "t is written again": lambda: after(x := found("op:exponents")[11], copied(x["out"]["b"], 2, x["out"]["o"])),
    "a base's logarithm is written again": lambda: after(x := found("op:exponents")[0], copied(x["out"]["b"], 2, 2)),
    "shifts are written again": lambda: after(x := found("op:draw")[0], copied(x["out"], 32, 32)),
    "buckets are written again": lambda: after(
        x := found("op:index,who:pv.*view:.b:moved")[1], copied(x["out"]["b"], 16, 16)
    ),
    "a constant is written again": lambda: after(
        x := found("op:const.*ends.*data:.1701411")[0], copied(x["out"], 8, 112)
    ),
    "a round has no coin for classes": one_class,
    "rounds in the middle read one z": listed_rounds,
    "roots weigh 0": zero_roots,
    "halves and items share coins": lambda: [
        x["in"].__setitem__(1, {"b": found("op:coins.*ends")[2]["out"], "s": x["in"][1]["s"]}) for x in on_rows()
    ],
    "a power rule drops high bits": lambda: after(x := found("ends,dims:.2,120.,out:.b:weights")[0], wiped(x)),
    "the high bits of S' have no claim": lambda: lines.remove(
        found(found("ends,dims.*out:.b:theta")[1]["out"]["b"] + ",")[-1]
    ),
    "c loses its high bits": lambda: after(x := found("switch,dims:.128,128.*eq")[0], wiped(x)),
    "c is short": lambda: found("switch,dims:.128,128.*eq")[0].update(dims=[128, 112]),
    "M's high bits aren't counted": lambda: on_M()[0].update(dims=[64, 112]),
    "eta misses M's high bits": lambda: on_M()[1].update(dims=[64, 112]),
    "G's end has old coins": old_end,
    "far keys have no claim": lambda: found("op:copy,who:pv,tag:held,.*coef")[1].update(
        {"in": {"b": found("op:const,who:pv.*data:.0,1.}")[0]["out"], "s": [0]}}
    ),
    "K leaves out far rows": lambda: [
        *map(
            lines.remove,
            found("sum,who:pv.*b:{b},o:{},".format((k := found("who:c.*dims:.2.,")[0]["in"][1])["o"] + 1, **k)),
        )
    ],
}

assert "passed" in (report := audit(sys.argv[1])), report
missed = 0
for name, plant in (x for x in FAULTS.items() if re.search(os.environ.get("ONLY", ""), x[0])):
    lines = [*map(json.loads, open(sys.argv[1]))]
    plant()
    with NamedTemporaryFile("w") as file:
        file.write("\n".join(map(json.dumps, lines)))
        file.flush()
        print(f"{name}: {(report := audit(file.name))}", flush=True)
    missed += "AssertionError" not in report
sys.exit(f"{missed} were missed" if missed else 0)
