# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Two plans' twins pass on one root, and fail if one of its entries differs. The audit refuses a twin that compares less.

python3 tests/twin.py DIR [CARDS] [PROVER]
"""

import json
import os
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(ROOT := Path(__file__).resolve().parent.parent))
from plan import first_visit, link, master, thin, twin
from plan.audit import audit
from plan.function import Function, axes

out, cards, prover = (
    Path(sys.argv[1]).resolve(),
    int(sys.argv[2]) if sys.argv[2:] else 2,
    ROOT / (sys.argv[3] if sys.argv[3:] else "cpu/prove"),
)
BOTH = {"layers": {"long": (40, 320), "short": (2, 32)}, "ends": {"long": (3, 160)}}
PLANS = {
    "a": ({}, {}),
    "b": ({"turns": {"x": (2, 32)}, "more": {"x": (1, 64)}}, dict(weight_cosets=2, weight_rate_bits=1)),
}


def prove(program, keep, *more):
    first_visit.run(
        prover,
        program,
        proof := keep / f"{program.stem}.proof",
        "--keep",
        keep,
        "--weights",
        out / "weights",
        "--test-keys",
        *more,
    )
    return proof


def commit(keep, *programs):
    (keep / "master").mkdir(parents=True)
    for program, folder in zip(programs, (keep / "master", keep, keep)):
        prove(program, folder)


def said(home, root):
    proof = prove(
        program := home / "twin.jsonl",
        home / "keep",
        "--second",
        root,
        "--requests",
        out / "requests",
        "--openings",
        out / "opening",
    )
    heads = [
        word
        for stack, x, tie in (("weights", home / "keep", "link"), ("safeguard", root, "root"))
        for word in ("--head", f"{stack}={x}/{tie}.proof", "--names", f"{stack}={x}/public/{stack}.names")
    ]
    runs = [
        (first_visit.VERIFIER, f"{home / name}.jsonl{ending}", *more, "--toy")
        for ending in ("", ".thin")
        for name, more in (("root", [root / "root.proof"]), ("twin", [proof, *heads, "--openings", out / "opening"]))
    ]
    return "".join("YN??"[subprocess.run(words, stdout=subprocess.DEVNULL).returncode] for words in runs)


for tree, tensors in (BOTH | PLANS["b"][0]).items():
    (out / "weights" / tree).mkdir(parents=True)
    for key, (rows, length) in tensors.items():
        (out / "weights" / tree / key).write_bytes(os.urandom(cards * rows * length))
shutil.copytree(out / "weights", out / "other")
(out / "weights/other").symlink_to(out / "other")
(out / "requests").write_text('{"seed": "%064d", "temperature": 0, "prompt": [1], "reply": [2]}\n' % 0)
for name, (apart, settings) in PLANS.items():
    F = Function("test", cards, weight_running=2048 * cards - 256, **settings)
    F.program.header["model"] = name
    for tree, tensors in (BOTH | apart).items():
        F.weights(
            tree, {key: ((F.card, axes(line=rows)), axes(entry=length), 1) for key, (rows, length) in tensors.items()}
        )
    (home := out / name / "0").mkdir(parents=True)
    for path in home.with_name("setup.jsonl"), home / "setup.jsonl":
        F.setup().write(path)
    link.plan(path, thin=True).write(home / "link.jsonl")
    thin.write(home / "link.jsonl")
    commit(home / "keep", master.write(path, home / "master.jsonl"), path, home / "link.jsonl")
    twin.write(out / name, "0", [*apart], "other/")
    assert "passed" in audit(home / "twin.jsonl")
for i, file in enumerate([None, *(out / "other" / tree / key for tree in BOTH for key in BOTH[tree])]):
    file and file.write_bytes((old := file.read_bytes())[:-1] + bytes([old[-1] ^ 1]))
    commit(root := out / f"root{i}", *(home / f"root{x}.jsonl" for x in (".master", ".setup", "")))
    assert {said(out / name / "0", root) for name in PLANS} == {"YNYN" if file else "YYYY"}, (
        "false accept" if file else "refused"
    )
    file and file.write_bytes(old)

header, *lines = map(json.loads, (home / "twin.jsonl").open())
joins = [
    x
    for x in lines
    if x["op"] == "sum" and x["in"] and x["in"][-1]["b"].startswith("powers") and x["out"]["b"].startswith("weights.")
]
tests = [x for x in lines if x["op"] == "sum" and x["out"]["b"].startswith("phi.") and len(x["in"]) == 3]
for x, fault in (
    (joins[4]["out"], {"o": 1}),
    (joins[2]["out"], joins[0]["out"]),
    (tests[4]["in"][1], tests[5]["in"][1]),
    (header, {"safeguard": "root: b"}),
):
    old = dict(x)
    x.update(fault)
    (wrong := out / "wrong.jsonl").write_text("".join(json.dumps(y) + "\n" for y in (header, *lines)))
    assert "FAILS" in (report := audit(wrong)), report
    x.clear(), x.update(old)
early, later = [i for i, x in enumerate(lines) if x["op"] == "commit"][:2]
lines.insert(later - 1, lines.pop(early))
wrong.write_text("".join(json.dumps(y) + "\n" for y in (header, *lines)))
assert "twins fold apart" in audit(wrong)
print("ok")
