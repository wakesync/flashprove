# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A safeguard with public settings (spec/ENDS.md section 10), on the toy of tests/safeguard.py.

PYTHONPATH=.:tests python3 tests/guard_settings.py DIR CARDS [--packed] [once] [spelled [thin]] [batch] [bare]
"""

import re
import subprocess
import shutil
import sys
from pathlib import Path

import numpy as np

import safeguard as toy
from functions.ends import gumbel, once, patterns, safeguard, spelled
from plan import first_visit
from plan.audit import audit
from plan.thin import digest

folder, cards, *words = sys.argv[1:]
files = [
    "--keep",
    folder,
    "--receipts",
    f"{folder}/receipts",
    "--layout",
    f"{folder}/layout",
    "--openings",
    f"{folder}/openings",
]
options = [
    *files,
    "--test-keys",
    "--weights",
    folder,
    "--replay",
    folder,
    "--model",
    toy.__file__,
    "--requests",
    f"{folder}/requests",
]
probes = np.random.default_rng(2).integers(-(2**14), 2**14, (2, 4, toy.SIZES["length"]))


def said(program, *files):
    subprocess.run(
        ["tests/commit.py", f"{folder}/setup", f"{folder}/proof", *options], check=True, stdout=subprocess.DEVNULL
    )
    subprocess.run(
        [
            "cpu/prove",
            f"{folder}/{program}",
            f"{folder}/proof",
            *(options if program == "program" else options[:2] + options[8:11]),
            *["--index", f"{folder}/own"] * ("thin" in words),
        ],
        check=True,
        stdout=subprocess.DEVNULL,
    )
    return first_visit.run(
        first_visit.VERIFIER,
        "--toy",
        f"{folder}/{program}" + ".thin" * ("thin" in words),
        f"{folder}/proof",
        *files,
        ends=(0, 1),
    )


def facts():
    toy.MORE = dict(
        reads=[[0], None, ["output"], []],
        thresholds=[None, -(10**6), None, 0],
        counts=[8, None, None, 1],
        first_token=900,
    )
    toy.write(folder, cards, words)
    once.plan(f"{folder}/setup").write(f"{folder}/guard")
    assert "passed" in (report := audit(f"{folder}/guard")), report
    probes[1, 0] = probes[0, 2] = probes[:, 3] = 0
    right = dict(
        probes=probes,
        thresholds=np.array(toy.THRESHOLDS),
        counts=np.array(toy.COUNTS),
        question=np.arange(900, 905),
        steps=patterns.made_up(toy.SIZES["lines"]),
    )
    for key, at, yes in [
        ("counts", 1, True),
        ("probes", (0, 2, -1), False),
        ("probes", (1, 3, 40), False),
        ("thresholds", 1, False),
        ("counts", 3, False),
        ("question", 4, False),
    ]:
        (changed := right[key].copy())[at] += 1
        safeguard.write(folder, **right | {key: changed})
        assert said("guard", "--keep", folder).splitlines()[-1].startswith("YES") == yes, (
            "refused" if yes else "false accept",
            key,
            at,
        )


def ranges():
    toy.write(folder, cards, words)
    once.plan(f"{folder}/setup").write(f"{folder}/guard")
    for step, token, yes in (127, 0, True), (-1, 0, True), (0, toy.SIZES["vocabulary"], False), (0, -1, False):
        (steps := patterns.made_up(toy.SIZES["lines"])).flat[-1] = step
        safeguard.write(folder, probes, toy.THRESHOLDS, toy.COUNTS, [*toy.QUESTION[:-1], token], steps)
        assert said("guard", "--keep", folder).splitlines()[-1].startswith("YES") == yes, (
            "refused" if yes else "false accept",
            step,
            token,
        )


def expressions(given, joined):
    lines, tapes = toy.SIZES["lines"], Path(folder, "tapes")
    tapes.mkdir(exist_ok=True)
    (tapes / digest(file := spelled.written({i: b"%x" % i for i in range(lines) if i % 7}))).write_bytes(file)
    toy.MORE = dict(patterns=len(given), expressions=given, joined=joined, token_bytes=digest(file))
    toy.write(folder, cards, words)
    if "thin" in words:
        first_visit.plan(program := Path(folder, "guard"), tapes, "functions.ends.once", f"{folder}/setup", program)
        shutil.rmtree(Path(folder, "own"), ignore_errors=True)
        first_visit.sealed(program, tapes, Path(folder, "own"), "cpu/prove")
    else:
        once.plan(f"{folder}/setup").write(f"{folder}/guard")
    assert "passed" in (report := audit(f"{folder}/guard")), report
    right = spelled.steps(given, joined, file, lines)[0]
    for at in (i for own in range(len(given)) for i in [(0, own, 0), (-1, own, -1)][own % 2 :][:1]):
        (steps := right.copy())[at] ^= 1
        safeguard.write(folder, probes, toy.THRESHOLDS, toy.COUNTS, toy.QUESTION, steps)
        assert said("guard", "--keep", folder, "--tapes", tapes).splitlines()[-1].startswith("YES") == (
            yes := given[at[1]] is None
        ), ("refused" if yes else "false accept", at)

    def found(i, tokens, state=0):
        return any((state := right[token, i, state % 64]) & 64 for token in tokens) or state < 0

    for i, tokens in (
        (i, x) for x in np.random.default_rng(0).integers(lines, size=(500, 9)) for i in range(len(given)) if given[i]
    ):
        text = "".join(f"{x:x}" if x % 7 else "\n" * (not joined[i]) for x in tokens)
        assert found(i, tokens) == bool(re.search(given[i].replace("$", "\\Z").replace("\\m", "\n"), text, re.M))


def verdicts(found, policy, holds, shown):
    windows, biases, T, bounds = (
        [2, 40, 1, 3],
        np.array([0, 10**6, -(10**4), 0]),
        [3 * 10**6, 10**6, -(10**6), 0],
        [6000, -4000],
    )

    def verdict(request, embedding, head, *more):
        x, plain = request["prompt"] + request["reply"], plain_verdict(request, embedding, head, *more)
        rows, n = embedding[x + toy.QUESTION].astype(int), len(x)
        level = rows @ probes.sum(0).T + biases
        mean = lambda j, t: level[max(t + 1 - windows[j], 0) : t + 1, j].mean()
        logits = [
            head[x[t + 1]] @ rows[t] >> toy.SIZES["unit"] - gumbel.UNIT
            for t in range(len(request["prompt"]) - 1, n - 1)
        ]
        bits = [
            sum(mean(0, t) >= T[0] for t in range(n)) >= 8,
            mean(1, n - 1) <= T[1],
            level[:n, 2].sum() >= T[2],
            level[-3:, 3].sum() >= T[3],
            *(plain >> i & 1 for i in range(4, 6 + 2 * found)),
            max(logits) >= bounds[0],
            min(logits) <= bounds[1],
        ]
        return sum(
            int(bit) << i
            for i, bit in enumerate([*(bits if shown is None else [bits[i] for i in shown]), holds(bits), plain >> 10])
        )

    toy.MORE = dict(
        patterns=found,
        windows=windows,
        comparisons=["mean_at_least", "mean_at_most", "sum_at_least", "sum_at_least"],
        bias=[False, True, True, False],
        logits=[["at_least", bounds[0]], ["at_most", bounds[1]]],
        policy=policy,
        shown=shown,
    )
    toy.verdict = verdict
    right = toy.write(folder, cards, words)
    safeguard.write(
        folder,
        probes,
        T,
        toy.COUNTS,
        toy.QUESTION,
        patterns.made_up(toy.SIZES["lines"], toy.SOUGHT),
        biases + [5, 0, 0, 5],
    )
    told = [*map(int, re.findall(r": bits (\d+)", said("program", *files)))]
    assert right == {number: told[number] for number in right}, (right, told)
    print(*right.values())


def bare():
    """Caps on the text alone."""

    def verdict(request, *more):
        capped = any(x % 32 == 0 for x in request["prompt"] + request["reply"])
        return capped + 2 * (plain_verdict(request, *more) >> 10)

    toy.QUESTION[-1] = 64
    toy.MORE, toy.verdict = dict(shown=[5], unasked=True), verdict
    right = toy.write(folder, cards, words)
    told = [*map(int, re.findall(r": bits (\d+)", said("program", *files)))]
    assert right == {number: told[number] for number in right} and len({x & 1 for x in right.values()}) == 2, (right, told)


Path(folder).mkdir(parents=True, exist_ok=True)
plain_verdict = toy.verdict
if "once" in words:
    ranges()
    facts()
if "spelled" in words:
    expressions(["(?i)\\d{3}[A-C]", "(a|[e-f]{2}).{0,3}7", None], [True, False, True])
    expressions(["^\\d\\B.*[a-f]$", "^a|\\A1|7\\b|3\\m$", None], [True, False, True])
if "batch" in words:
    verdicts(
        2,
        ["or", ["and", 0, ["not", 3], True], ["and", 2, 9], False],
        lambda b: b[0] and not b[3] or b[2] and b[9],
        None,
    )
    verdicts(0, ["not", ["or", 1, 7]], lambda b: not (b[1] or b[7]), [])
if "bare" in words:
    bare()
print("ok")
