# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's eval against the reference, bit for bit, on the passes that the reference's tests hold to the planned programs.

    python3 tests/lean_eval.py keep DIR TEST [ARGUMENT ...]     runs one of tests/reference_*.py, and keeps its members and passes (DIR under out/)
    python3 tests/lean_eval.py same KLE DIR ...                 the members fit their texts, or break a require line in both; and taps, logits and saturations are equal
"""

import json
import runpy
import subprocess
import sys
from fractions import Fraction
from pathlib import Path
from time import time

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
from reference import lean, member
from statement import budgets, spec


def keep(top, test, *more):
    out, specs, kept = Path(top) / ".".join([Path(test).stem.removeprefix("reference_"), *more]).replace(":", "-"), {}, []

    def filled(s, opening, old=member.member):
        specs[id(m)] = (m := old(s, opening)), s
        return m

    def run(m, tokens, old=member.run):
        found, folder, s = old(m, tokens), out / f"{id(m):x}", specs.setdefault(id(m), (m, None))[1]
        folder.exists() or lean.laid(folder, m, s and s._replace(blocks=()), s.files if s else {})
        taps = [np.asarray(getattr(x, "exact", x)) for x in found.taps[: len(m["layers"])] + found.taps[-1:]]
        flags = found.capped | (False if found.clamped is None else found.clamped & (np.arange(len(tokens)) > 0))
        kept.append((folder / f"{len(kept)}.pass", [tokens, flags, found.logits(np.arange(len(tokens))), *taps]))
        return found

    def case(given, old=subprocess.run, **named):
        return old([given[0], __file__, "keep", top, *given[1:]] if given[:2] == [sys.executable, test] else given, **named)

    member.member, member.run, subprocess.run, sys.argv = filled, run, case, [test, *more]
    try:
        runpy.run_path(test, run_name="__main__")
    except SystemExit as end:
        end.code and sys.exit(end.code)
    for path, x in kept:
        path.write_text(json.dumps([np.asarray(y).tolist() for y in x], default=str))


def differs(name, ours, due):
    if ours.shape != due.shape:
        return [f"{name}: shapes {ours.shape}, {due.shape}"]
    wrong = np.argwhere(ours != due)
    return [f"{name}: {len(wrong)} of {due.size} differ, first at {wrong[0]}: Lean {ours[*wrong[0]]}, due {due[*wrong[0]]}"] if len(wrong) else []


def over(folder):
    """Whether the member breaks a require line, as some of the tests' do."""
    node = lambda x: ("node", x["is"], tuple((key, node(y)) for key, y in x.items())) if type(x) is dict and "is" in x else x
    m, s = json.loads((folder / "member.json").read_text()), spec.whole((folder / "spec").read_text())
    lines = [y for x in s.families if spec.get(x.fields, "numerics") == m["is"] for y in x.requires] + [*s.requires]
    return any(budgets.passed(m["is"], m["d_model"], [budgets.sizes(map(node, x)) for x in m["layers"]] if lines else (), spec.depth(s), lines))


def compared(program, path):
    (tokens, *due), began = json.loads(path.read_text()), time()
    due = [*map(np.vectorize(Fraction, otypes=[object]), (np.array(x, object) for x in due))]
    try:
        found = [*lean.said(program, path.parent, "/dev/null")] if path.with_name("spec").exists() else ["no text"]
        found = found or ["text: Lean takes what breaks a require line"] * over(path.parent)
    except ValueError as why:
        found = [f"text: {why}"] * (not ("a require line" in str(why) and over(path.parent)))
    taps, logits, flags = lean.passed(program, path.parent, tokens)
    found += [y for i, x in enumerate(zip(taps, due[2:], strict=True)) for y in differs(f"tap {i}", *x)][:1]
    found += differs("logits", logits, due[1]) + differs("saturation", flags, due[0])
    print(path.parent.parent.name, path.stem, f"{len(tokens)} tokens, {time() - began:.0f} s:", "; ".join(found) or "equal", flush=True)
    return not found


def same(program, *given):
    paths = [y for x in map(Path, given) for y in ([x] if x.is_file() else sorted(x.rglob("*.pass")))]
    sys.exit(not (paths and all([compared(program, x) for x in paths])))


if __name__ == "__main__":
    dict(keep=keep, same=same)[sys.argv[1]](*sys.argv[2:])
