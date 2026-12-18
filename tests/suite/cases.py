# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tests of tests/ that compare the provers under the test keys, with the CPU's part kept in out/.

    python3 tests/suite/cases.py ops|late_ops|ops_long|binary|folded [its options]
    python3 tests/suite/cases.py FUNCTION|noise PLANNER WORD ...   all programs that it writes for tests/prove.py in the folder @
    python3 tests/suite/cases.py ahead COMMAND ...   runs it once on the folder @, and prints that

Cases of single instructions share programs where they can, since a start takes seconds. ops_long gets works of up to 25 bits.
"""

import os
import random
import shutil
import sys
from functools import partial
from importlib import import_module
from multiprocessing import Pool
from pathlib import Path

import gpus
from cards import SERVED, SMALL
from toys import CPU, ONE, ROOT, anew, digest, kept, kit, run
import ops

name, *words = sys.argv[1:] or sys.exit(__doc__)
told = [f"{x}={os.environ[x]}" for x in ("CELLS", "FAR", "JOIN", "DEALT", "FEW") if x in os.environ]  # for menu.py
top = ROOT / "out/suite/cases" / f"{name}.{digest(name, *words, *told)[:8]}"


def prove(p, folder, command, name, *more, usual=ops.prove):
    if name != "cpu":
        return usual(p, folder, command, name, *more)
    own = lambda _: (found := usual(p, folder, command, name, *more)) and sys.exit(str(found))
    kept(folder / "cpu.keep", own, CPU, *(folder / x for x in ("program", *["setup"] * bool(p.setup), *p.files)))
    return []


def test_more_work(p):
    [p.op("work", bits=x) for x in (22, 23, 24, 2, 25, 23)]


def joined(tests, p):
    for test in tests:
        vars(p).pop("kinds", None), getattr(p, "draw_prime", int)(), test(p)


def grouped(module):
    alone, rest = {}, [test_more_work] * (name == "ops_long")
    for key, test in vars(module).items():
        if key.startswith("test_") and not (key == "test_units" and "--junk" in words):  # Only the CPU fills dead runs.
            head = repr((p := module.Program(key[5:], 2)).lines[0])
            test(p)
            if p.setup or head != repr(p.lines[0]) or any(x.get("op") in ("batch", "check") for x in p.lines):
                alone[key] = test
            else:
                rest.append(test)
    n = len(rest) // 8 + 1
    return alone | {"test_" + "+".join(x.__name__[5:] for x in rest[i::n]): partial(joined, rest[i::n]) for i in range(n)}


def one(job):
    random.seed(0)
    sys.argv[1:] = *job, *words, "--dir", str(top), *["--prover", gpus.__file__] * cards
    try:
        return main()
    except SystemExit as why:
        return print(job, why) or True


def ahead(*command, then=int):
    sources = kit.grounds({}, partial(int)), CPU, *sorted(ROOT.glob("cpu/*.py")), *(Path(x) for x in command if x.startswith("tests/"))
    kept(top, lambda _: (run(*(x.replace("@", str(top)) for x in command)), then()), *sources)


cards = "AHEAD" not in os.environ and bool(gpus.present())
kit.settle()
if name == "ahead":
    ahead(*words), print(top)
elif "@" in "".join(words):
    home = top / words[2] if name == "menu" else top
    each, model = partial(run, sys.executable, "tests/prove.py", home), [*ROOT.glob(f"functions/{name}/model.py")]
    asked = lambda: (home / "requests").exists() or (home / "requests").write_text(ONE)
    ahead(sys.executable, *words, then=lambda: asked() and each(top / "cpu", CPU, *["--model"] * len(model), *model))
    if cards:
        each(out := anew(top / "cards"), gpus.__file__, *SMALL)
        more = "--test-keys", "--keep", out / "keep", "--weights", home, "--requests", home / "requests", "--wipe", "1", "--redraw", "1"
        run(gpus.__file__, home / "program", out / "row%", *more, *(x for x in SERVED if model or x != "--pin"), *SMALL, "--late", "--sleeps", "--batches", "-", input="\n\nsleep\n\n\n")
        pairs = [(x, out / x.relative_to(top / "cpu")) for x in top.glob("cpu/**/*") if x.is_file()]
        pairs += ((top / "cpu/batch.proof", out / f"row{i}") for i in range(4))
        if odd := [str(y) for x, y in pairs if x.read_bytes() != y.read_bytes()]:
            sys.exit(f"DIFFERENT: {odd}")
        print(len(pairs), "files alike"), shutil.rmtree(out)
else:
    ops.prove, module = prove, import_module(name)
    if "ops" in name:
        main = partial(ops.main, module.Program, tests := grouped(module))
    else:
        more = dict(folder=name, size=40, trees=35, log_rate=2, t=5, work=2) if name == "folded" else {}
        main, tests = partial(import_module("binary").main, module.program, **more), [""]
        sys.modules["binary"].prove = prove
    with Pool(6) as pool:
        any(pool.map(one, [[*x[5:].split(), "--cards", n] for x in tests for n in "128"[: 1 if "--cards" in words else 3]], 1)) and sys.exit(1)
cards or sys.exit("not run without GPUs")
