# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Plans a toy with schedule and plans, proves it on the CPU and asks the kernel's programs, which lie in the folder KL.

[CONFIG=JSON] python3 tests/kernel.py KL CARDS
    toy:LAYERS|ints:LAYERS|late:LARGEST|exact:WEIGHTS|hybrid:BLOCKS|safeguard:[packed]|coded|tiled:3350|pages:LAYERS|class:MODEL|planes:LAYERS|chain:LAYERS|far:WEIGHTS [KEY=JSON ...] [--dry]
    [cells] [packed] [chats | stated | judge] [--format | --thin]
"""

import json
import os
import re
import runpy
import shutil
import subprocess
import sys
from contextlib import suppress
from pathlib import Path
from types import SimpleNamespace

import numpy as np

import toy  # first, since it finds the planner
import coded
import exact
import ints
import late
import menu
import row
import safeguard
from plan import first_visit, thin
from plan.moves.kernel import tools
from told import told


def planned(name, kl, cards, function, words):
    """Returns the folder of the programs, and by the prover's folder its options."""
    cards, (kind, _, number), more = (
        int(cards),
        function.partition(":"),
        {key: json.loads(x) for key, x in (w.split("=") for w in words if "=" in w)},
    )
    settings = toy.KERNEL | dict(moves="plans") | more
    out = Path("out", "-".join([name, *re.findall(r"\w+", " ".join(sys.argv[2:]))]))
    shutil.rmtree(out, ignore_errors=True)
    out.mkdir(parents=True)
    options = ["--model", f"tests/{kind}.py"]
    if kind == "toy":
        F = toy.Toy(dict(cards=cards, layers=int(number), kernel=True, sizes=toy.SMALL), **settings).F
        coded.write_weights(F, out)
        F.finish(out / "program", setup=out / "setup")
    elif kind == "late":
        sys.modules["plan.advice"].LONGEST = 1
        F = late.Toy(cards, bool(int(number)), True, late_masks=256, **more).F
        late.write_weights(out, int(number))
        F.finish(out / "program", setup=out / "setup")
    elif kind == "hybrid":
        import hybrid

        config = (
            hybrid.SMALL
            | dict(
                cards=cards,
                kinds=["M*GE"],
                idle=True,
                tenants=True,
                experts=cards,
                ends=dict(lines=2048, at_once=1),
                model=dict(blocks=number, vocabulary=300),
            )
            | json.loads(os.environ.get("CONFIG", "{}"))
        )
        hybrid.write_weights(config, out, exact.KINDS["usual"])
        given, options = dict(moves="plans", few_roots=True, sides=2, late_masks=2048) | more, [
            "--model",
            "functions/hybrid/model.py",
        ]
        formed = lambda **thin: hybrid.Once(config, **given, **thin).run()
        (
            formed().finish(out / "program")
            if "--once" in words
            else hybrid.Hybrid(config, **given).run().finish(out / "program", setup=out / "setup")
        )
    elif kind == "exact":
        config = (
            exact.SMALL
            | json.loads(os.environ.get("CONFIG", "{}"))
            | dict(
                cards=cards,
                layers=1,
                experts=2,
                everywhere=True,
                ends=dict(lines=256, at_once=4),
                safeguard=dict(clear=9, question=3),
            )
        )
        exact.write_weights(config, out, exact.KINDS[number])
        F, options = exact.Exact(
            config, **dict(few_roots=True, sides=2, moves="plans", late_masks=2048) | more
        ).run(), ["--model", "functions/exact/model.py"]
        F.finish(out / "program", setup=out / "setup")
        formed = lambda **thin: exact.Once(config, **dict(few_roots=True, sides=2, moves="plans") | more | thin).run()
    elif kind == "planes":
        sys.path.append("tests/long")
        formed = (
            __import__("long_moves")
            .toy(out, cards, layers=int(number), one_time=False, **dict(moves="plans") | more)
            .ranges
        )
        options = ["--model", "functions/ints/model.py"]
    elif kind == "chain":
        sys.path.append("tests/long")
        os.environ["LAYERS_SPANS"] = f"{number} 1"
        (out / "w").mkdir()
        np.arange(1024, dtype=np.uint16).tofile(out / "w/first")
        __import__("chain_moves").Toy(cards, False, kernel="plans", **dict(late_masks=512) | more).F.finish(
            out / "program", setup=out / "setup"
        )
        options = ["--model", "tests/long/chain_moves.py"]
    elif kind == "coded":
        coded.write_weights(F := coded.Coded(cards, True).F, out)
        F.finish(out / "program", setup=out / "setup")
    elif kind == "ints":
        shape, slots, positions = ints.SIZES["small"]
        made_up = ints.narrow(ints.made_up_settings(shape, int(number)))
        ints.write_weights(
            out,
            made_up := ints.with_cells(made_up) if "cells" in words else made_up,
            cards * slots,
            25 if (guarded := {"chats", "stated", "judge"} & {*words}) else positions,
        )
        for name in guarded:  # as in tests/row.py
            settings |= dict(safeguard=(guard := row.TOYS[name][0]["safeguard"]), packed="packed" in words)
            n = len(guard.get("pools", "1"))
            ints.safeguard.write(
                out,
                ints.random.integers(-99, 99, (int(number) + 1, n, shape["width"])),
                [0] * n,
                [1] * n,
                [3, 1, 4],
                ints.safeguard.made_up(1280),
                [*range(n), 5, *range(6)] * (name != "chats"),
            )
        ints.Llama(made_up, cards, slots, positions, None, toy=True, widest_rider=264, **settings).F.finish(
            out / "program", setup=out / "setup"
        )
        formed = lambda **thin: ints.Ranges(
            made_up, cards, slots, positions, None, toy=True, widest_rider=264, **settings | thin
        ).F
        options = ["--model", "functions/ints/model.py"]
    elif kind == "far":
        sys.path.append("tests/long")
        far, os.environ["LABELS"] = __import__("far"), str(out / "labels.npy")
        config = far.write(
            out,
            given := {"slots": 2} | far.SMALL | far.TOY | {"layers": 1} | json.loads(os.environ.get("CONFIG", "{}")),
            number,
        ) | {"slots": given["slots"]}
        far.kind(config)(config, **dict(moves="plans", weight_cosets=1) | more).run().finish(
            out / "program", setup=out / "setup"
        )
        options = ["--model", "tests/long/far_labels.py"]
    elif kind == "pages":
        argv, sys.argv = sys.argv, [
            "",
            '{"n1": [4, 3], "qh": [4, 2]}',
            json.dumps(dict(moves="plans", words=2**14, dry=True, layers=int(number)) | more),
        ]
        with suppress(SystemExit):
            runpy.run_path("tests/pages.py", run_name="__main__")
        shutil.copytree(made := max(Path("out").glob("pages-*"), key=os.path.getmtime), out, dirs_exist_ok=True)
        sys.argv, _ = argv, shutil.rmtree(made)
        options += ["--words", out / "program.words"]
    elif kind == "tiled":
        argv, sys.argv = sys.argv, [""]
        import tiled

        first_visit.ROOMY = "10 4 1 1 40"
        sys.argv, tiled.sys, F = (
            argv,
            SimpleNamespace(argv=[]),
            tiled.batch(
                live := dict(zip(tiled.ROOMS, map(int, number))),
                **(more := dict(moves="plans", second_running=2**17, position_bits=6)),
            ),
        )
        for w in (w for tree in F.commitments[:-1] for w in tree.values()):
            tiled.save(
                out / w.name,
                np.random.default_rng(0).integers(1, 70, [tiled.alive(a.size) for a in w.axes]).ravel(),
                w.array.buffer.digits,
            )
        F.finish(out / "program", out / "setup")
        formed, options = lambda **thin: SimpleNamespace(finish=lambda _: tiled.once(live, out, **more | thin)), [
            *options,
            "--words",
            out / "program.words",
        ]
    elif kind == "class":
        menu.main("made", number, json.dumps(dict(layers=2, folder=str(out)) | more))
        c, out, options = (
            json.loads(out.with_suffix(".json").read_text()),
            out / number,
            ["--model", "functions/menu/model.py"],
        )
        settings, own = (
            menu.engine(True) | c.pop("engine") | dict(toy=True, moves="plans"),
            json.loads((out / "model.json").read_text()),
        )
        menu.Menu(c, own, False, **settings).F.finish(out / "program", setup=out / "setup")
        formed = lambda **thin: menu.Ranges(c, own, out / "program", **settings | thin).F
    else:
        safeguard.write(out, cards, [f"--{number}"], **settings)
        options += ["--layout", out / "layout"]
    os.environ["KLT"] = os.environ.get("KLT", f"{tools(kl)} tape")
    "--dry" in words or thin.compile_all(out / "program", [out], [out / "setup"])
    if kind == "ints" and guarded:
        "stated" in words and (out / "prompt").write_text(str([5, *range(6)]))
        subprocess.run(
            [
                sys.executable,
                "batches.py",
                out / "program",
                out / "requests",
                out / "batches",
                *[out / "prompt"] * ("stated" in words),
                *[out / "program"] * ("judge" in words),
            ],
            check=True,
        )
        shutil.copy(out / "batches/0", out / "requests")
    if "--format" in words:
        formed().finish(out / "once")
    if "--thin" in words:
        os.environ.pop("TAPE", None)
        first_visit.fitted(out / "once", out / "tapes", lambda env: formed(thin=env["THIN"]).finish(out / "once"))
    if kind in ("class", "tiled"):
        (out / "words").mkdir(exist_ok=True)
        "--thin" in words and shutil.copy(out / "once.words", out / "program.words")
        shutil.copy(out / "program.words", out / "words/all")
    return out, {out: options}


def proofs(out, folders, made):
    """What klv verify takes after the schedule."""
    if (made / "openings").exists():
        program = (out / "program.class", "--words", out / "program.words") if (out / "program.class").exists() else [out / "program"]
        call = first_visit.VERIFIER, *program, made / "batch.proof", "--toy", "--keep", made / "keep", "--tapes", out
        call += tuple([y for x in (out / "layout", made / "layout") if x.exists() for y in ("--layout", x)][:2])
        twin = [{"number": 0, "bits": 0}]  # The call is of another program then.
        (made / "told").write_text("".join(x + "\n" for x in told(made / "receipts", made / "openings", *call, honest=twin)))
    files = [
        made / name
        for name in ("weights.proof", "keep/public/weights.names", "batch.proof", "told" if (made / "openings").exists() else "receipts")
        if (made / name).exists()
    ]
    files += [
        f"gweights={made}/safeguard.proof",
        f"gnames={made}/keep/public/safeguard.names",
    ] * (out / "program.moves.guard").exists()
    return (
        files
        + [f"packed={x}" for x in (out / "layout", made / "layout") if "packed" in str(out) and x.exists()][:1]
        + [f"tape{d}={x}/tape/addresses" for d, x in enumerate(folders) if (x / "tape").exists()]
    )


def ask(program, *arguments):
    said = subprocess.run(
        [Path(kl, program), *arguments],
        capture_output=True,
        text=True,
        env=os.environ | {"LEAN_STACK_SIZE_KB": "1000000"},
    )
    print(program, arguments[0], "->", said.returncode, (said.stdout + said.stderr)[-700:], flush=True)
    return said.returncode or bool(re.search(r"\bNO\b", said.stdout))


if __name__ == "__main__":
    kl, cards, function, *words = sys.argv[1:]
    out, folders = planned("kernel", kl, cards, function, words)
    failed = ask(tools(kl).name, "check", moves := out / "program.moves") | (
        Path(f"{moves}.plans").exists() and ask("klp", moves)
    )
    failed |= Path(f"{moves}.real").exists() and ask("klp", f"{moves}.real", "second")
    for folder, more in folders.items() if "--dry" not in words else ():
        subprocess.run(
            [sys.executable, "tests/prove.py", folder, folder / "out", "cpu/prove", *more],
            check=True,
            stdout=subprocess.DEVNULL,
            env=os.environ | {"MOVES": "1"},
        )
        files = proofs(out, folders, folder / "out")
        for seal in folder.glob("out/keep/index.seal"):
            shutil.copy(seal, f"{moves}.seal")
        for key, once in ("once", folder / "weights.once.moves"), ("gonce", folder / "safeguard.once.moves"):
            if once.exists():
                failed |= ask("klp", once)
                files.append(f"{key}={once}")
        failed |= ask(tools(kl).name, "verify", moves, *files)
    sys.exit(failed)
