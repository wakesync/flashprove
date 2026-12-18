# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function's part of kit.py. Keys want "thin" and rooms.
"thin" gives the first programs and the safeguard's tapes. With rooms the weights' and the total programs get one too, OUT/LENGTH has a room's batch and VK/LENGTH its verifier key.
Without rooms the total program lies in OUT/other."""

import json
import shutil
import sys
from concurrent.futures import ThreadPoolExecutor
from functools import partial
from multiprocessing import Pipe
from pathlib import Path

import record
from functions.far.record import rooms
from kit import ONCE, TWINS, abreast, audited, finish, grounds, index_of, noted, plan_indexes, run, seals, short, tokens, unworked
from plan import blind, common, first_visit
from plan.taped import agrees, taped
from plan.thin import seal


def plan(model, out, planner, again=False, tapes={}):
    """With again, the rooms of a finished plan stay, and get new digests of their texts."""
    thin = model.get("thin", False)
    moves = [f"--{key}" for key in ("moves", "plans") if model.get(key)]
    if (spelled := (model.get("safeguard") or {}).get("token_bytes")) and not thin:
        sys.exit("public expressions need an index")
    if not (thin and model.get("rooms") or model.get("for_tests")):
        sys.exit('Long requests in bf16 take "thin" and "rooms".')
    out.mkdir(parents=True, exist_ok=True)
    both = (out / "tapes").exists() if again else bool(thin and model.get("rooms"))  # stacks are thin
    with ThreadPoolExecutor() as pool:
        if again:
            ranges = pool.submit(
                common.seal, out, [*rooms(model)], [name for name, (_, tape) in rooms(model).items() if tape != ""]
            )
            ranges.result()
        elif model.get("rooms"):
            words = planner.func(next(iter(rooms(model).values()))[0], "ranges", out, **planner.keywords)
            fitted = first_visit.fitted, out / "ranges.jsonl", out / "tapes", partial(run, words), tapes.get("ranges")
            ranges = pool.submit(*fitted if both else (run, words))
            in_rooms(model, out, planner, None, tapes)
        else:
            ranges, other = pool.submit(run, planner("ranges", out)), pool.submit(total, model, out, planner)
            taped(out, partial(run, planner("proof", out)), None) if model.get("thin") else run(planner("proof", out))
            other.result()
            for at in ["other"] + [""] * (not thin):
                common.seal_whole(out / at / "proof.jsonl", out / at / "setup.jsonl")
        (home := out / "0").mkdir(exist_ok=True)
        setups, indexed = common.split(out / "setup.jsonl", home), pool.submit(plan_indexes, out)
        if spelled:
            (home / "tapes").mkdir(exist_ok=True)
            (home / "tapes" / spelled).write_bytes(tokens(model, spelled))
        words = ["functions.ends.once", setups["safeguard"], guard := home / "guard.jsonl", *moves]
        first_visit.fitted(guard, home / "tapes", partial(run, words), None) if thin else run(words)
        for stack, (_, link) in record.STACKS.items():
            run(
                [
                    "plan.link",
                    setups[stack],
                    home / f"{link}.jsonl",
                    stack,
                    *["--thin"] * (both or thin and stack == "safeguard"),
                    *moves,
                ]
            )
        ranges.result(), indexed.result()
    for path in () if again else out.glob("tapes/*"):
        (link := home / "tapes" / path.name).unlink(missing_ok=True)
        link.symlink_to(f"../../tapes/{path.name}")
    if again and both:
        seal(out / "ranges.jsonl", [out / "tapes/weights0"])
        first_visit.indexed(out / "ranges.jsonl")
    if moves or both:
        first_visit.pair(out / "ranges.jsonl", home / "link.jsonl")
    if thin or moves:
        first_visit.pair(guard, home / "guard-link.jsonl")


def in_rooms(model, out, planner, only=None, tapes={}):
    def write(name, env):
        run(
            planner.func(
                listed[name][0], "total" if name.endswith("-total") else "proof", out / name, **planner.keywords
            ),
            env,
        )

    listed = rooms(model)
    print(
        "rooms:",
        json.dumps(
            common.plan(out, {name: tapes.get(name, tape) for name, (_, tape) in listed.items()}, write, only, grounds(model, planner))
        ),
    )
    if only:
        return
    for path in out.glob("*-total"):
        for end in (x for x in ("", ".thin", ".thin.late") if (path / f"proof.jsonl{x}").exists()):
            (link := out / path.name.removesuffix("-total") / f"total.jsonl{end}").unlink(missing_ok=True)
            link.symlink_to(f"../{path.name}/proof.jsonl{end}")
    if model.get("for_tests"):
        (out / "for_tests").touch()


def total(model, out, planner):
    if model.get("for_tests"):
        (out / "for_tests").touch()
    (out / "other").mkdir()
    run(planner("total", out / "other"))
    (out / "total.jsonl").symlink_to("other/proof.jsonl")


def make(out, keep, kit, batches, shared, others, wait=None):
    """WAIT, if given, returns once KEEP has the seals."""

    def within(batch):  # A verdict rests on one batch, or on its total program.
        short(batch)
        told.send((batch, audited(kits[batch] + indexes[batch])))

    def agreed(tape):
        agrees(*tape) or sys.exit("a tape isn't its program's")

    def compared(path):
        print(f"{path}:", blind.compare(path, "--tapes", out / "0/tapes"))

    def packed(batch, programs):
        (own := kit / batch.parent.relative_to(out)).mkdir(parents=True)
        for path in filter(
            Path.exists,
            (
                Path(f"{path}.{ending}")
                for path in programs
                if path in thin
                for ending in ("thin", "thin.late", "seal", "bound")
            ),
        ):
            shutil.copy(path, own / path.name.replace(".jsonl", ""))
        (own / "note").write_text(
            noted(unworked(errors[batch]))
            + "this kit was planned with settings that are only for tests\n" * (out / "for_tests").exists()
        )
        finish(out, own, batch, others)

    if kit.exists():
        sys.exit(f"No verifier key: {kit} must be new")
    batches = [path for path in batches if not path.match("*-total/*")]
    checks = [path for name in ONCE.values() if (path := out / f"{name}.index").exists()]
    shared = shared + [*filter(Path.exists, map(out.joinpath, TWINS))]
    kits = {batch: [batch, *shared, *batch.parent.glob("total.jsonl")] for batch in batches}
    indexes = {
        batch: [*{x.resolve(): 0 for y in (batch, batch.with_name("total.jsonl").resolve()) for x in index_of(y)}, *checks]
        for batch in batches
    }
    totals = [*out.glob("*/total.jsonl")]
    thin = [path for path in batches + totals + shared if Path(f"{path}.thin").exists()]
    tapes = [
        (x, x.parent / "0/tape", 0) for x in batches + [x.resolve() for x in totals] if "tape" in first_visit.header_of(x)
    ]
    tapes += [
        (path, out / "0/tapes" / folder, d)
        for name in ONCE.values()
        if (path := out / name) in thin
        for d, folder in enumerate(first_visit.header_of(path)["tape"]["folders"])
    ]
    heard, told = Pipe(False)
    abreast(
        (partial(test, x) for test, some in ((within, batches), (compared, thin)) for x in some),
        [(partial(agreed, x), 48 * (x[1] / "addresses").stat().st_size) for x in tapes],
    )
    errors = dict(heard.recv() for _ in batches)
    wait and wait()
    seals(out, keep)
    abreast(partial(packed, *x) for x in kits.items())
