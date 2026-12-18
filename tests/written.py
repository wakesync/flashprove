# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The writer's replies must read G = 0.

    python3 tests/written.py ask PLAN OWN OUT [ROWS]    cuts the step, and asks for new replies to a batch's prompts
    python3 tests/written.py cards PLAN OWN OUT KEEP [the writer's options]    writes, proves and counts
    python3 tests/written.py same PLAN OWN OUT PROVER [the writer's options]    in bf16, reads a batch's texts; all last rows must be the prover's

PLAN is a folder as tests/row.py lays it. Every second request is greedy. With - for KEEP only the proof's calls up to the scores run.
The last needs texts of one length, a slot each, and a --chunk that lets all end in one step. PROVER is build/prove, or a model.py for cpu/prove; its rows are kept. BUILD names another folder than build.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from plan.members import own as members
from run import step

BUILD = os.environ.get("BUILD", "build")


def lines(path):
    return [*map(json.loads, open(path))]


def put(path, records):
    path.write_text("".join(json.dumps(r) + "\n" for r in records))


def scorer(program):
    header, buffers, calls = step.read(program, last=())
    scores = [line["bufs"]["score"] for line in calls if line.get("name") == "ends_score"]
    scores += {line["bufs"]["counts"] for line in calls if line.get("name") == "far_score"}  # by piece
    kept, needed = [
        {
            "op": "call",
            "who": "p",
            "name": "await",
            "args": {},
            "bufs": dict(zip(["out", *scores], scores[:1] + scores)),
            "writes": scores,
        }
    ], {*scores}
    for line in reversed(calls):
        line.get("bufs", {}).pop("prime", None)
        reads, writes = step.uses(line)
        if writes & needed and not line.get("name", "").endswith(("question", "answer")):
            needed = (
                needed
                - (
                    set()
                    if line.get("name") in ("await", "ints_ones", "far_score") or line.get("args", {}).get("skip")
                    else writes
                )
                | reads
            )
            kept.insert(0, line)
    named = sorted({b for line in kept for some in step.uses(line) for b in some})
    return [{key: header[key] for key in ("format", "name", "cards", "toy", "config")}, *map(buffers.get, named), *kept]


def ask(plan, own, out, rows=64):
    out.mkdir(parents=True, exist_ok=True)
    step.write(members(plan, plan / own, "proof"), out / "step", rows)
    put(out / "scorer", scorer(members(plan, plan / own, "proof")))
    put(
        out / "asked",
        [
            r | {"limit": len(r["reply"]), "temperature": 256 * (i % 2)}
            for i, r in enumerate(lines(plan / own / "batches/0"))
        ],
    )


def cards(plan, own, out, keep, *options):
    header, name = json.loads(next(open(members(plan, plan / own, "proof")))), str(len([*out.glob("replies*")]))
    both = ["--weights", plan / own / "weights", "--padding", "skip"]
    subprocess.run(
        [f"{BUILD}/write", out / "step", out / f"replies{name}", *both, "--requests", out / "asked", *options],
        check=True,
    )
    replies = {r["number"]: r["reply"] for r in lines(out / f"replies{name}")}
    put(
        out / f"requests{name}",
        [
            {key: x for key, x in r.items() if key != "limit"} | {"reply": replies[i]}
            for i, r in enumerate(lines(out / "asked"))
        ],
    )
    both += [
        word for kind in ("requests", "receipts", "openings", "layout") for word in (f"--{kind}", out / f"{kind}{name}")
    ]
    if keep == "-":
        subprocess.run(
            [f"{BUILD}/prove", out / "scorer", out / f"scores{name}", *both, "--dump", str(len(lines(out / "scorer")))],
            check=True,
        )
        others = sum(np.count_nonzero(np.fromfile(path, "<u8")[::6]) for path in out.glob(f"scores{name}.*"))
    else:
        more = ["--index", f"{keep}/index", *(["--test-keys"] if header["toy"] else ["--second", f"{keep}/guard"])]
        subprocess.run(
            [
                f"{BUILD}/prove",
                members(plan, plan / own, "proof"),
                out / f"proof{name}",
                *both,
                "--keep",
                keep,
                *more,
                "--check",
            ],
            check=True,
        )
        others = sum(r["score"][0] > 0 for r in lines(out / f"receipts{name}"))
    print(
        f"{others} of {len(replies)} replies aren't exact, with {sum(map(len, replies.values()))} tokens,"
        f" {len({x for r in replies.values() for x in r})} of them distinct"
    )
    sys.exit(int(others > 0))


def same(plan, own, out, prover, *options):
    def rows(name, to, words):
        calls = [*enumerate(lines(out / name), 1)]
        last = str(max(i for i, line in calls if line.get("name", "").endswith("_add")))
        env = os.environ | {"PROVE_REPLACES": "1"}
        weights = ["--weights", plan / own / "weights", "--dump", last]
        stream = Path(f"{to}.{last}." + calls[int(last) - 1][1]["bufs"]["out"].replace("/", "_"))
        stream.exists() or subprocess.run([words[0], out / name, to, *weights, *words[1:]], check=True, env=env)
        return np.fromfile(stream, "<u2").reshape(-1, calls[0][1]["config"]["width"])

    texts = lines(batch := plan / own / "batches/0")
    put(out / "read", [r | {"prompt": r["prompt"] + r["reply"][:-1], "limit": 1} for r in texts])
    (replay := out / "replay").mkdir(exist_ok=True)
    cpu = ["cpu/prove", "--model", prover, "--replay", replay]
    files = [word for kind in ("receipts", "openings", "layout") for word in (f"--{kind}", out / kind)]
    proved = rows(
        "scorer", out / Path(prover).name, [*(cpu if ".py" in prover else [prover]), "--requests", batch, *files]
    )
    words = [f"{BUILD}/write", "--padding", "skip", "--requests", out / "read", *options]
    written = rows("step", out / f"rows{len([*out.glob('rows*')])}", words)
    found = [
        (written == x[len(r["prompt"] + r["reply"]) - 2]).all(1).any()
        for r, x in zip(texts, np.split(proved, len(texts)))
    ]
    print(f"{found.count(False)} of {len(found)} last rows differ")
    sys.exit(not all(found))


if __name__ == "__main__":
    if not sys.argv[4:]:
        sys.exit(__doc__)
    {"ask": ask, "cards": cards, "same": same}[sys.argv[1]](
        Path(sys.argv[2]).resolve(), sys.argv[3], Path(sys.argv[4]), *sys.argv[5:]
    )
