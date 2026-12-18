# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""check.py on a toy with shared slots, secret keys and a linked copy, and a provider who meddles with the files.

[KL=FOLDER] python3 tests/client.py    KL names Lean's programs, which are then asked too
"""

import json
import os
import re
import shutil
import subprocess
import sys
from contextlib import contextmanager

import row
from ints import ROOT, SIZES, made_up_settings, model, random, safeguard, write_weights
from functions.ends import revealed
from plan import common, first_visit
from told import told
import kit

OUT = ROOT / os.environ.get("JOB_FOLDER", "out") / "client"  # jobs.sh gives each job a folder
WEIGHTS, PLAN, KEEP, FOLDER = OUT / "weights", OUT / "plan", OUT / "keep", OUT / "provider"
MODEL = dict(
    function="ints",
    settings=WEIGHTS,
    cards=2,
    slots=1,
    positions=64,
    packed=True,
    safeguard={"question": 3, "clear": 9},
) | (MOVES := dict.fromkeys(["moves", "plans"] * bool(row.KL), True))
IDS, LEAN = {}, []


def run(*words):
    return subprocess.run(words, cwd=ROOT, check=True, stdout=subprocess.PIPE, text=True).stdout


def prove(program, proof, *more, keep=None):
    keep = keep or KEEP
    run(
        "cpu/prove",
        PLAN / f"{program}.jsonl",
        FOLDER / proof,
        "--keep",
        keep,
        "--weights",
        PLAN / "0/both",
        "--index",
        FOLDER / "keep" / common.indexes(PLAN).get(PLAN / f"{program}.jsonl", "index"),
        "--weights-key",
        keep / "key",
        "--master-key",
        OUT / "master/key",
        "--replay",
        OUT / "replay",
        "--model",
        model.__file__,
        *more,
    )


def commit(keep, program="setup"):
    (keep / "public").mkdir(parents=True)
    (keep / "key").write_bytes(os.urandom(32))
    for start in "0/", "0/guard.":
        prove(start + program, "proof", keep=keep)
    kit.indexed(PLAN, FOLDER / "keep", ROOT / "cpu/prove")


def new_copy(ending, **programs):
    shutil.rmtree(KEEP, ignore_errors=True)
    KEEP.mkdir()
    (KEEP / "master").symlink_to(OUT / "master")
    commit(KEEP)
    for stack, program in programs.items():
        prove(program, f"keep/{stack}.{ending}")
        shutil.copy(KEEP / f"public/{stack}.names", FOLDER / "keep")


def prove_batch(batch="batch"):
    prove(
        "proof",
        "proof",
        "--requests",
        OUT / batch,
        "--receipts",
        OUT / "receipts",
        "--openings",
        OUT / "openings",
        "--layout",
        FOLDER / "layout",
    )
    return told(OUT / "receipts", OUT / "openings", *thin())


def thin(folder=None):
    folder = folder or FOLDER
    laid = ["--layout", folder / "layout"] * bool((folder / "layout").exists() and (folder / "layout").stat().st_size)
    return first_visit.VERIFIER, OUT / "kit/proof.thin", folder / "proof", "--toy", "--keep", KEEP, "--seal", OUT / "kit/proof.seal", *laid


def ask_lean(*others):
    if row.KL:
        for plan in *others, PLAN:
            run("env", f"XDG_CACHE_HOME={OUT}/cache", sys.executable, "run/lean.py", "keep", plan)
        LEAN.append("--lean=needed")


def expect(code, words, *flags, ids=IDS):
    (OUT / "ids").write_text(json.dumps(ids))
    done = subprocess.run(
        [sys.executable, ROOT / "check.py", OUT / "kit", OUT / "ids", FOLDER, "--toy", *flags, *LEAN],
        stdout=subprocess.PIPE,
        text=True,
        env=os.environ | {"XDG_CACHE_HOME": str(OUT / "cache")},
    )
    print(done.stdout.splitlines()[-1], flush=True)
    same_on_page(done)
    assert done.returncode or not code, "false accept"
    assert done.returncode == code and words in done.stdout
    return done.stdout


def same_on_page(done):
    """If build.sh wasm has run."""
    if (ROOT / "client/road.wasm").exists() and not (OUT / "cache/proved-inference/lean").exists():  # The page takes listed programs alone.
        page = subprocess.run(["node", ROOT / "tests/page.mjs", *done.args[2:]], stdout=subprocess.PIPE, text=True)
        assert page.returncode == done.returncode and (page.returncode % 2 or page.stdout == done.stdout), page.stdout


@contextmanager
def cut_short(name):
    """Its head stays whole."""
    whole = (path := FOLDER / "keep" / name).read_bytes()
    path.write_bytes(whole[:-1])
    yield
    path.write_bytes(whole)


def own(request, receipt):
    (OUT / "own").write_text(json.dumps({"limit": len(request["reply"])} | request))
    (FOLDER / "receipts").write_text(receipt)
    return f"--requests={OUT / 'own'}"


def committed(*lines):
    (OUT / "committed").write_text("".join(json.dumps(revealed.committed(json.loads(x))) + "\n" for x in lines))
    return f"--committed={OUT / 'committed'}"


def flips(x, *places):
    return [x[:i] + "01"[x[i] == "0"] + x[i + 1 :] for i in places]


def refused_alike(first, other):
    """Both verifiers take the true lines, with and without texts, and no others."""
    _, _, *files = thin()
    textless, less = revealed.committed(first), lambda key: {x: y for x, y in first.items() if x != key}
    cases = [("receipts", first, 0), ("committed", textless, 0), ("receipts", textless, 1), ("committed", first, 1)]
    cases += [("receipts", less(key), 1) for key in ("bits", "opening")]
    cases += [("receipts", {x: y for x, y in less("bits").items() if x != "opening"}, 1)]
    for kind, line in ("receipts", first), ("committed", textless):
        cases += [(kind, line | {"bits": x}, 1) for x in (first["bits"] ^ 1, first["bits"] + 2**40)]
        cases += [(kind, line | {"opening": x}, 1) for x in (other["opening"], *flips(first["opening"], 9, 201), first["opening"] + "00")]
        cases += [(kind, line | {x: other[x] for x in ("bits", "opening")}, 1)]
    cases += [("committed", textless | {"commitment": x}, 1) for x in (other["opening"][8:72], "")]
    cases += [("committed", textless | {"number": other["number"]}, 1)]
    for kind, line, code in cases:
        (OUT / "line").write_text(json.dumps(line) + "\n")
        for program in OUT / "kit/proof.thin", PLAN / "proof.jsonl":
            done = subprocess.run([first_visit.VERIFIER, program, *files, f"--{kind}", OUT / "line"], stdout=subprocess.PIPE, text=True)
            assert done.returncode or not code, f"false accept: {line}"
            assert done.returncode == code and (code or f"request {first['number']}: bits {first['bits']}\n" in done.stdout), (line, done.stdout)


def main():
    shutil.rmtree(OUT, ignore_errors=True)
    for folder in FOLDER / "keep", OUT / "replay":
        folder.mkdir(parents=True)
    write_weights(WEIGHTS, made_up_settings(shape := SIZES["small"][0], 2), 2, 64)
    safeguard.write(
        WEIGHTS, random.integers(-99, 99, (3, 1, shape["width"])), [0], [1], [3, 1, 4], safeguard.made_up(1280)
    )
    head = WEIGHTS / "head/lines"
    head.write_bytes(bytes(head.stat().st_size))  # All logits are equal, so the greedy token is 0.
    good = {"prompt": [5, 7, 9], "reply": [0] * 4, "seed": "11" * 32, "temperature": 0, "extra": 3}
    bad = good | {"reply": [3] * 4, "temperature": 256, "number": 2}
    (OUT / "batch").write_text(f"{json.dumps(good)}\n{json.dumps(bad)}\n")
    kit.plan(MODEL, PLAN, lambda name, out: row.planner(MODEL, name, out, row.SMALL, True))
    row.with_tape(WEIGHTS, PLAN / "0")
    commit(OUT / "master", "master")
    new_copy("proof", weights="ranges", safeguard="0/guard")
    kit.make(PLAN, FOLDER / "keep", OUT / "kit")
    ask_lean()
    receipts = prove_batch()
    IDS.update({path.stem: path.read_bytes().hex() for path in KEEP.glob("public/*.id")})

    for stack in "weights", "safeguard":
        (OUT / "cache/proved-inference/notes").unlink(missing_ok=True)  # The other's yes was kept.
        with cut_short(f"{stack}.proof"):
            expect(1, " too s", own(good, receipts[0]))
    first, other = map(json.loads, receipts)
    refused_alike(first, other)
    facts = (path := OUT / "kit/facts").read_text()
    names = lambda r: [x for i, x in enumerate(json.loads(facts)["bits"]) if r["bits"] >> i & 1]
    expect(0, f"exact; bits: {', '.join(hits := names(first))}\n", own(good, receipts[0]))
    expect(2, f"; bits: {', '.join(names(other)) or 'none set'}\n", own(bad, receipts[1]))
    for key in "bits", "opening":
        expect(1, "lacks bits", own(good, json.dumps({x: y for x, y in first.items() if x != key})))
    expect(1, "other bits", own(good, json.dumps(first | {"bits": first["bits"] ^ 1})))
    expect(3, "must be given", own(good, receipts[0]), ids={"weights": IDS["weights"]})
    for x in other["opening"], *flips(first["opening"], 9, 201):
        expect(1, "another" if x == other["opening"] else "does not lead", own(good, json.dumps(first | {"opening": x})))
    path.write_text(json.dumps(json.loads(facts) | {"bits": json.loads(facts)["bits"][:1]}))
    expect(3, "NO VERDICT", own(good, receipts[0]))
    path.write_text(facts)
    batch = re.search(r"batch \w+", expect(0, "exact", own(good, receipts[0]), "--show"))[0]
    expect(6, f"{batch}\nrequest 0: bits: {', '.join(hits)}\n", committed(*(every := told(OUT / "openings", OUT / "openings", *thin()))))
    expect(2, "not all numbers", committed(*every[:-1]))
    expect(1, "comes twice", committed(*every, every[0]))
    expect(1, "other bits", committed(json.dumps(first | {"bits": first["bits"] ^ 1})))
    expect(3, "alone", f"--committed={OUT}/own")
    expect(2, "NOT PASSED", own(bad, receipts[1]))
    expect(1, "does not lead", own(bad, receipts[0]))
    expect(1, "other commitments", own(good, receipts[0]), ids=IDS | {"weights": "0" * 64})
    expect(1, "malformed", own(good, receipts[0][:-1] + ', "repl\\u0079": [1]}'))
    expect(1, "NO", own(good, "[" * 10**6))
    expect(2, "missing", own(good, ""))
    long = good | {"prompt": [5, *range(70)], "reply": [*range(20)]}
    (OUT / "long").write_text(json.dumps(long))
    run(sys.executable, "batches.py", PLAN / "proof.jsonl", OUT / "long", OUT / "pieces")
    pieces = prove_batch("pieces/0")
    assert [json.loads(piece)["bits"] >> 7 for piece in pieces] == [1, 1]
    assert "0 replies lack bits" in expect(2, "saw [1, 2]", own(long, "\n".join(pieces)))
    assert "1 replies lack bits" in expect(2, "saw [2]", own(long, pieces[1]))

    new_copy("link", weights="0/link", safeguard="0/guard-link")
    with cut_short("weights.link"):
        expect(1, " too s", own(good, (receipts := prove_batch())[0]))
    expect(0, "exact", own(good, receipts[0]))
    expect(1, "other commitments", own(good, receipts[0]), ids=IDS | {"safeguard": "0" * 64})


if __name__ == "__main__":
    main()
