# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A toy from kit.py's plan to check.py's verdict, with honest proofs and a provider who meddles with the files.

python3 tests/kits.py DIR    A second run keeps what the first has planned and proved.

"""

import json
import os
import random
import shutil
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from contextlib import contextmanager
from pathlib import Path
from tempfile import TemporaryDirectory

import row
import check
import kit
from client import same_on_page
from functions.ends.shape import Shape
from told import told

TOP = Path(sys.argv[1]).resolve()
WEIGHTS, OUT, HOME, KEEP, GIVEN, KIT = (TOP / name for name in ("weights", "out", "out/0", "out/0/cpu", "given", "kit"))
GOOD = {"prompt": [5, 7, 9], "reply": [0] * 4, "seed": "11" * 32, "temperature": 0}
BAD = GOOD | {"reply": [3] * 4, "temperature": 256}
LONG = GOOD | {"prompt": [5, *range(70)], "reply": [*range(20)]}


def expect(code, words, *flags, **pins):
    (TOP / "ids").write_text(
        json.dumps(
            {
                path.stem: path.read_bytes().hex()
                for path in KEEP.glob("public/*.id")
                if path.stem != "weights" or "root" not in pins
            }
            | pins
        )
    )
    with TemporaryDirectory() as cache:
        done = subprocess.run(
            [sys.executable, check.__file__, KIT, TOP / "ids", GIVEN, "--toy", *flags],
            stdout=subprocess.PIPE,
            text=True,
            env=os.environ | {"XDG_CACHE_HOME": cache},
        )
    assert done.returncode or not code, "false accept"
    assert done.returncode == code and words in done.stdout, done.stdout
    same_on_page(done)


def own(request, *pieces):
    """With the receipts of these pieces, or its own."""
    (TOP / "own").write_text(json.dumps({"limit": len(request["reply"])} | request))
    (GIVEN / "receipts").write_text(
        "".join(
            line
            for r in pieces or [request]
            for line in open(HOME / "told")
            if r.items() <= json.loads(line).items()
        )
    )
    return f"--requests={TOP / 'own'}"


@contextmanager
def changed(name, change):
    (GIVEN / name).write_bytes(change(whole := (GIVEN / name).read_bytes()))
    yield
    (GIVEN / name).write_bytes(whole)


def refused(words, call, *given):
    try:
        call(*given)
    except SystemExit as why:
        assert words in str(why), why
    else:
        sys.exit("false accept")


def flipped(whole):
    (new := bytearray(whole))[random.randrange(len(whole))] ^= 1 << random.randrange(8)
    return new


if not OUT.exists():
    WEIGHTS.mkdir(parents=True)
    (_, requests), (model, more, _) = row.toy_weights("ten", WEIGHTS), row.TOYS["ten"]
    (head := WEIGHTS / "head/lines").write_bytes(
        bytes(head.stat().st_size)
    )  # All logits are equal, so the greedy token is 0.
    requests.write_text("\n".join(map(json.dumps, (GOOD, BAD, LONG))))
    kit.plan(model, OUT, lambda name, out: row.planner(model | {"settings": WEIGHTS}, name, out, more, True))
    row.lay(OUT, WEIGHTS, requests)
if not (HOME / "safeguard.link").exists():
    row.prove_toy(OUT, "ten", "0", "cpu")
    shutil.copytree(KEEP, TOP / "later", dirs_exist_ok=True)
    for stack, (_, link) in kit.record.STACKS.items():
        row.run(
            "cpu/prove",
            HOME / f"{link}.jsonl",
            HOME / f"{stack}.link",
            "--index",
            KEEP / f"{kit.record.STACKS[stack][0]}.index",
            *row.branch(OUT, "0", TOP / "later"),
            "--test-keys",
        )
shutil.copytree(KEEP / "public", GIVEN / "keep", dirs_exist_ok=True)
if not (home := TOP / "root").exists():
    kit.run(["plan.twin", OUT, "0"])
    (home / "master").mkdir(parents=True)
    for name, folder, *more in (
        ("root.master", home / "master"),
        ("root.setup", home),
        ("root", home),
        ("twin", KEEP, "--second", home),
    ):
        row.run(
            "cpu/prove",
            HOME / f"{name}.jsonl",
            home / f"{name}.proof",
            *row.branch(OUT, "0", folder),
            "--test-keys",
            *more,
        )
for name, names in ("root", home / "public/safeguard.names"), ("twin", KEEP / "public/weights.names"):
    shutil.copy(home / f"{name}.proof", GIVEN / "keep")
    shutil.copy(names, GIVEN / f"keep/{name}.names")
root = (home / "public/safeguard.id").read_bytes().hex()
for path in KEEP.glob("*index.seal"):
    shutil.copy(path, GIVEN / "keep")
for path in HOME.glob("*.cpu.proof"):
    shutil.copy(path, GIVEN / ("proof" if "batch" in path.name else "keep/" + path.name.replace(".cpu", "")))
os.environ["PROVER"] = str(row.ROOT / "cpu/prove")
KIT.exists() or kit.make(OUT, GIVEN / "keep", KIT)

command = [check.VERIFIER, KIT / "proof.thin", GIVEN / "proof", "--toy", "--keep", KEEP, "--seal", KIT / "proof.seal"]
(HOME / "told").write_text("".join(x + "\n" for x in told(HOME / "receipts.cpu", HOME / "openings.cpu", *command)))
expect(0, "exact; bits: ", own(GOOD))
expect(2, "NOT PASSED", own(BAD))
expect(2, "asked for an exact", own(BAD), "--exact")
expect(2, "saw [2]", own(LONG, Shape(KIT / "proof.thin").pieces(LONG)[1]))
expect(1, "does not lead", own(BAD, GOOD))
expect(2, "missing", own(LONG))
for key, x, words in ("score", [0, 0, 0], "NO"), ("receipt", "x", "malformed"), ("opening", "x", "malformed"), ("bits", 2**20, "NO"), ("number", 0, "not one for"):
    flag = own(BAD)
    with changed("receipts", lambda line: json.dumps(json.loads(line) | {key: x}).encode()):
        expect(1, words, flag)
for stack in kit.record.STACKS:
    expect(1, "other commitments", own(GOOD), **{stack: "0" * 64})
    (link := GIVEN / f"keep/{stack}.link").write_bytes((HOME / link.name).read_bytes())
    row.run(check.VERIFIER, KIT / f"{kit.record.STACKS[stack][1]}.thin", link, "--toy", log=TOP / "log")
    expect(1, "of proof", own(GOOD))  # The batch names another head.
    shutil.copy(link.with_suffix(".proof"), link)
    expect(1, f"of {stack}.link", own(GOOD))
    link.unlink()
    first, second = kit.record.STACKS[stack]
    with changed(f"../kit/{first}.thin", lambda x: x.replace(b"{", b'{"plan" : "%s",' % (KIT / f"{first}.bound").read_bytes().strip(), 1)):
        expect(3, "names a digest", own(GOOD))
    with TemporaryDirectory() as other, changed(f"keep/{stack}.proof", lambda _: (HOME / link.name).read_bytes()):  # a link for the commit proof
        usual, KIT = KIT, Path(shutil.copytree(KIT, f"{other}/kit", ignore=shutil.ignore_patterns(f"{first}.*")))
        [shutil.copy(x, KIT / x.name.replace(second, first)) for x in KIT.glob(f"{second}.*")]
        key = "".join(check.tagged(check.handed(KIT, f"{first}.{x}") or b"") for x in ("thin", "thin.late", "bound", "seal"))
        (facts := json.loads((KIT / "facts").read_text()))["commit"][stack] = check.tagged(key.encode())
        (KIT / "facts").write_text(json.dumps(facts))
        expect(3, "another's place", "--once")
        KIT = usual
for name in (
    "proof",
    *(f"keep/{stack}.{ending}" for stack in kit.record.STACKS for ending in ("proof", "names")),
):
    for change in flipped, lambda x: x[:-1], lambda x: x + b"\0":
        with changed(name, change):
            expect(1, "NO", own(GOOD))
expect(0, "bits", own(GOOD), root=root)
expect(1, "twin is about other commitments", own(GOOD), root="0" * 64)
for name in "root.proof", "root.names", "twin.proof", "twin.names":
    with changed(f"keep/{name}", flipped):
        expect(1, "NO", own(GOOD), root=root)
with changed("keep/index.seal", flipped):  # Clients take it from the kit, whose maker refuses another.
    expect(0, "bits", own(GOOD))
    refused("fails", kit.seals, OUT, GIVEN / "keep")
if not (keys := TOP / "keys").exists():
    kit.index(OUT, keys)
assert kit.record.folder_sum(keys / "kit") == kit.record.folder_sum(KIT), "the kit depends on the provider"
with ThreadPoolExecutor(8) as pool:
    command, proof = [check.VERIFIER, KIT / "proof.thin", "-", "--toy", "--keep", KEEP, "--seal", KIT / "proof.seal"], (GIVEN / "proof").read_bytes()
    codes = pool.map(
        lambda i: subprocess.run(command, input=flipped(proof) if i else proof, capture_output=True).returncode,
        range(201),
    )
    assert [*codes] == [0] + [1] * 200
print("ok")
