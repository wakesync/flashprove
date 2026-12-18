# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Tests that PROGRAM.thin computes what PROGRAM does, which no honest proof can show (spec/MACHINE.md, section 17).

python3 -m plan.blind PROGRAM [the verifier's options]
python3 -m plan.blind PROGRAM --class WORDS    tests the same of PROGRAM.class, under the model's words
python3 -m plan.blind PROGRAM --time FOLDER    only writes the random files, and prints a command that times PROGRAM.thin on them
"""

import json
import os
import random
import re
import struct
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from hashlib import blake2b
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "verifier/target/release/verifier"


def random_slot(line, chance):
    first = tree = depth = 0
    for s, least in enumerate(line["least"]):
        shared, goes_on = 0, s > 0 and tree >= least
        if goes_on and random.random() < chance:
            depth += 1
        else:
            depth = shared = random.randint(0, depth + 1) * (goes_on and "depth" in line)
            first, tree = s, tree if shared else s
        yield struct.pack("<HH", first, shared)


def random_layout(folder, header, *lines):
    """The options that name it, if the program has one. Slots get short, long and longest requests in turns."""
    for x in (x for x in lines if x["op"] == "layout"):
        [n] = (y["n"] for y in lines if y["op"] == "buf" and y["name"] == x["out"])
        chances = [(1, 0.6, max(0.6, 1 - 4 / x["spans"]))[i % 3] for i in range(header["cards"] * n // x["spans"])]
        random.shuffle(chances)
        (folder / "layout").write_bytes(b"".join(entry for chance in chances for entry in random_slot(x, chance)))
        return ["--layout", folder / "layout"]
    return []


def random_files(thin, folder):
    """A proof, heads and a layout that are only well formed; any 16 bytes are a residue. Returns the proof's path and the options that name the rest."""
    header, *lines = map(json.loads, open(thin))
    long = sum(x["op"] == "foldcommit" for x in lines) > 2**12  # a total program
    proof = bytearray(os.urandom(2 ** (27 + long)).translate(bytes(range(32)) * 8))
    (folder / "public").mkdir(parents=True, exist_ok=True)
    (folder / "index.seal").write_bytes(os.urandom(96))  # for a link
    for x in lines:
        if x["op"] == "given" and x["stack"] == "index":
            (folder / "index.seal").write_bytes(os.urandom(64 + 32 * header["cards"] * x["total"]))
        elif x["op"] == "given" and "/" not in x["stack"]:
            root, index = os.urandom(32), os.urandom(16 * x.get("points", 2) * (1 + header["cards"] * x["total"]))
            (folder / f"{x['stack']}.index").write_bytes(bytes(34) + blake2b(root + bytes([21])).digest()[:32] + index)
            (folder / f"public/{x['stack']}.names").write_bytes(bytes([1, 0, 0, 0]) + root)
    proof[:66] = [header.get("link", False)] + [0] * 65
    (folder / "proof").write_bytes(proof)
    sealed = ["--seal", folder / "index.seal"] * ("index" in header)
    return folder / "proof", "--keep", folder, *sealed, *random_layout(folder, header, *lines)


def stepwise(lines):
    """With checks on phi after each sum-check and on what is handed over, and without inputs."""
    for x in lines:
        shown = (
            [(x["phi"], 1)] * (x["op"] in ("sumcheck", "lanes", "handover"))
            + [(y["spot"], y["n"]) for y in x.get("outs", ())]
            if "phi" in x and "prime" not in x
            else []
        )
        yield from [dict(op="zero", who="v", out=x["x"])] if x["op"] == "handover" else [x] * (x["op"] != "feed")
        yield from [dict(op="bind", who="v")] * (
            x["op"] in ("batch", "once") and any(y["op"] == "handover" for y in lines)
        )
        yield from (dict(op="check", who="v", tag=x["tag"], n=n) | {"in": spot} for spot, n in shown)


def exposed(program, out, plan, seed, change=iter):
    """Writes the program with checks on all that clients get, and the clients' lines on random numbers.
    Returns the other keys of their lines."""
    header, *lines = (x for x in map(json.loads, open(program)) if x.get("who") != "p")
    sizes, common, clients, keys = {x["name"]: x.get("n") for x in lines if x["op"] == "buf"}, [], [], []
    count = next((x["count"] for x in lines if x["op"] == "batch"), 0)
    for x in change(lines):
        into, new = clients if x.get("who") == "c" else common, [x]
        weights = x.get("vocabulary")
        if into is clients and x["op"] != "input":
            keys.append(re.sub(r'"(b|tag)": "[^"]*"(, )?', "", json.dumps(x)))
        if spots := dict(
            input=dict(values=x.get("count"), w=weights, table=2**16),
            reveal=dict(values=count, k=1),
        ).get(x["op"]):
            keys.append(
                {key: x[key] for key in x.keys() - {*spots, "out", "who", "tag", "clear", "depths"}}
                | {"nests": "depths" in x}
            )
            new = [
                {"op": "check", "in": x[key], "n": n} for key, n in spots.items() if type(x.get(key, [])) is not list
            ]
            if type(w := x.get("w")) is list:  # one random sum of each
                on, sums, own = f"on{x['first']}", f"sums{x['first']}", random.Random(seed)
                common += (
                    {"op": "buf", "name": name, "kind": "field", "n": n} for name, n in ((on, weights), (sums, len(w)))
                )
                new.append(dict(op="const", out=on, data=[str(own.getrandbits(127)) for _ in range(weights)]))
                new += (
                    {
                        "op": "sum",
                        "dims": [weights],
                        "out": {"b": sums, "o": i},
                        "in": [spot | {"s": [1]}, {"b": on, "s": [1]}],
                    }
                    for i, spot in enumerate(w)
                )
                new.append({"op": "check", "in": {"b": sums}, "n": len(w)})
        if "depths" in x:  # A list shows by the weights that it picks.
            common.append(
                dict(op="buf", name=(picked := f"picked {len(keys)}"), kind="field", n=x["count"], each=False)
            )
            new += {
                "op": "copy",
                "dims": [x["count"]],
                "out": {"b": picked, "s": [1]},
                "in": x["w"] | {"s": [0], "l": x["depths"] | {"s": [1]}, "ls": 1},
            }, {"op": "check", "in": {"b": picked}, "n": x["count"]}
        for i, y in enumerate(y for y in new if spots and y["op"] == "check"):  # Its print names line and place.
            y["shows"] = 8 * len(keys) + i
        if x["op"] == "input":
            own = random.Random(seed + x["first"])
            new.append(dict(op="const", out=x["out"], data=[str(own.getrandbits(127)) for _ in range(sizes[x["out"]])]))
        into += (y | {"who": "v"} if spots or into is clients else y for y in new)
    own = {key: x for key, x in header.items() if key != "listed"} | {"plan": plan}  # It has no inputs.
    out.write_text(
        "".join(json.dumps(x, separators=(",", ":")) + "\n" for x in (own, *common, *clients))
    )
    return [header.get("score"), header.get("listed"), *keys]


def run(*command):
    done = subprocess.run(command, capture_output=True, text=True)
    said = done.stdout + done.stderr
    if done.returncode != 4:
        sys.exit(f"{command[0].name} stops: {said[-400:]}")
    return [line for line in said.splitlines() if line.startswith(("check ", "end "))]


def compare(program, *more):
    header, thin, seed = json.loads(next(open(program))), Path(f"{program}.thin").resolve(), random.getrandbits(128)
    told = lambda x: {key: x[key] for key in x.keys() - {"name", "config", "plan", "texts"}}
    if told(header) != told(json.loads(next(open(thin)))):
        sys.exit("the thin program has another first line")
    with TemporaryDirectory() as name:
        files = random_files(thin, folder := Path(name))
        (folder / "p.thin.late").symlink_to(f"{thin}.late")
        keys = exposed(thin, folder / "p.thin", header["plan"], seed)
        ours = run(VERIFIER, folder / "p.thin", *files, "--values")
        if exposed(program, folder / "thick", header["plan"], seed) != keys:
            sys.exit("the thin program has other clients, bits or questions")
        theirs = run(VERIFIER, folder / "thick", *files, "--values", *more)
        if any(x.endswith("]") and not x.strip("check [0,]") for x in theirs):
            sys.exit("a check is void")
        if sorted(ours) != sorted(theirs):
            sys.exit(
                f"the thin program differs in checks {[i for i, x in enumerate(theirs) if x not in ours]} of"
                f" {len(theirs)}; it has {len(ours)}"
            )
    return f"the thin program agrees in {len(ours) - 1} checks"


def compare_class(program, words, *more, public=False):
    """A secret model's lines stay in its folder, also behind a kill."""
    seed, beside = random.getrandbits(128), None if public else Path(program).absolute().parent
    with TemporaryDirectory(dir=beside) as name, ThreadPoolExecutor() as pool:
        files = random_files(program, folder := Path(name))
        if exposed(program, folder / "model", "0" * 64, seed, stepwise) != exposed(
            f"{program}.class", folder / "class", "0" * 64, seed, stepwise
        ):
            sys.exit("the class has other clients, bits or questions")
        ours, theirs = pool.map(
            lambda name: run(
                VERIFIER, folder / name, *files, "--values", "--words", words, "--ahead", "0", *more
            ),
            ("model", "class"),
        )
        tags = [x.get("tag") for x in map(json.loads, open(folder / "class")) if x.get("op") == "check"]
        for x, y, tag in zip(ours, theirs, [*tags, "the end"], strict=True):
            if x != y:
                sys.exit(f"the class differs from the model's program at {tag}")
    return f"the class agrees in {len(tags)} checks"


if __name__ == "__main__":
    if sys.argv[2:3] == ["--class"]:
        print(compare_class(sys.argv[1], *sys.argv[3:]))
    elif sys.argv[2:3] == ["--time"]:
        print(VERIFIER, thin := f"{sys.argv[1]}.thin", *random_files(thin, Path(sys.argv[3])), "--values --time > /dev/null")
    else:
        print(compare(*sys.argv[1:]))
