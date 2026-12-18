# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Loads a program in the GPU prover without a card or weights, and says how much memory it needs and what is live at the peak.

    make -j && python3 tests/long/memory.py PROGRAM [private.json] [the prover's options ...]

With --batches 0 it loads to the end. WEIGHTS may name a folder of weights.
"""

import json
import os
import re
import shutil
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.append(f"{sys.path[0]}/../..")
import own

ROOT = Path(__file__).resolve().parents[2]
PARTS = ["-DLONG=LONG", *["-DCHAIN=CHAIN"] * (ROOT / "prover/chain").exists()]  # as in the Makefile
WRAPPED = "Malloc MallocManaged Free MallocHost HostAlloc FreeHost".split()  # as in the Makefile
BYTES = {"field": 16, "g127": 16, "ext": 16, "bits": 16, "planes": 4, "list": 4}


def link(out, sources=("no_card.cpp",), without=(), more=()):
    more = *more, *(f"-Wl,--wrap=cuda{name}" for name in WRAPPED)
    objects = [
        o
        for o in (ROOT / "build").glob("**/*.o")
        if (ROOT / re.sub("mod./", "prover/", str(o.relative_to(ROOT / "build")).removeprefix("hybrid/"))).with_suffix("").exists()
        and not {"tests", "writer"} & {*o.relative_to(ROOT).parts}
        and o.name not in without
    ]
    sources = [ROOT / ("run/long" if name == "no_card.cpp" else "tests/long") / name for name in sources]
    wanted, text = set(
        subprocess.check_output(["nm", "-uj", *objects], text=True).replace("__real_", "").split()
    ), "".join(map(Path.read_text, sources))
    others = [
        f"-Wl,--defsym={name}=nothing"
        for name in wanted
        if re.match("_*cu(da|blas|pti|[A-Z])", name) and f" {name}(" not in text
    ]
    subprocess.run(
        [
            "g++",
            "-std=c++20",
            *PARTS,
            "-I/usr/local/cuda/include",
            *sources,
            *objects,
            *[x for x in others if "__" not in x],
            *[f"-Wl,--wrap=cuda{x}" for x in "Free FreeHost HostAlloc Malloc MallocHost MallocManaged".split()],
            *[
                f"-Wl,--defsym=cuda{x}=nothing"
                for x in "Free FreeHost HostAlloc Malloc MallocHost MallocManaged".split()
                if f" cuda{x}(" not in text and not any(f"=cuda{x}=" in y for y in others)
            ],
            *[x for x in others if "__" in x],
            *more,
            "-o",
            out,
        ],
        check=True,
    )


def make_up_files(program, folder, packed=False):
    """Weights that take no room on the disk. Packed experts have ten bits for two bytes, and a few pairs besides (pack.py)."""
    sizes, lines = {}, open(program)
    cards = json.loads(next(lines))["cards"]
    for j in (json.loads(line) for line in lines if '"buf"' in line or '"fetch"' in line):
        if j["op"] == "buf":
            sizes[j["name"]] = (
                j.get("n", 0)
                * BYTES.get(j["kind"], 2 if "bf16" in j else j.get("digits", 1))
                * (cards if j.get("each") else 1)
            )
        elif j.get("name") == "fetch" and not j["bufs"]["out"].startswith("packed "):
            path = folder / j["args"]["file"]
            path.parent.mkdir(parents=True, exist_ok=True)
            with open(path, "wb") as file:
                file.truncate(size := sizes[j["bufs"]["out"]])
            if packed and "routed" in path.name:
                with open(f"{path}.packed", "wb") as file:
                    file.write(struct.pack("<4Q", n := size // cards // 2, 16, 10, others := n // 1024))
                    file.truncate(cards * (256 + 2048 + n * 10 // 8 + 8 * others))


def main(folder, program, *more):
    link(f"{folder}/prove")
    make_up_files(program, Path(folder), "--packed" in more)
    if tape := os.environ.get("TAPE_FOLDER"):  # The loader reads a tape's real files.
        shutil.copytree(tape, f"{folder}/tape", dirs_exist_ok=True)
    if more and more[0].endswith(".json"):
        shutil.copy(more[0], f"{folder}/private.json")
        more = more[1:]
    return subprocess.call(
        [
            f"{folder}/prove",
            program,
            "/dev/null",
            "--weights",
            os.environ.get("WEIGHTS", folder),
            *["--keep", folder, "--test-keys"] * json.loads(next(open(program)))["toy"],
            *["--memory"] * ("--batches" not in more),
            *more,
        ]
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as folder:
        sys.exit(main(folder, *sys.argv[1:]))
