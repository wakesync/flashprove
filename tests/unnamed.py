#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Keys follow from the texts alone: a tree without examples and lists plans the same from texts without their names, unless plan/written.txt lists a program.

    tests/unnamed.py DIR [MODEL ...]

The planners' commands are compared for all examples whose files are here, and whole keys for the toy and each MODEL with the texts beside it.
"""

import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
LISTS = "run/plans.sums", "run/lean.sums", "client/kits.txt", "proved/programs.sums", "plan/written.txt"


def commands(folder):
    import record
    from statement import derive, specified

    model = derive.recorded(*specified.given(*sorted(x for x in folder.iterdir() if x.is_file())), folder) | dict(moves=True, plans=True)
    rooms = [x for x, _ in record.rooms(model).values()] or [model]
    return json.dumps([model, [record.planner(x, name, Path("out"), False) for x in rooms for name in ("proof", "ranges")]], default=str)


def written(out, texts, files):
    (out / "files").mkdir(parents=True)
    [(out / name).write_text(x) for name, x in texts.items()]
    [(out / "files" / name).write_bytes(x) for name, x in files.items()]
    return sorted(map(out.joinpath, texts))


if sys.argv[1] == "commands":
    sys.exit(print(*(commands(x) for x in sorted(Path(sys.argv[2]).iterdir())), sep="\n"))
from own import scratch
from run import examples
from statement import derive, schemes, specified

out = scratch(Path(sys.argv[1])).resolve()
shutil.copytree(ROOT, bare := out / "tree", symlinks=True, ignore=shutil.ignore_patterns(".git", "examples", "out*", "build", "notes", "lean", "deps"))
shutil.copytree(ROOT / "proved/out", bare / "proved/out", symlinks=True)
[(bare / x).write_text("") for x in LISTS]
with open(bare / "plan/pinned.py", "a") as file:
    file.write("globals().update({key: type(x)() for key, x in globals().items() if key.isupper()})\n")
for name in examples.plans():
    if not (schemes.missing((own := examples.listed(name))[0]) or derive.is_toy(own[1])):
        written(out / "texts" / name, specified.texts(*own), specified.named_files(examples.FOLDER.glob("*.model")))
said = [subprocess.check_output([sys.executable, x / "tests/unnamed.py", "commands", out / "texts"], cwd=x) for x in (ROOT, bare)]
assert said[0] == said[1] and said[0].count(b"\n") > 5, "the commands differ"
for i, name in enumerate([ROOT / "examples/toy", *(x.removesuffix(".model") for x in sys.argv[2:])]):
    paths = [f"{name}.{x}" for x in ("model", "constraints", "par")]
    plain = written(out / f"plain{i}", specified.texts(*specified.given(*paths)), specified.named_files(paths))
    for tree, texts in (ROOT, paths), (bare, plain):
        words = tree / "run/index.py", *texts, out / f"keys{i}.{tree.name}", "--prover", "--unkept", *["--toy"] * (not i)
        subprocess.run([sys.executable, *words], check=True, stdout=subprocess.DEVNULL)
    sums = [{x.relative_to(y): x.read_bytes() for x in y.rglob("*.jsonl*") if x.suffix != ".audit" and x.exists()} for y in out.glob(f"keys{i}.*/prover")]
    assert sums[0] == sums[1] and sums[0], f"the keys of {name} differ"
print("ok")
