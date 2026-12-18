# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Makes a one-time program thin, with its tape and its index (spec/PROTOCOL.md, section 13).

    python3 -m plan.first_visit plan PROGRAM TAPES MODULE WORD ...    runs a planner that writes PROGRAM, with THIN set to sizes that fit
    python3 -m plan.first_visit pair PROGRAM LINK                     lets both bind both plans, before either proves
    python3 -m plan.first_visit seal PROGRAM TAPES FOLDER [PROVER]    commits the index in FOLDER, for the option --index, checks its seal and writes PROGRAM.seal

TAPES is the folder "tapes" among a prover's weights.
"""

import json
import os
import subprocess
import sys
from pathlib import Path

from plan import indexer, thin
from plan.audit import audit
from plan.equation import coming
from plan.moves import kernel
from plan.taped import ROOMY, all_compiled, fitting, with_tapes

ROOT = Path(__file__).resolve().parent.parent
VERIFIER = ROOT / "verifier/target/release/verifier"


def run(*words, ends=(0,)):
    done = subprocess.run([*map(str, words)], stdout=subprocess.PIPE, text=True)
    if done.returncode not in ends:
        sys.exit(
            f"{Path(words[0]).name} fails: {'it was killed, most likely for want of memory' if done.returncode == -9 else done.stdout[-600:]}"
        )
    return done.stdout


def header_of(path):
    with open(path) as file:
        return json.loads(next(file))


def indexed(path):
    """Writes the setup of the program's index, and the check of its seal."""
    indexer.own_setup(header_of(thin.public(path))).write(f"{path}.index.setup")
    indexer.plan(f"{path}.index.setup").write(f"{path}.index")
    print(report := audit(f"{path}.index"))
    "FAILS" in report and sys.exit(f"{path}.index fails its audit")


def fitted(path, tapes, write, sizes=None, again=True):
    """write(environment) runs the planner. Returns the tape's sizes; with these given, one run is enough."""
    with_tapes(path, write, os.environ | {"THIN": sizes or ROOMY})
    folders = [Path(tapes, name) for name in header_of(path)["tape"]["folders"]]
    records, fits = all_compiled(path, folders)
    if not sizes or again and not all(fits):
        return fitted(path, tapes, write, fitting(records, header_of(path)), False)
    if not all(fits):
        sys.exit(f"the tape of {path} has no room")
    thin.seal(path, folders)
    for folder, file in zip(folders, header_of(path)["tape"]["files"]):
        Path(tapes, file).unlink(missing_ok=True)
        Path(tapes, file).symlink_to(f"{folder.name}/addresses")
    indexed(path)
    Path(f"{path}.seal").unlink(missing_ok=True)
    return sizes


def plan(path, tapes, *words):
    print(
        fitted(
            path,
            tapes,
            lambda env: subprocess.run([sys.executable, "-m", *words], env=env, check=True),
            coming()["thin"],
        )
    )


def pair(once, link):
    """The kernel's statement has one prefix for a stack."""
    is_thin = Path(f"{once}.thin").exists()
    name_index(link, header := header_of(once))
    plans = header.get("written") or "".join(
        thin.digest(Path(f"{path}.thin").read_bytes() if is_thin else thin.bare(path)) for path in (once, link)
    )
    plans += kernel.of_pair(once, link)
    for path in once, link:
        bind(path, plans, is_thin)
    if Path(f"{once}.moves").exists():
        Path(f"{once}.moves.bound").write_text(plans.encode().hex() + "\n")
    Path(f"{link}.moves.bound").unlink(missing_ok=True)


def name_index(link, header):
    """A link binds the index of its stack's one-time program, and has its label."""
    new = {key: header[key] for key in ("index", *thin.STAMP) if key in header}
    for file in filter(Path.exists, (Path(f"{link}{end}") for end in ("", ".thin"))):
        old, lines = file.read_text().split("\n", 1)
        own = {key: x for key, x in json.loads(old).items() if key in new or key not in thin.STAMP} | new
        own == json.loads(old) or thin.rewrite(file, thin.text(own) + "\n" + lines)


def bind(path, plans, is_thin=True):
    is_thin and Path(f"{path}.bound").write_text(plans + "\n")
    for file in {*map(Path, (path, thin.public(path)))}:
        header, lines = file.read_text().split("\n", 1)
        thin.rewrite(file, thin.text(json.loads(header) | {"plan": plans}) + "\n" + lines)


def committed(setup, weights, folder, prover=ROOT / "build/prove"):
    """Commits an index in FOLDER, and returns its seal."""
    run(prover, setup, Path(folder, "unused"), "--index", folder, "--weights", weights)
    Path(folder, "unused").unlink(missing_ok=True)
    return Path(folder, "index.seal").read_bytes()


def checked(check, tapes, seal):
    """A seal counts once the direct verifier has found its answers true."""
    run(VERIFIER, check, os.devnull, "--seal", seal, "--tapes", tapes, "--toy")


def sealed(path, tapes, folder, prover=ROOT / "build/prove"):
    Path(folder).mkdir(exist_ok=True)
    seal = committed(f"{path}.index.setup", Path(tapes).parent, folder, prover)
    checked(f"{path}.index", tapes, Path(folder, "index.seal"))
    Path(f"{path}.seal").unlink(missing_ok=True)
    Path(f"{path}.seal").write_bytes(seal)


if __name__ == "__main__":
    {"plan": plan, "pair": pair, "seal": sealed}[sys.argv[1]](*sys.argv[2:])
