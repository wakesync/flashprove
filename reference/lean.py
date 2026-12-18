# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Lean's program kle, which runs the definition in lean/KL/Eval*.lean on a member (member.py)."""

import json
import subprocess
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory

import numpy as np

from reference.constraints import Judge
from reference.member import written
from statement import spec


def called(*given):
    done = subprocess.run([*map(str, given)], capture_output=True, text=True)
    if done.returncode or done.stderr:
        raise ValueError(done.stderr[:2000].strip().removeprefix("NO: ") or f"kle ended with {done.returncode}")
    return done.stdout.splitlines()


def laid(folder, m, s=None, files={}, blocks=()):
    """The member, and the texts with their files. Gives what kle takes."""
    (folder := Path(folder)).joinpath("files").mkdir(parents=True, exist_ok=True)
    written({"start_token": spec.start(s) if s else "any"} | m | {"blocks": [*blocks]}, folder / "member.json")
    for name, x in (files | {a: b for x in files.values() if type(x) is spec.Spec for a, b in x.files.items()}).items():
        x = f"spec 3\n{spec.canonical(x)}".encode() if type(x) is spec.Spec else x
        (folder / "files" / name).write_bytes(x if type(x) is bytes else json.dumps(x, separators=",:").encode())
    s and (folder / "spec").write_text("".join(spec.texts(s).values()))
    return folder / "spec", folder / "files"


def passed(program, folder, tokens):
    """Taps (integers or Fractions), logits and saturations."""
    *lines, flags = called(program, "pass", Path(folder, "member.json"), *tokens)
    number, n = lambda x: Fraction(x) if "/" in x else int(x), len(tokens)
    *taps, logits = (np.array([[*map(number, x.split())] for x in lines[i : i + n]], object) for i in range(0, len(lines), n))
    return taps, logits, np.array(flags.split()) == "1"


def said(program, folder, requests):
    """The lines of ./fp eval --gaps, with bits as pairs in the order of the texts."""
    return map(json.loads, called(program, "eval", Path(folder, "member.json"), requests, Path(folder, "spec"), Path(folder, "files")))


def says(program, s, served, requests, judge=None):
    """The same, with the names of ./fp eval."""
    asks = lambda x: vars(Judge(x, judge.opening, judge.model["depth"] + 1)) | dict(member=judge.model | {"start_token": spec.get(x, "start_token")})
    own = served.block.secrets(served.model["d_model"], served.model["vocab"]) | {a: asks(x) for a, x in spec.of_kind(s.blocks, "Judge").items()}
    with TemporaryDirectory() as folder:
        laid(folder, served.model, s, s.files, [own] * len(s.blocks))
        for x in said(program, folder, requests):
            yield x | {"bits": {"policy" if name == "flag" else name: y for name, y in x["bits"]}}


def agrees(own, said):
    if other := [key for key, x in own.items() if x != said[key]]:
        raise ValueError(f"Lean gives other {', '.join(other)}")
