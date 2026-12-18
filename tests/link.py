# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Links commitments of made-up weights on the CPU.

    python3 tests/link.py [CARDS]

The verifier must accept the link and a batch on an equal copy, and refuse the batch if the copy differs in a single entry.
A copy must stop serving when its tails are used up.
"""

import os
import subprocess
import sys
from functools import partial
from itertools import takewhile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from plan.audit import audit
from plan.function import Function, axes
from plan.link import plan
from plan.named import name_after

cards = int(sys.argv[1]) if sys.argv[1:] else 2
out = ROOT / f"out/link{cards}"
(out / "master").mkdir(parents=True, exist_ok=True)
os.chdir(out)
RUNNING = dict(weight_running=384, running_width=1)
MODELS = [{"both": {"long": (5, 320), "short": (2, 7)}, "first": {"long": (3, 160)}}]
for model in MODELS:
    for name, tensors in model.items():
        Path(name).mkdir(exist_ok=True)
        for key, (rows, length) in tensors.items():
            data = os.urandom(cards * rows * length)
            Path(name, key).write_bytes(data)
            Path(name, key + ".changed").write_bytes(data[:-1] + bytes([data[-1] ^ 1]))


class OnlyWeights(Function):
    def finish(self):
        for w in self.commitments:
            self.engine.open_weights(w.handle)
        self.engine.open_all()


def function(model, **options):
    F = OnlyWeights("test", cards, **RUNNING | options)
    for name, tensors in model.items():
        w = F.weights(
            name, {key: ((F.card, axes(line=rows)), axes(entry=length), 1) for key, (rows, length) in tensors.items()}
        )
        F.fetch(w)
        F.wait(w)
    return F


def prove(program, keep=".", check=True):
    return (
        subprocess.run(
            [
                ROOT / "cpu/prove",
                program,
                "proof",
                "--keep",
                keep,
                "--weights",
                ".",
                "--weights-key",
                keep + "/key",
                "--master-key",
                "master/key",
            ],
            check=check,
        ).returncode
        == 0
    )


def accepted(program):
    run = subprocess.run(
        [ROOT / "verifier/target/release/verifier", "--toy", program, "proof", "--keep", "."],
        capture_output=True,
        text=True,
    )
    print(run.stdout.splitlines()[-1])
    return not run.returncode


def serves(setup, change=lambda lines: None):
    """'change' alters the lines that make the master's rows. The verifier plans its link from the true setup."""
    for head in *Path().glob("*.head"), *Path("master").glob("*.head"):
        head.unlink()
    for key in "key", "master/key":
        Path(key).write_bytes(os.urandom(32) + b"keyed streams".ljust(72, b"\0") * (key == "key"))
    [*map(Path.unlink, Path().rglob("*.head"))]
    change((master := setup()).lines)
    master.write("master/setup"), setup().write("setup"), setup().write("setup0")
    plan("master/setup").write("link"), plan("setup0").write("link0"), name_after("link", "link0")
    assert "passed" in (report := audit("link0")), report
    prove("master/setup", "master"), prove("setup"), prove("link")
    assert accepted("link0")
    return prove("batch", check=False) and accepted("batch")


def other_entry(file, lines):
    for line in lines:
        if line.op == "call" and line.fields["args"]["file"] == file:
            line.fields["args"] = {"file": file + ".changed"}


F = function(MODELS[0])
F.finish()
F.program.write("batch")
for file in "both/long", "both/short":
    assert not serves(F.setup, change=partial(other_entry, file)), "false accept"
assert serves(F.setup)
prove("link")  # Another program, even with the same lines, has other coins.
Path("link1").write_text(Path("link0").read_text().replace('"name":"', '"name":"other ', 1))
assert accepted("link0")
assert not accepted("link1"), "false accept"
Path("tie").write_text("".join(takewhile(lambda x: '"op":"open"' not in x, open("link"))))
assert [prove("tie", check=False) for _ in range(6)] == [True] * 5 + [False], "a pad hides 16 points"
assert not all(prove("batch", check=False) for _ in range(20))
other_entry("both/long", (other := F.setup()).lines)
other.write("other")
Path("weights.head").unlink()
assert not prove("other", check=False), "used tails hide other weights"
print("ok")
