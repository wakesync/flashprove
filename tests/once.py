# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The one-time proof on the CPU. It must pass for made-up weights of a format, and fail once an entry leaves it.

python3 tests/once.py [CARDS [SETTINGS]]
"""

import json
import subprocess
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ints.settings import save
from plan import once
from plan.function import Function, axes

cards = int(sys.argv[1]) if sys.argv[1:] else 2
out, once.SMALL, once.AT_ONCE = ROOT / f"out/once{cards}", 8, 3000
(out / "floats").mkdir(parents=True, exist_ok=True)
EVEN, WIDE, SQUARES = tuple(range(-300, 301, 2)), 10**6, 96 * 100**2

F, (line, entry) = Function(
    "test", cards, once=True, limbs=4, weight_running=2**15 - 1024, **json.loads(sys.argv[2] if sys.argv[2:] else "{}")
), axes(line=24, entry=96)
w = F.weights(
    "all",
    {"even": ((F.card, line), entry, 2), "wide": (line, entry, 3), "short": (line, entry, 1), "few": (line, (), 1)},
)
floats = F.weights("floats", {"finite": ((F.card, line), entry, "bf16"), "quarters": (line, entry, "bf16")})
F.fetch(w, floats)
F.wait(w, floats)
facts = once.Once(F)
facts.member(w["even"], EVEN)
facts.within(w["wide"], -WIDE, WIDE)
facts.within(w["short"], -128, 127)
facts.room(SQUARES - (w["short"] * w["short"]).sum(entry), SQUARES)
facts.within(w["few"], 0, 32)
facts.bf16(floats["finite"])
facts.within(facts.bf16(floats["quarters"], 0, 3, unit=2).sum(entry), 1, 96)
facts.prove()
F.finish(out / "program", setup=out / "setup")
assert "audit passed" in (report := F.report()), report


def accepted(**last):
    for key, values in {"even": EVEN, "wide": [-WIDE, 5, WIDE], "short": [100, -100], "few": [1, 4, 32]}.items():
        x = np.resize(values, w[key].array.size * (cards if w[key].card else 1))
        x[-1] = last.get(key, x[-1])
        save(out / "all" / key, x, w[key].array.buffer.digits)
    for key, values in {"finite": [-0.0, *(255 * (-2.0) ** np.arange(-141, 121))], "quarters": [0, 0.5]}.items():
        x = np.resize(np.float32(values), floats[key].file.size * (cards if floats[key].card else 1))
        x[-1] = last.get(key, x[-1])
        x.view(np.uint16)[1::2].tofile(out / "floats" / key)
    for prover, program in ("tests/commit.py", "setup"), ("cpu/prove", "program"):
        subprocess.run(
            [ROOT / prover, out / program, out / "proof", "--test-keys", "--keep", out, "--weights", out], check=True
        )
    return not subprocess.call(
        [ROOT / "verifier/target/release/verifier", "--toy", out / "program", out / "proof", "--keep", out]
    )


if sys.argv[2:]:
    sys.exit(not accepted())
for key, x in ("even", 1), ("even", 302), ("wide", WIDE + 1), ("wide", -WIDE - 1), ("short", 101), ("few", 64):
    assert not accepted(**{key: x}), ("false accept", key, x)
for key, x in (
    ("finite", np.inf),
    ("finite", np.nan),
    ("quarters", 0.125),
    ("quarters", -0.25),
    ("quarters", 0.75),
    ("quarters", 2.0**63),
):
    assert not accepted(**{key: x}), ("false accept", key, x)
assert accepted()
print("ok")
