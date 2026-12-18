# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up members keep the facts of their class's one-time proof, and changed ones are refused at the right fact.

python3 tests/held.py DIR
"""

import json
import sys
from pathlib import Path

import numpy as np

import menu
from functions.menu.held import Held, Misfit

out = Path(sys.argv[1], "held").resolve()
out.exists() or menu.main("made", "llama", "uneven", "broader", json.dumps({"folder": str(out)}))
c = json.loads(out.with_suffix(".json").read_text())


def said(name, change=lambda layer: None, file=None):
    model, path = json.loads((out / name / "model.json").read_text()), file and (out / name / file).resolve()
    change(model.get("settings", {"layers": [0, 0]})["layers"][1])
    old = path and path.read_bytes()
    try:
        path and path.write_bytes((b"\x7f" * 512 + b"\x80" * 512) * 2 + old[2048:])
        Held(c, model, out / name)
    except (Misfit, AssertionError) as reason:
        return str(reason)
    finally:
        path and path.write_bytes(old)


def times(n, *keys):
    def change(x):
        for key in keys[:-1]:
            x = x[key]
        x[keys[-1]] = np.array(np.array(x[keys[-1]], object) * n // 64).tolist()

    return change


assert not any(map(said, ("llama", "uneven", "broader")))
for name, how, wanted in (
    ("broader", times(32, "more", "lines", "o"), "line * line"),
    ("broader", times(8, "q", "reach"), "ints_root"),
    ("broader", times(2**20, "keep"), "holds(7)"),
    ("llama", "layer1/ints/gate", "gauge"),
    ("llama", "layer1/ints/routed_up", "gauge"),
    ("llama", "head/unused", "the ends"),
    ("llama", times(2**12, "q", "scale"), "layer1"),
    ("uneven", "layer1/super/grade", "layer 1"),
):
    assert wanted in (found := said(name, **{"file" if type(how) is str else "change": how}) or "nothing"), (
        name,
        wanted,
        found,
    )
    print(found)
c["ints"]["limits"]["end"] = 4
assert "holds(digits" in said("llama")
print("ok")
