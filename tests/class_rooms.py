# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The published class with all its rooms but few layers passes both audits on samples: python3 tests/class_rooms.py OUT [LAYERS [MORE OF THE RECORD]]"""

import json
import sys
from functools import partial
from pathlib import Path

sys.path[0] = str(Path(__file__).resolve().parent.parent)
import kit
import record

model = {"function": "menu", "frame": "round"} | json.loads([*sys.argv[3:], "{}"][0])
out, fewer = Path(sys.argv[1]).resolve(), {"layers": int([*sys.argv[2:], 2][0]), "words": 2**23 << ("rooms" in model)}
(c := kit.classes.listed(model["frame"]) | fewer).pop("pattern")
model = kit.laid(model | {"frame": c, "settings": out}, out / "plan")
kit.plan(model, out / "plan", partial(record.planner, model, toy=False), tapes={"proof": "13 5 12 40 134"})
for path in kit.of_rooms(out / "plan", "audit"):
    print(report := path.read_text())
    assert "class passed" in report
assert all(("shut" in json.loads(next(x.open()))) == (x.parent.name == "to8K") for x in out.glob("plan/to*/proof.jsonl"))
print("ok")
