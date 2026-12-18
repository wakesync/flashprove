# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Members of a toy class give texts, to which just their own files are held.

python3 tests/opened.py FOLDER
"""

import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ints.known import Misfit
from functions.menu.held import Held
from functions.menu.member import written
from functions.menu.narrowed import small_weights
from statement import derive, fitted, spec

top, names = Path(sys.argv[1], "work").resolve(), ("llama", "narrow", "uneven", "plainer", "broader")
if not top.with_suffix(".json").exists():
    subprocess.run(["env", "TINY=1", "FEW=1", sys.executable, ROOT / "tests/menu.py", "made", *names, json.dumps({"folder": str(top), "fixed": 8})], check=True)
c = json.loads(top.with_suffix(".json").read_text())


def holds(text, files, name):
    s = fitted.read(re.sub("0x.{64}", "0x" + spec.hashed(*files.values()), text), files)
    own, model = c | derive.narrowing(s), json.loads((top / name / "model.json").read_text())
    try:
        return Held(own, model | {"small": small_weights(own, top / name)}, top / name)
    except Misfit:
        pass


for name, other in zip(names, names[1:] + names):
    for public in True, False:
        text, files = written(c, json.loads((top / name / "model.json").read_text()), top / name, public)
        assert holds(text, files, name) and not holds(text, files, other) and (b"[]" in files["constants"]) == public, name
        assert not public or not holds(text, {"": re.sub(rb'(Embedding.norm.eps":)', rb"\g<1>1", files["constants"])}, name)
print("ok")
