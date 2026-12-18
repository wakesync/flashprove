# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Settings become a text with files, and come back from it.

python3 tests/fitted.py [FOLDER of run/convert.py ten, whose text must be examples/fastest.model]
"""

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path[:0] = str(ROOT), str(ROOT / "tests")
import ints
from functions.ints.cells import lengthened, served
from statement import constants, fitted, spec
from statement.specified import with_files


def read(text, files, **changes):
    file, name = constants.written(json.loads(files["constants"]) | changes)
    return with_files(spec.read(text.replace(spec.hashed(files["constants"]), name)), {name: file})


toy = lambda: ints.made_up_settings(ints.SIZES["small"][0], 4)
for own in toy(), served(toy(), "longer"), lengthened(served(toy(), "unsigned"), 512, 8, even=True), lengthened(served(toy(), "bent"), 512, 8, keys=128):
    back = fitted.settings(read(*fitted.written(own)))
    assert fitted.written(back) == fitted.written(own)
text, files = fitted.written(own)
assert fitted.settings(read(text, files, **{"MLP.down_scale": 3}))["layers"][0]["halves"][0]["weight"] == 3
for old, new, field in (
    ("first_kv = int(23)", "first_kv = int(22)", "Attention.first_kv"),
    ("Head.scale", 2, "Head.scale"),
    ("Head.mask_bits", 24, "Head.mask_bits"),
    ("MLP.gate_up.nonlinearity_bound", "none", "CodedLinear.nonlinearity_bound"),
    ("MoE.shared.gate_up.max_sum", 5, "CodedLinear.max_sum"),
    ("Attention.v.flag", "none", "clamped.flag"),
    ("MLP.down_scale", [1, 2, 1, 1], "MLP.down_scale"),
    ("MoE.norm.code", "code9x3", "RMSNorm.code"),
    ("scale = 0.1", "scale = 0.2", "log_position.scale"),
    ("period = 512", "period = 256", "RoPE.period"),
    ("pos = rope", "pos = rope, score_scale = private", "Attention.score_scale"),
):
    try:
        sys.exit(fitted.settings(read(text, files, **{old: new}) if "=" not in old else read(text.replace(old, new, 1), files)) and f"{new} passed")
    except spec.Error as why:
        assert str(why).startswith(field), why
for folder in sys.argv[1:]:
    s, own = read(*fitted.written(folder)), json.loads(Path(folder, "settings.json").read_text())
    assert json.dumps(own) == json.dumps({key: x for key, x in fitted.settings(s).items() if key != "words"})
    assert len(short := fitted.settings(read(*fitted.written(folder, 20000)))["warmth"]) == 4 and short == own["warmth"][:4]
    assert spec.digest(s) == spec.digest(spec.read(Path(ROOT, "examples/fastest.model").read_text()))
print("Texts and settings agree.")
