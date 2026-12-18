# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The hybrid function on a small made-up model.

    python3 tests/hybrid.py FOLDER [setting=value ...] [a kind of weights] [pass | check | once]
    python3 tests/prove.py FOLDER OUT cpu/prove --model functions/hybrid/model.py

As exact.py. The setting model may hold blocks, the model's pattern (with G a Llama's). With "check" the prover names the first rule that fails.
"""

import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from functions.exact.frame import made_up as llama
from functions.hybrid import experts, scan
from functions.hybrid.frame import Filler, made_up
from functions.hybrid.once import Once
from functions.hybrid.rules import TOY, Hybrid, settings
from exact import KINDS, write_texts

SMALL = TOY | {"kinds": ["", "ME", "M", "*E"], "slots": 1, "positions": 64, "ends": None}


def write_weights(c, folder, kind):
    sizes = (
        c | {"vocabulary": c["ends"]["lines"] if c["ends"] else 8, "blocks": "".join(c["kinds"])} | c.pop("model", {})
    )
    if "G" in sizes["blocks"]:
        sizes["layers"] = sizes["blocks"].count("G")
        llama(
            folder / "checkpoint",
            lambda name, shape: kind(shape),
            *(sizes[key] for key in "layers width heads sources neurons experts vocabulary".split()),
        )
    else:
        made_up(
            folder / "checkpoint",
            lambda name, shape: kind(shape),
            *(sizes[key] for key in ("blocks", "width", "heads", "sources", "vocabulary")),
            *({key: sizes[key] for key in part.TOY} for part in (scan, experts)),
        )
    (filler := Filler(c | {"unlike": True}, folder / "checkpoint", folder)).fill()
    write_texts(c | {"layers": len(c["kinds"])}, folder, kind, filler, sizes)


if __name__ == "__main__":
    folder, config = Path(sys.argv[1]), SMALL | settings(sys.argv)
    write_weights(config, folder, KINDS[min(KINDS.keys() & sys.argv, default="usual")])
    engine = config.pop("engine", {})
    F = Hybrid(config, plan="pass" not in sys.argv, balance="check" in sys.argv, **engine).run()
    if F.plan:
        F.finish(folder / "program", setup=folder / "setup")
        print(F.report())
    else:
        F.program.write(folder / "program")
    if "once" in sys.argv:
        (F := Once(config, **engine).run()).finish(folder / "once")
        print(F.report())
