# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The far function on a small made-up model.

python3 tests/long/far.py FOLDER [setting=value ...] [a kind of weights]
python3 tests/prove.py FOLDER OUT cpu/prove --model functions/far/model.py
"""

import sys
from pathlib import Path

sys.path += map(str, Path(__file__).resolve().parents[:2][::-1])
import exact
from far_tokens import SMALL, write
from functions.exact.rules import settings
from functions.far.rules import TOY, Far
from functions.far.total import Total


def kind(config):
    return Total if config.get("total") else Far


if __name__ == "__main__":
    folder = Path(sys.argv[1])
    config = {"slots": 2} | SMALL | TOY | settings(sys.argv)
    config = write(folder, config, min(exact.KINDS.keys() & sys.argv, default="usual")) | {"slots": config["slots"]}
    F = kind(config)(config, **config.pop("engine", {})).run()
    F.finish(folder / "program", setup=folder / "setup")
    print(F.report())
