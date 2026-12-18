# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The texts in examples/, for commands that offer them by name. No key follows from a name."""

import atexit
import re
import shutil
from functools import cache
from pathlib import Path
from tempfile import mkdtemp

from statement import derive, keys, spec, specified

FOLDER = Path(__file__).resolve().parent.parent / "examples"


def model_of(plan):
    return plan if (FOLDER / f"{plan}.model").exists() else re.sub(r"^long-|-(\d+K|packed|classifier|quiet|served|single)", "", plan)


def files_of(plan):
    """Model, constraints and parameters."""
    (first, *_), last, model = plan.split("-"), plan.rpartition("-")[2], model_of(plan)
    rules = next((x for x in (plan, f"{first}-{last}", model, first) if (FOLDER / f"{x}.constraints").exists()), plan)
    return [FOLDER / f"{name}.{ending}" for name, ending in zip((model, rules, plan), ("model", "constraints", "par"))]


def laid():
    """A folder that has the files under their digests."""
    atexit.register(shutil.rmtree, folder := Path(mkdtemp()))
    [(folder / name).write_bytes(x) for name, x in specified.named_files(FOLDER.glob("*.model")).items()]
    return folder


def plans():
    return sorted(x.stem for x in FOLDER.glob("*.par"))


@cache
def listed(plan):
    """Spec and parameters."""
    return specified.given(*files_of(plan))


def name_of(texts):
    """The plan that has these, but for links."""
    bare = lambda x: x | {"par": keys.linked(x["par"])}
    return texts and next((x for x in plans() if bare(specified.texts(*listed(x))) == bare(texts)), None)


def common(plan):
    """The model's part of a record in bf16, without sizes."""
    return {key: x for key, x in derive.model(listed(plan)[0])[0].items() if key not in ("shape", "turns")}


def some(par, names):
    return spec.changed(par, keys=("list", tuple(x for name, x in derive.named_keys(par).items() if name in names)))


def searched(par, commitment=False):
    """Without the sizes that were found for other texts."""
    free = tuple(spec.changed(x, byte_price="usual", circuit="search", matrices="usual") for x in spec.get(par, "keys")[1])
    own = spec.get(par, "commitment")
    return spec.changed(par, keys=("list", free), commitment=spec.changed(own, circuit="search") if commitment else own)
