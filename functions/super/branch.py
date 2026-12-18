# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Super by itself, in a small proof.

    python3 -m functions.super.branch WEIGHTS FOLDER

gives converted weights the branches' vocabulary. The prover then takes FOLDER as its weights.
"""

import sys

from functions.ends.rules import WIDE_WORDS
from functions.padding import Filler
from functions.super.rules import Super, own as told
from plan.tensors import size

START = 10  # <|im_start|>, with which Super's chats begin; for folders that don't tell


def fill(weights, folder, config=None, words=WIDE_WORDS):
    config = config or told(weights)
    filler, own, width = Filler(weights, folder), config["ends"], config["width"]
    for file in *filler.weights.glob("layer*"), *filler.weights.glob("safeguard/[wp]*"):
        filler.path(file.relative_to(filler.weights)).symlink_to(file)
    features = size(Super(config | {"pattern": "E", "slots": 1}, plan=False).ends().inputs) // width
    filler.ends(words, width, width, own["lines"], own["vocabulary"], own["stops"], own.get("start", START), features)
    filler.finish()


if __name__ == "__main__":
    fill(*sys.argv[1:])
