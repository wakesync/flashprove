# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a checkpoint into the far function's frame, as functions/exact/frame.py does.

    python3 -m functions.far.frame CHECKPOINT FOLDER [setting=value ...]

A layer that turns q and k must see only its own chunk, since turns count from the chunk's start. The others see far, and the frame names them.
With long=true it is for the exact function in this frame. Only private.json differs.
"""

import json
import sys

import numpy as np

from functions.exact import frame
from functions.exact.format import GRID, HEAD, turns_of
from functions.exact.frame import pieces
from functions.exact.rules import settings
from functions.far.tokens import HEAT_GRID, HEATS, WIDE, public_words
from functions.far.record import sees_far


def cut(x, grid):
    """To 16 bits, and to a multiple of 2^grid."""
    exponents = np.maximum(np.frexp(x)[1] - 16, grid)
    return np.ldexp(np.rint(np.ldexp(x, -exponents)), exponents)


class Filler(frame.Filler):
    def __init__(self, *args):
        super().__init__(*args)
        c, chunk, self.live = self.model.config, turns_of(self.frame), {"near": [], "far": []}
        assert self.model.family == "llama4_text" and c.get("attention_chunk_size", chunk) == chunk == c.get(
            "floor_scale", chunk
        ), "this takes Llama 4 alone, with chunks of as many positions as the frame has turns"

    def write(self, name, array):
        """A file that is right already stays as it is."""
        if not (path := self.folder / name).exists() or path.read_bytes() != array.tobytes():
            super().write(name, array)

    def idle(self, name, source):
        if self.frame.get("long"):
            return super().idle(name, source)
        heads, sources, c, layer = self.frame["heads"], self.frame["sources"], self.model.config, int(name[5:])
        live, keys = c["num_attention_heads"] if source else 0, c["num_key_value_heads"]
        for kind in ["near", "far"][: 1 + self.far]:
            self.live[kind] += [seat * self.frame["layers"] + layer for seat in range(-(-live // self.frame["cards"]))]
        self.repeats(name + "/", "q/turned q_sums o/mixed o/far_mixed", live * HEAD, heads * HEAD)
        self.repeats(name + "/", "k/turned v/value v/codes k_sums", live and keys * HEAD, sources * HEAD)
        for side, own, room in ("q", live, heads), ("k", live and keys, sources):
            self.repeats(
                f"{name}/{side}_",
                "codes/codes codes/looks codes/mantissa codes/power codes/scale codes/top",
                own * HEAD,
                room * HEAD,
                -2,
            )

    def attention(self, name, source, rotary):
        c, about = self.model.config, self.about
        far = self.far = not rotary if source else sees_far(int(name.removeprefix("layer")), self.frame)
        heard = self.projections(name, source)
        heard[c["num_attention_heads"] if source else 0 :] = 0
        self.write(name + "/heard", pieces(heard))
        self.idle(name, source)

        angles = np.outer(np.arange(turns_of(self.frame)), about["frequencies"]) * (not far)  # in idle layers too
        scale = frame.scale_of(self.model)
        words = {
            "turn_" + key: cut(x, grid) for key, x, grid in zip("kq", self.turns(angles, scale, name, False), (GRID, GRID - HEAT_GRID))
        }
        warm = bool(far and c.get("attn_temperature_tuning", True))
        words["heat"] = cut(1 + warm * c.get("attn_scale", 0.1) * np.log1p(np.arange(HEATS)), HEAT_GRID).clip(max=2)  # No request reads such.
        self.check(name, {"far": far} | {key: x / 2**HEAT_GRID for key, x in words.items()})
        for key, x in words.items():
            self.write(f"{name}/{key}", pieces(x, 2))
        self.write(name + "/far", pieces([far] * 8))

    def check(self, name, words):
        for key, x in public_words(int(name.removeprefix("layer")), self.frame).items():
            own, x = (words[key], [x, 0]) if "turn" in key else (np.ravel(words[key])[: np.size(x)], x)
            assert np.all(own == x), f"{name}/{key} isn't the public one"

    def fill(self):
        super().fill()
        if self.frame.get("long"):
            return
        private = json.loads((self.folder / "private.json").read_text())
        private["config"]["live"] = {kind: sorted(units) for kind, units in self.live.items()}
        heads, keys, cards = (
            self.model.config["num_attention_heads"],
            self.model.config["num_key_value_heads"],
            self.frame["cards"],
        )
        private["config"]["own_sources"] = max(
            len({i % keys for i in range(card, heads, cards)}) for card in range(cards)
        )
        (self.folder / "private.json").write_text(json.dumps(private))


if __name__ == "__main__":
    own = settings(sys.argv[3:])
    Filler(WIDE | own | {"ends": WIDE["ends"] | own.get("ends", {})}, *sys.argv[1:3]).fill()
