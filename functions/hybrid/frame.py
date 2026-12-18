# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a checkpoint of Nemotron's or Llama's kind into the frame, as ../exact/frame.py does.

python3 -m functions.hybrid.frame CHECKPOINT FOLDER [setting=value ...]

For timing, taken=N puts in only what fits, after the first "skipped" blocks, and only as many experts as there is room for.
"""

import json
import sys
from pathlib import Path
from types import SimpleNamespace

import numpy as np

from functions.exact import frame
from functions.exact.families import Model
from functions.exact.format import HEAD, LONGEST
from functions.exact.frame import pieces
from functions.hybrid.experts_frame import ExpertsFiller, made_up_experts
from functions.hybrid.format import layers_of
from functions.hybrid.rules import WIDE, settings, with_kinds
from functions.hybrid.scan_frame import ScanFiller, made_up_scan

NAMES = {"model.embed_tokens.weight": "backbone.embeddings.weight", "model.norm.weight": "backbone.norm_f.weight"}
BEGINS = {"nemotron_h": 10, "llama4_text": 200_000}  # the first token of each chat, if the setting begins names none
IDLE = {"M": [False], "*": [False, False], "G": [False, False, True], "E": [False]}


def model(source, c):
    if c["model_type"] != "nemotron_h":
        return Model(source, c)
    assert c["head_dim"] == HEAD and not any(c.get(key) for key in ("attention_bias", "mlp_bias", "use_bias"))
    stops = c["eos_token_id"]
    about = {
        "width": c["hidden_size"],
        "frequencies": [0] * (HEAD // 2),
        "factors": [1] * (HEAD // 2),
        "vocabulary": c["vocab_size"],
        "stops": stops if isinstance(stops, list) else [stops],
        "positions": LONGEST,
    }
    return SimpleNamespace(
        config=c | {"rms_norm_eps": c["layer_norm_epsilon"]},
        about=about,
        family=c["model_type"],
        head=HEAD,
        turned=0,
        on_queries=1,
        tensor=lambda name: source(NAMES.get(name, name)),
    )


class Filler(ScanFiller, ExpertsFiller, frame.Filler):
    model_kind = staticmethod(model)

    def __init__(self, config, checkpoint, folder):
        super().__init__(with_kinds(config), checkpoint, folder)

    def heads(self, w, turned):
        return super().heads(w, turned and self.model.turned)

    def begins(self):
        return self.frame["begins"] if "begins" in self.frame else BEGINS[self.model.family] % self.about["vocabulary"]

    def blocks(self):
        """The model's blocks in turn: a kind, its norm, and what the step that puts it in takes."""
        if pattern := self.model.config.get("hybrid_override_pattern"):
            return [
                (kind, f"backbone.layers.{i}.norm", f"backbone.layers.{i}.mixer.", *IDLE[kind][1:])
                for i, kind in enumerate(pattern)
            ]
        named = self.model.config.get("blocks_by_layer")
        return [
            block
            for i, rotary in enumerate(self.about["rotary"])
            for at in [f"model.layers.{i}."]
            for block in (
                ("*", at + "input_layernorm", at + "self_attn.", rotary),
                ("M", at + "input_layernorm", at + "mixer."),
                ("G", at + "post_attention_layernorm", at + "feed_forward.", i in self.model.routed, True),
                ("E", at + "latent.norm", at + "latent.mixer."),
            )
            if block[0] in (named[i].replace("D", "G") if named else "*G")
        ]

    def taken(self):
        blocks, c = self.blocks()[self.frame.get("skipped", 0) :], self.model.config
        if not self.frame.get("taken"):
            return blocks
        c["n_routed_experts"] = min(c.get("n_routed_experts", 0), self.frame["pool"])
        return blocks[: len("".join(layers_of("".join(kind for kind, *_ in blocks))[: len(self.frame["kinds"])]))]

    def layers(self):
        """A layer takes the model's next block if it has such a mixer, and then the next if it has such a second half."""
        left, steps = self.taken(), {
            "M": self.scan,
            "*": self.attention,
            "G": self.neurons,
            "E": self.experts,
        }
        bits = []  # spec/MIXED.md, section 2
        for layer, kinds in enumerate(self.frame["kinds"]):
            name = f"layer{layer}"
            self.repeats(
                name + "/",
                " ".join(f"{x}/{size}stream" for x in ("middle", "x") for size in ("", "normed_", "wide_")),
                self.about["width"],
                self.frame["width"],
            )
            for i, half in (1, "M*"), (2, "GE"):
                own = [kind for kind in kinds if kind in half]
                taken, norm, *given = left.pop(0) if left and left[0][0] in own else (None, False)
                if own or i == 1:
                    self.norm(f"{name}/rest/gain{i}", f"{name}/numbers{i}", norm)
                for kind in own:
                    steps[kind](name, *given if kind == taken else IDLE[kind])
                bits.append(taken not in ("M", "E"))
        assert not left, "the model's blocks don't fit the frame's"
        if self.frame.get("tenants"):
            self.write("all/tenants", pieces(bits + [0] * (-len(bits) % self.frame["cards"])))
            self.vacant = [f"{i}:{int(bit)}" for i, bit in enumerate(bits)]


filler = Filler


def made_up(folder, draw, blocks, width, heads, sources, vocabulary, scan, experts):
    """Writes a small checkpoint. draw(name, shape) gives a tensor's numbers."""
    (M, of_scan), (E, of_experts) = made_up_scan(width, **scan), made_up_experts(width, **experts)
    attention = {
        "q_proj.weight": (heads * HEAD, width),
        "k_proj.weight": (sources * HEAD, width),
        "v_proj.weight": (sources * HEAD, width),
        "o_proj.weight": (width, heads * HEAD),
    }
    shapes = {
        "backbone.embeddings.weight": (vocabulary, width),
        "lm_head.weight": (vocabulary, width),
        "backbone.norm_f.weight": (width,),
    }
    for i, kind in enumerate(blocks):
        shapes |= {f"backbone.layers.{i}.norm.weight": (width,)} | {
            f"backbone.layers.{i}.mixer.{key}": x for key, x in {"M": M, "E": E, "*": attention}[kind].items()
        }
    header, data = {}, bytearray()
    for name, shape in shapes.items():
        wide, shape = shape[0] == "F32", shape[shape[0] == "F32" :]
        numbers = np.array(draw(name, shape), "<f4").tobytes() if wide else pieces(draw(name, shape)).tobytes()
        header[name] = {
            "dtype": "F32" if wide else "BF16",
            "shape": shape,
            "data_offsets": [len(data), len(data) + len(numbers)],
        }
        data += numbers + bytes(-len(numbers) % 8)
    header = json.dumps(header).encode()
    header += b" " * (-len(header) % 8)
    Path(folder).mkdir(parents=True, exist_ok=True)
    Path(folder, "model.safetensors").write_bytes(len(header).to_bytes(8, "little") + header + data)
    Path(folder, "config.json").write_text(
        json.dumps(
            {
                "model_type": "nemotron_h",
                "hybrid_override_pattern": blocks,
                "hidden_size": width,
                "head_dim": HEAD,
                "num_attention_heads": heads,
                "num_key_value_heads": sources,
                "layer_norm_epsilon": 1e-5,
                "vocab_size": vocabulary,
                "eos_token_id": 2,
            }
            | of_scan
            | of_experts
        )
    )


if __name__ == "__main__":
    Filler(WIDE | settings(sys.argv[3:]), *sys.argv[1:3]).fill()
