# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""The released model in floats. The order of a layer's steps follows Gemma 4's config and transformers' gemma4 and gemma3n (Apache-2.0). See FUNCTION.md."""

import json
from pathlib import Path

import torch
from torch.nn.functional import gelu, scaled_dot_product_attention

NAMES = dict(
    q="self_attn.q_proj",
    k="self_attn.k_proj",
    v="self_attn.v_proj",
    o="self_attn.o_proj",
    gate="mlp.gate_proj",
    up="mlp.up_proj",
    down="mlp.down_proj",
    before_heads="input_layernorm",
    q_gain="self_attn.q_norm",
    k_gain="self_attn.k_norm",
    o_gain="post_attention_layernorm",
    before_neurons="pre_feedforward_layernorm",
    down_gain="post_feedforward_layernorm",
)


class Floats:
    """It has width, epsilon, cap, frequencies (two lists, by pair), shapes (by layer: queries, key_heads, head, dense, window, angles),
    embedding(), head(), last_gain() and layer(i). A half of a layer makes keep x the stream + gain x the normed update.
    """

    stored = torch.float32

    def norm(self, x, gain=1):
        return (x.float() * (x.float().square().mean(-1, keepdim=True) + self.epsilon).rsqrt() * gain).to(self.stored)

    def times(self, x, w):
        return x @ w.to(x).T

    def heads(self, x, w, shape):
        n, size = x.shape[-2], shape["head"]
        angle = (
            torch.outer(torch.arange(n).double(), torch.tensor(self.frequencies[shape["angles"]][: size // 2]).double())
            .repeat(1, 2)[:, None]
            .to(x.device)
        )

        def turned(y):
            return y * angle.cos().to(y) + torch.cat([-y[..., size // 2 :], y[..., : size // 2]], -1) * angle.sin().to(
                y
            )

        q, k, v = (self.norm(self.times(x, w[key]).unflatten(-1, (-1, size)), w.get(key + "_gain", 1)) for key in "qkv")
        back = torch.arange(n)[:, None] - torch.arange(n)
        seen = ((back >= 0) & (back < (shape["window"] or n))).to(x.device)
        q, k, v = (y.transpose(-2, -3) for y in (turned(q), turned(k), v))
        return scaled_dot_product_attention(q, k, v, seen, scale=1.0, enable_gqa=True).transpose(-2, -3).flatten(-2)

    def streams(self, tokens, at_once=8):
        """Yields the stream before each half of a layer, and the last."""
        x = self.embedding()[tokens].to(self.stored)
        for i, shape in enumerate(self.shapes):
            w = self.layer(i)
            yield x
            x = torch.cat(
                [
                    w["o_keep"].to(a) * a
                    + self.norm(self.times(self.heads(self.norm(a, w["before_heads"]), w, shape), w["o"]), w["o_gain"])
                    for a in x.split(at_once)
                ]
            )
            yield x
            parts = [(a, self.norm(a, w["before_neurons"])) for a in x.split(at_once)]
            x = torch.cat(
                [
                    w["down_keep"].to(a) * a
                    + self.norm(
                        self.times(
                            gelu(self.times(b, w["gate"]), approximate="tanh") * self.times(b, w["up"]), w["down"]
                        ),
                        w["down_gain"],
                    )
                    for a, b in parts
                ]
            )
        yield x

    def logits(self, x):
        z = self.times(self.norm(x, self.last_gain()), self.head()).float()
        return self.cap * (z / self.cap).tanh() if self.cap else z


class Released(Floats):
    def __init__(self, folder, device):
        from safetensors import safe_open

        folder, self.device = Path(folder), device
        c = json.loads((folder / "config.json").read_text())["text_config"]
        self.where = json.loads((folder / "model.safetensors.index.json").read_text())["weight_map"]
        assert all(Path(x).name == x for x in self.where.values()), "the index names a file outside its folder"
        self.files = {name: safe_open(folder / name, "pt") for name in set(self.where.values())}
        self.width, self.epsilon, self.cap, self.start, self.stops = (
            c["hidden_size"],
            c["rms_norm_eps"],
            c["final_logit_softcapping"],
            c["bos_token_id"],
            [1, 106],
        )
        near, far = c["head_dim"], c["global_head_dim"]
        rope, self.shapes = c["rope_parameters"], []
        turning = int(far * rope["full_attention"]["partial_rotary_factor"]) // 2
        self.frequencies = [
            [rope["sliding_attention"]["rope_theta"] ** (-2 * i / near) for i in range(near // 2)],
            [rope["full_attention"]["rope_theta"] ** (-2 * i / far) * (i < turning) for i in range(far // 2)],
        ]
        for kind in c["layer_types"]:
            is_far = kind == "full_attention"
            keys = c["num_global_key_value_heads" if is_far else "num_key_value_heads"]
            self.shapes.append(
                dict(
                    queries=c["num_attention_heads"] // keys,
                    key_heads=keys,
                    head=far if is_far else near,
                    dense=c["intermediate_size"],
                    window=0 if is_far else c["sliding_window"],
                    angles=int(is_far),
                )
            )

    def get(self, name):
        name = "model.language_model." + name
        return self.files[self.where[name]].get_tensor(name).to(self.device) if name in self.where else None

    def head(self):
        return self.get("embed_tokens.weight")

    def embedding(self):
        return self.head().float() * torch.tensor(self.width**0.5).bfloat16().item()

    def last_gain(self):
        return self.get("norm.weight").float()

    def layer(self, i):
        w = {key: self.get(f"layers.{i}.{name}.weight") for key, name in NAMES.items()}
        scalar = self.get(f"layers.{i}.layer_scalar").float()
        w = {
            key: x if x.dim() > 1 else x.float() for key, x in (w | {"v": w["k"] if w["v"] is None else w["v"]}).items()
        }
        return w | {
            "o_keep": torch.ones_like(w["o_gain"]),
            "down_keep": scalar.expand(self.width),
            "down_gain": scalar * w["down_gain"],
        }
