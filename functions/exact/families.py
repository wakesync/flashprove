# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Shows a checkpoint to frame.py. Names and orders of tensors are those of Hugging Face transformers."""

import math
import re

from functions.exact.format import HEAD, LONGEST
from statement.source import USUAL, rotary, routed


def rotation(rope, turned):
    """Each pair's angle for one position, and the length of the cosines and sines. The formulas are those of transformers'
    modeling_rope_utils.py (Apache-2.0)."""
    plain = [rope["rope_theta"] ** (-2 * i / turned) for i in range(turned // 2)]
    kind, trained = rope.get("rope_type", rope.get("type", "default")), rope.get("original_max_position_embeddings")
    if kind == "default":
        return plain, 1
    factor, length = rope.get("factor") or rope["max_position_embeddings"] / trained, 1
    if kind == "longrope":
        length = math.sqrt(1 + math.log(max(factor, 1), trained))
        return [f / s for f, s in zip(plain, rope["short_factor"])], rope.get("attention_factor") or length
    if kind == "llama3":
        low, high = rope["low_freq_factor"], rope["high_freq_factor"]
        slowed = [(high - f * trained / math.tau) / max(high - low, 1e-9) for f in plain]
    elif kind == "yarn":
        low, high = (
            turned / 2 * math.log(trained / turns / math.tau, rope["rope_theta"])
            for turns in (rope.get("beta_fast") or 32, rope.get("beta_slow") or 1)
        )
        if rope.get("truncate", True):
            low, high = math.floor(low), math.ceil(high)
        low, high = max(low, 0), min(high, turned - 1)
        slowed = [(i - low) / max(high - low, 1e-3) for i in range(len(plain))]
        above, below = (
            (rope["mscale"], rope["mscale_all_dim"]) if rope.get("mscale") and rope.get("mscale_all_dim") else (1, 0)
        )
        length = rope.get("attention_factor") or (10 + above * math.log(factor)) / (10 + below * math.log(factor))
    else:
        assert kind == "linear"
        slowed = [1] * len(plain)
    return [f * (1 + min(max(s, 0), 1) * (1 / factor - 1)) for f, s in zip(plain, slowed)], length


class Model:
    def __init__(self, source, config):
        own = config.get("text_config", config)
        self.source, self.config = source, (c := USUAL.get(own["model_type"], {}) | own)
        self.family, self.tied = c["model_type"], (config | c).get("tie_word_embeddings")
        assert self.family in ("llama4_text", "llama", "mistral", "phi3") and c["hidden_act"] == "silu"
        assert not any(c.get(key) for key in ("attention_bias", "mlp_bias", "use_qk_norm"))
        self.routed = routed(c)
        rope = c | (c.get("rope_scaling") or c.get("rope_parameters") or {})
        self.head = c.get("head_dim") or c["hidden_size"] // c["num_attention_heads"]
        self.turned = int(self.head * (rope.get("partial_rotary_factor") or 1))
        assert self.head <= HEAD

        # A power of two changes no bit. It brings the factor on scores to that of a full head.
        frequencies, length = rotation(rope, self.turned)
        still = HEAD // 2 - len(frequencies)
        factors = [f * math.sqrt(HEAD / self.head) for f in [length**2] * len(frequencies) + [1] * still]
        self.on_queries = 2 ** math.ceil(math.log2(max(factors)))
        stops = c["eos_token_id"]
        self.about = {
            "width": c["hidden_size"],
            "rotary": rotary(c),
            "frequencies": frequencies + [0] * still,
            "factors": [f / self.on_queries for f in factors],
            "vocabulary": c["vocab_size"],
            "stops": stops if isinstance(stops, list) else [stops],
        }
        limits = [
            c.get("sliding_window"),
            c.get("attention_chunk_size"),
            c.get("max_position_embeddings"),
            "long_factor" in rope and rope["original_max_position_embeddings"],
        ]
        self.about["positions"] = min(
            limit or LONGEST for limit in limits
        )  # past these its attention is of another kind

    def tensor(self, name):
        c = self.config
        if name == "lm_head.weight" and self.tied:
            name = "model.embed_tokens.weight"
        if self.family != "llama4_text":
            name = name.replace("feed_forward", "mlp")
        if self.family == "phi3" and (found := re.search(r"\.([qkv])_proj", name)):
            sizes = [
                self.head * c[key] for key in ("num_attention_heads", "num_key_value_heads", "num_key_value_heads")
            ]
            return self.source(name.replace(found[0], ".qkv_proj")).split(sizes)["qkv".index(found[1])]
        if self.family == "phi3" and (found := re.search(r"\.(gate|up)_proj", name)):
            return self.source(name.replace(found[0], ".gate_up_proj")).chunk(2)[found[1] == "up"]
        return self.source(name)
