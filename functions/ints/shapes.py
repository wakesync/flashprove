# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What convert.py reads of a config.json of the type llama4_text, and the tensors that it and nemotron_h name."""

import json
from pathlib import Path

from functions.ints.joined import CHUNK, CHUNKS
from functions.ints.known import Misfit
from functions.ints.settings import GROUP, HEAD
from plan.program import ceil_div, round_up
from statement import source

ONLY = dict(
    model_type="llama4_text",
    head_dim=HEAD,
    num_experts_per_tok=1,
    hidden_act="silu",
    use_qk_norm=False,
    rope_scaling=None,
    attention_bias=False,
    quantization_config=None,
)
NEEDED = """vocab_size hidden_size num_hidden_layers num_attention_heads num_key_value_heads intermediate_size intermediate_size_mlp num_local_experts
rms_norm_eps rope_theta use_qk_norm""".split()


def unread(c):
    return [f"{key} = {c[key]}" for key, x in ONLY.items() if c.get(key, x) != x] + [f"no {key}" for key in NEEDED if key not in c]


def sizes(c):
    """Those that no layer has are the least."""
    if odd := unread(c):
        raise Misfit("int_transformer has no words for " + "; ".join(odd))
    source.check(c)
    if c["num_attention_heads"] % c["num_key_value_heads"]:
        raise Misfit("heads aren't a multiple of kv_heads")
    routed = len(source.routed(c))
    return {
        "width": c["hidden_size"],
        "queries": c["num_attention_heads"] // c["num_key_value_heads"],
        "key_heads": c["num_key_value_heads"],
        "dense": c["intermediate_size_mlp"] if routed < c["num_hidden_layers"] else GROUP,
        "neurons": c["intermediate_size"] if routed else GROUP,
        "experts": c["num_local_experts"] if routed else 1,
    }


def tensors(c):
    """The shapes of all that the files hold."""
    if c["model_type"] == "nemotron_h":
        return mixed(c)
    c = source.USUAL["llama4_text"] | c
    width, n, experts = c["hidden_size"], c["intermediate_size"], c["num_local_experts"]
    lines = lambda name, n: {f"{name}{x}_proj.weight": (n, width) for x in ("gate", "up")} | {f"{name}down_proj.weight": (width, n)}
    routed = {"experts.gate_up_proj": (experts, width, 2 * n), "experts.down_proj": (experts, n, width), "router.weight": (experts, width)}
    found = dict.fromkeys(("model.embed_tokens.weight", "lm_head.weight"), (c["vocab_size"], width)) | {"model.norm.weight": (width,)}
    for i in range(c["num_hidden_layers"]):
        own = routed | lines("shared_expert.", n) if i in source.routed(c) else lines("", c["intermediate_size_mlp"])
        own = {"feed_forward." + key: x for key, x in own.items()} | {"self_attn." + key: x for key, x in attention(c).items()}
        own |= {f"{x}_layernorm.weight": (width,) for x in ("input", "post_attention")}
        found |= {f"model.layers.{i}.{key}": x for key, x in own.items()}
    return found


def attention(c):
    width, q, k = c["hidden_size"], *(c[f"num_{x}_heads"] * c["head_dim"] for x in ("attention", "key_value"))
    return {f"{x}_proj.weight": shape for x, shape in zip("qkvo", [(q, width), (k, width), (k, width), (width, q)])}


def mixed(c):
    """Those of the type nemotron_h."""
    width, lines = c["hidden_size"], lambda name, n, d: {f"{name}up_proj.weight": (n, d), f"{name}down_proj.weight": (d, n)}
    found = {"backbone.embeddings.weight": (c["vocab_size"], width), "backbone.norm_f.weight": (width,), "lm_head.weight": (c["vocab_size"], width)}
    for i, kind in enumerate(c["hybrid_override_pattern"]):
        own = attention(c) if kind == "*" else lines("", c.get("intermediate_size"), width)
        if kind == "M":
            inner = (heads := c["mamba_num_heads"]) * c["mamba_head_dim"]
            conv = inner + 2 * c["n_groups"] * c["ssm_state_size"]
            own = {"in_proj.weight": (inner + conv + heads, width), "conv1d.weight": (conv, 1, c["conv_kernel"]), "conv1d.bias": (conv,)}
            own |= {"out_proj.weight": (width, inner), "norm.weight": (inner,)} | dict.fromkeys(["dt_bias", "A_log", "D"], (heads,))
        if kind == "E":
            pool, latent = c["n_routed_experts"], c.get("moe_latent_size")
            own = {"gate.weight": (pool, width), "gate.e_score_correction_bias": (pool,)}
            own |= {"fc1_latent_proj.weight": (latent, width), "fc2_latent_proj.weight": (width, latent)} if latent else {}
            own |= lines("shared_experts.", c["moe_shared_expert_intermediate_size"], width)
            for e in range(pool):
                own |= lines(f"experts.{e}.", c["moe_intermediate_size"], latent or width)
        found |= {f"backbone.layers.{i}.norm.weight": (width,)} | {f"backbone.layers.{i}.mixer.{key}": x for key, x in own.items()}
    return found


def padded(c, width=64, key_heads=1, experts=8, columns=2**15):
    """Up to these steps. Neurons come in equal parts of at most so many columns. Copies of a key head share its queries, if these divide."""
    own = sizes(c)
    steps = dict(width=width, key_heads=key_heads, experts=experts)
    steps |= {key: GROUP * ceil_div(own[key], columns) for key in ("dense", "neurons")}
    more = {key: round_up(own[key], n) for key, n in steps.items()}
    copies, left = divmod(more["key_heads"], own["key_heads"])
    return own | more | ({} if left or own["queries"] % copies else {"queries": own["queries"] // copies})


def spread(c):
    """The key heads with which eight cards serve a long request, if any."""
    return next((n for n in (8, 16, 32) if n >= c["num_key_value_heads"] and padded(c, key_heads=n)["queries"] <= 6), None)


def public(c):
    return padded(c, 256, spread(c) if reach(c)["joined"] else 2)


def reach(c):
    """context: up to so many positions F is this model, under public settings. far: if F can be it past a chunk, the layers that see all keys.
    joined: public settings serve that. warm: they scale late queries. most: the positions that count in a class."""
    rotary, masks, most = source.rotary(c), source.masks(c), c.get("max_position_embeddings", 2**17)
    floor = c.get("floor_scale", CHUNK) if c.get("attn_temperature_tuning", True) and not all(rotary) else 2**40
    far, warm = [n is None for _, n in masks], floor <= min(most, CHUNK * CHUNKS)
    chunked = {n for _, n in masks} <= {None, CHUNK} and not any(a and b for a, b in zip(rotary, far))
    chunked &= most > CHUNK and (not warm or (floor, c.get("attn_scale", 0.1)) == (CHUNK, 0.1))
    joined = chunked and all(a != b for a, b in zip(rotary, far)) and (warm or all(rotary)) and bool(spread(c))
    return {
        "context": min(most, CHUNK * CHUNKS) if joined else min(most, CHUNK, floor - 1, *(n for _, n in masks if n)),
        "far": far if chunked else None,
        "joined": joined,
        "warm": warm,
        "most": min(most, CHUNK * CHUNKS),
    }


def told(folder):
    """The reach that a converted folder tells, where it isn't Llama 4 Maverick's, which older folders have."""
    usual = dict(context=CHUNK * CHUNKS, far=[i % 4 == 3 for i in range(48)], joined=True, warm=True, most=CHUNK * CHUNKS)
    own = json.loads(path.read_text()) if (path := Path(folder, "reach.json")).exists() else {}
    return {key: x for key, x in own.items() if x != usual.get(key)}
