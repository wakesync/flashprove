# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A made-up member of a spec in bf16, as a checkpoint (run/drawn.py). Seed 0 takes the largest sizes."""

import json
from concurrent.futures import ThreadPoolExecutor
from random import Random

from functions.exact.format import HEAD
from run.made_up import CONTROLS, Drawn, worded
from run.text import CLEAR
from statement.floats import Frame, entry, factor, pairs, sort_of
from statement.models import options
from statement.values import get, kind

SCALING = dict(kind="rope_type", low_frequency="low_freq_factor", high_frequency="high_freq_factor", original_context="original_max_position_embeddings")


class Member(Frame):
    def __init__(self, model, seed):
        super().__init__(model, False)
        self.pick, self.largest, self.known = Random(seed), not seed, {}

    def size(self, *fields, step=1):
        """One number that all these fields admit, in the upper half of its range. A variable keeps it."""
        low, high = max(self.runs(fields[0]), key=lambda x: x[1])
        tried = [*(self.known[x] for x in fields if x in self.known), *[self.pick.randint(max(low, high // 2), high)] * (not self.largest), *range(high, 0, -1)]
        n = next(n for n in (x // step * step for x in tried) if all(self.admits(x, n) and self.known.get(x, n) == n for x in fields))
        self.known |= {x: n for x in fields if kind(x) == "var"}
        return n

    def layers(self):
        stacks = options(get(self.model.fields, "layers"))
        x = max(stacks, key=lambda x: self.model.bounds[x[1]][1] if kind(x) == "times" else len(x[1])) if self.largest else self.pick.choice(stacks)
        return [self.pick.choice(pairs(y)) for y in ([x[2]] * self.size(("var", x[1])) if kind(x) == "times" else x[1])]

    def all(self, sort, *path):
        return [get(get(x, path[0]), path[1]) if path[1:] else get(x, path[0]) for x in self.of[sort]] or [0]


class Weights(Drawn):
    def size(self, name, shape):
        return super().size(name.replace("feed_forward.experts.", ""), shape)


def lines(at, n, d):
    return {f"{at}{key}_proj.weight": x for key, x in zip(("gate", "up", "down"), ((n, d), (n, d), (d, n)))}


def rope(pos):
    own = {"base": 10_000} if pos == "private" else entry(pos)
    return {"rope_theta": own["base"]} | {SCALING.get(key, key): x for key, x in own.get("scaling", {}).items()}


def draw(record, s, out, seed):
    m, c, pins = Member(s.families[0], seed), record["shape"], record.get("fixes", {}).get("pins", {})
    layers, d, start = m.layers(), m.size(get(m.model.fields, "d_model")), c["ends"]["start"]
    groups = pins.get("groups") or sorted({K for _, K in m.even(c["heads"], c["sources"])})
    keys = max(groups) if m.largest else m.pick.choice(groups)
    m.known |= {x: keys for x in m.all("*", "kv_heads") if kind(x) == "var"}
    heads = m.size(*m.all("*", "heads"), step=keys)
    no = (record.get("safeguard") or {}).get("clear", CLEAR)
    used = pins.get("used") or max(c["ends"]["lines"] - (m.pick.randint(1, 999) if seed or start else 0), no + 1)
    rows = [m.pick.choice(m.rows([x]) or [("none", "none")]) for x, _ in layers]
    ropes = [pos != "none" and rope(pos) for pos, _ in rows]
    late = c["late"] if "sees" in c else next((factor(x) for _, x in rows if kind(x) == "node"), None)
    config = dict(drawn=True, model_type="llama4_text", hidden_act="silu", num_hidden_layers=len(layers), hidden_size=d, head_dim=HEAD)
    config |= dict(num_attention_heads=heads, num_key_value_heads=keys, vocab_size=used, eos_token_id=CONTROLS["<|end|>"])
    config |= dict(rms_norm_eps=pins.get("epsilon", 0) / 2**64 / d or 1e-5, interleave_moe_layer_step=1)
    config |= dict(no_rope_layers=[int(bool(x)) for x in ropes], rope_by_layer=ropes, late_by_layer=[kind(x) == "node" for _, x in rows])
    config |= dict(rope_parameters=rope(next((x for x, _ in m.rows(m.of["*"]) if x != "none"), "private")), attn_temperature_tuning=bool(late))
    config |= dict(attn_scale=late["slope"], floor_scale=late["step"], floor_offset=late["offset"]) if late else {}
    config |= dict(moe_layers=(routed := [i for i, (_, x) in enumerate(layers) if sort_of(x) == "G"]))
    config |= dict(unshared_layers=[i for i in routed if m.pick.choice(options(get(layers[i][1], "normalize"))) == "unit"])

    q, k = heads * HEAD, keys * HEAD
    shapes = {"*": {f"self_attn.{x}_proj.weight": y for x, y in zip("qkvo", ((q, d), (k, d), (k, d), (d, q)))}, "-": {}}
    if m.of["G"]:
        e, n = m.size(*m.all("G", "experts")), m.size(*m.all("G", "expert", "hidden"))
        shapes["G"] = lines("feed_forward.shared_expert.", m.size(*m.all("G", "shared", "hidden")), d) | {"feed_forward.router.weight": (e, d)}
        shapes["G"] |= {"feed_forward.experts.gate_up_proj": (e, d, 2 * n), "feed_forward.experts.down_proj": (e, n, d)}
        config["num_local_experts"] = e
    if record["function"] == "hybrid":
        from functions.hybrid.drawn import further

        further(m, c, d, layers, shapes, config)
    files = {"ends": {"model.embed_tokens.weight": (used, d), "lm_head.weight": (used, d), "model.norm.weight": (d,)}}
    for i, (mixer, half) in enumerate(layers):
        own = lines("feed_forward.", m.size(get(half, "hidden")), d) if sort_of(half) == "D" else shapes[sort_of(half)]
        own = own | shapes[sort_of(mixer)] | dict.fromkeys(("input_layernorm.weight", "post_attention_layernorm.weight"), (d,))
        files[i] = {f"model.layers.{i}.{key}": x[x[0] == "F32" :] for key, x in own.items()}

    out.mkdir(parents=True)
    (out / "config.json").write_text(json.dumps(config))
    worded(out, used, start if start is not None and start < used else CONTROLS["<|begin|>"], no)
    with ThreadPoolExecutor(8) as pool:
        [*pool.map(Weights(config, seed, no).write, (out / f"model-{x}.safetensors" for x in files), (x.items() for x in files.values()))]
    names = {name: f"model-{x}.safetensors" for x, own in files.items() for name in own}
    (out / "model.safetensors.index.json").write_text(json.dumps({"metadata": {}, "weight_map": names}))
