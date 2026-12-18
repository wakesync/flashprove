# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Puts a checkpoint into a frame.

    python3 -m functions.exact.frame CHECKPOINT FOLDER [setting=value ...]

With the settings of rules.py it writes the model's small words into FOLDER, which the prover then takes as its weights.
Matrices stay in the checkpoint's files wherever the frame has their order, and are padded on their way to the cards.
The model comes first on every axis, and on every card among its experts. With taken=N only N layers are put in, and with cold=true no factor on late queries.
"""

import json
import math
import operator
import os
import sys
import warnings
from pathlib import Path

import numpy as np
import torch
from torch.nn.functional import pad

import own
from functions.exact.format import HEAD, SCORE_UNIT, alone, turns_of
from functions.exact.families import Model, rotation
from functions.ints.known import files_of, renamed
from plan.extra import extra
from statement.fixed import in_four
from statement.turns import on_menu

NOTHING = torch.zeros(0, 1, 8, dtype=torch.bfloat16)


def pieces(x, count=1):
    """The codes of so many bf16 numbers for each float32 number, eight bits at a time."""
    x, codes = np.array(x, np.float32), []
    for _ in range(count):
        codes.append(x.view(np.uint32) >> 16)
        x -= (codes[-1] << 16).view(np.float32)
    return np.stack(codes, -1).astype("<u2")


def scale_of(model):
    """The factor on q's turns, by pair."""
    return np.c_[model.about["factors"]] * model.on_queries * math.log2(math.e) / math.sqrt(HEAD) / 2**SCORE_UNIT


def off_menu(checkpoint, fixes):
    """Why keys with these fixes don't take the model, or nothing."""
    model = Model(None, json.loads(Path(checkpoint, "config.json").read_text()))
    angles = np.outer(np.arange(1024), model.about["frequencies"]) * any(model.about["rotary"])
    k = np.stack([np.cos(angles), np.sin(angles)], -1)
    if "rotary" in fixes and on_menu({key: fixes[key] for key in fixes.keys() - {"pins"}}, k, k * scale_of(model), 2**-SCORE_UNIT)[1] is None:
        return 'The keys fix other angles or another scale than this model has. Take keys for a model text with its own angles, which all can read, or with private ones.'


class Filler:
    model_kind = Model

    def __init__(self, frame, checkpoint, folder):
        self.frame, self.folder, self.padding, self.stacks, self.files, tensors = (
            frame,
            Path(folder).resolve(),
            {},
            {},
            {},
            {},
        )
        for path in files_of(Path(checkpoint).resolve(), whole=False):
            with warnings.catch_warnings(action="ignore"):  # that it can't be written
                data = torch.from_numpy(raw := np.memmap(path, mode="r"))
            self.files[data.data_ptr()], start = os.path.relpath(path, self.folder), 8 + int(raw[:8].view("<u8")[0])
            for name, x in json.loads(raw[8:start].tobytes()).items():
                if kind := {"BF16": torch.bfloat16, "F16": torch.float16, "F32": torch.float32}.get(x.get("dtype")):
                    tensors[renamed(name)] = (
                        data[start:][slice(*x["data_offsets"])].view(kind).view(x["shape"])
                    )
        self.model = self.model_kind(tensors.__getitem__, json.loads(Path(checkpoint, "config.json").read_text()))
        self.about, self.read, self.alike, self.hollow = self.model.about, self.model.tensor, [], []
        self.pins = frame.get("fixes", {}).get("pins", {})
        if frame.get("cold") and self.model.family == "llama4_text" and self.model.config.get("attn_temperature_tuning", True):
            self.about["positions"] = min(self.about["positions"], self.model.config.get("floor_scale", 8192) - 1)
        if self.about["positions"] < turns_of(frame):
            print(
                f"The frame is this model only in the first {self.about['positions']} positions. Refuse requests that need more."
            )

    def write(self, name, data):
        (self.folder / name).parent.mkdir(parents=True, exist_ok=True)
        data.tofile(self.folder / name)

    def put(self, name, w, lines, length, blocks=(0,)):
        """The frame's tensor has these blocks of w, each with room for so many lines of this length."""
        w = w if w.dim() == 3 else w[None]
        assert (
            w.shape[1] <= lines and w.shape[2] <= length and w.dtype == torch.bfloat16
        ), f"{name} doesn't fit the frame"
        file, at, gap = self.files.get(w.untyped_storage().data_ptr()), w.storage_offset(), w.stride(1) - w.shape[2]
        if not file or w.stride(2) > 1:
            self.write(name, w.contiguous().view(torch.int16).numpy())
            file, at, gap = name, 0, 0
        self.padding[name] = {
            "file": file,
            "at": 2 * at,
            "gap": 2 * gap,
            "own": [w.shape[1], 2 * w.shape[2]],
            "room": [lines, 2 * length],
            "blocks": [b if b < len(w) else -1 for b in blocks],
        }

    def repeats(self, prefix, sites, live, row, label=-1, **more):
        """Notes that these sites, and their tables, have the sum 0 in all but the first entries of a row."""
        labels = [i if 128 * i < live else label for i in range(row // 128)]
        hollow = {"hollow": True} if self.frame.get("idle") and not live else {}
        names = sorted({prefix + name for site in sites.split() for name in (site, site.split("/")[0])})
        self.alike += (
            [{"buffers": names, "row": row, "labels": labels, "live": 128 * labels.index(label)} | hollow | more]
            if label in labels
            else []
        )

    def norm(self, gain, numbers, source):
        self.put(gain, self.read(source + ".weight")[None] if source else NOTHING, 1, self.frame["width"])
        words = pieces([width := self.about["width"], self.model.config["rms_norm_eps"] * width], 4)
        if epsilon := self.pins.get("epsilon"):
            words[1] = pieces([x / 2**64 for x in in_four(epsilon)])[:, 0]
        self.write(numbers, words)

    def pinned(self, name, key, own, idle, holds=operator.eq, least=lambda x: x):
        """The block's own value, which must keep the layer's pin. An idle block takes one that does."""
        if (pin := self.pins.get("layers", [{}] * self.frame["layers"])[int(name[5:])].get(key)) is None or holds(pin, own):
            return own
        assert idle, f"the model differs from the spec: {key} of {name}"
        return least(pin)

    def unlike(self):
        """The model's values that miss their pins."""
        pins, c, width = self.pins, self.model.config, self.about["width"]
        keys, heads = c["num_key_value_heads"], c["num_attention_heads"]
        tests = dict(
            width=lambda x: x <= width,
            epsilon=lambda x: abs(x / (c["rms_norm_eps"] * width * 2**64) - 1) < 2**-20,
            used=lambda x: x == self.about["vocabulary"],
            groups=lambda x: keys in x or heads == keys <= max(x),
        )
        return [key for key, holds in tests.items() if pins.get(key) and not holds(pins[key])]

    def heads(self, w, turned):
        """Fills each head up with zeros, with the coordinates that turn together side by side."""
        w, n = w.unflatten(0, (-1, self.model.head)), self.model.turned
        if turned and self.model.family != "llama4_text":
            w = torch.cat([torch.stack(w[:, :n].chunk(2, 1), 2).flatten(1, 2), w[:, n:]], 1)
        return (pad(w, (0, 0, 0, HEAD - w.shape[1])) if w.shape[1] < HEAD else w).flatten(0, 1)

    def projections(self, name, source):
        """Neighbouring heads have different sources, so that those of one card may share theirs. Idle heads have an idle one, if there is any."""
        heads, sources, width = map(self.frame.get, ("heads", "sources", "width"))
        keys, count = map(self.model.config.get, ("num_key_value_heads", "num_attention_heads"))
        order = np.arange(count).reshape(keys, -1).T.ravel()
        for key, room in ("q", heads), ("k", sources), ("v", sources), ("o", heads):
            w = self.read(f"{source}{key}_proj.weight") if source else NOTHING
            if source:
                w = self.heads(w.T if key == "o" else w, key in "qk").unflatten(0, (-1, HEAD))
                w = (w[order] if key in "qo" else w).flatten(0, 1)
            self.put(
                f"{name}/rest/{key}",
                *((w.T if source else w, width, room * HEAD) if key == "o" else (w, room * HEAD, width)),
            )
        picks = [i % keys if i < count or keys == sources else keys for i in range(heads)]
        self.write(name + "/sources", pieces(np.eye(sources)[picks]))
        return np.eye(sources)[picks]

    def idle(self, name, source):
        heads, sources, c = self.frame["heads"], self.frame["sources"], self.model.config
        keys, asleep = c["num_key_value_heads"], self.frame.get("idle")
        live = 0 if not source else c["num_attention_heads"] if keys < sources or asleep else heads
        self.stacks[name] = live, 1 if live % keys else live // keys or 1  # See attend.cu.
        self.repeats(name + "/", "q/turned q_sums o/mixed", live * HEAD, heads * HEAD)
        self.repeats(name + "/", "kv/turned kv/value k_sums", live and keys * HEAD, sources * HEAD)
        self.repeats(name + "/", "scores/score", live * 32, heads * 32, -1 if asleep else -2)  # Else their masks differ from row to row.
        if asleep:
            self.write(name + "/awake", pieces(np.arange(heads) < live))
            self.hollow += [{"buffers": [name + "/query"], "period": 4}] * (not live)

    def attention(self, name, source, rotary):
        frame, about, c = self.frame, self.about, self.model.config
        self.projections(name, source)
        self.idle(name, source)

        # A checkpoint may give these layer by layer.
        rope, late = (source and key in c and [c[key][int(source.split(".")[2])]] for key in ("rope_by_layer", "late_by_layer"))
        frequencies = rotation(*rope, HEAD)[0] if rope and rotary else about["frequencies"]
        angles = np.outer(positions := np.arange(turns_of(frame)), frequencies) * rotary
        scale = scale_of(self.model)[0 if rotary else -1 :]
        if (
            self.model.family == "llama4_text"
            and not (rotary or frame.get("cold") or late == [False])
            and c.get("attn_temperature_tuning", True)
        ):  # Late queries are longer.
            steps = (positions + c.get("floor_offset", 1)) // c.get("floor_scale", 8192)
            scale = scale * (1 + c.get("attn_scale", 0.1) * np.log1p(steps))[:, None, None]
        for key, x in zip("kq", self.turns(angles, scale, name, not source)):
            mantissas, exponents = np.frexp(x)
            self.write(f"{name}/turn_{key}", pieces(np.ldexp(np.rint(mantissas * 2**16), exponents - 16), 2))

    def turns(self, angles, scale, name, idle):
        """k's and q's. Under the fix rotary they are a row of its menu."""
        k = np.stack([np.cos(angles), np.sin(angles)], -1)
        if "rotary" not in (fixes := self.frame.get("fixes", {})):
            return k, k * scale
        rows, own = on_menu(fixes, k, k * scale, 2**-SCORE_UNIT)
        assert idle or own is not None, "the model's angles or scale aren't among the fixes"
        return rows[self.pinned(name, "rows", own or 0, idle, operator.contains, min)]

    def neurons(self, name, source, routed, odd):
        """A dense layer gives what is left over to each card's first expert. An idle expert has the first one's line of the router, and so never wins."""
        frame, width = self.frame, self.frame["width"]
        n = frame["neurons"] if odd else alone(frame)[int(name[5:])]
        gate = up = down = router = NOTHING
        experts = [NOTHING] * 3
        if source:
            gate, up, down = (
                self.read(f"{source}{'shared_expert.' * routed}{key}_proj.weight") for key in ("gate", "up", "down")
            )
        if routed:
            router, experts = self.read(source + "router.weight")[:, None], [
                *self.read(source + "experts.gate_up_proj").chunk(2, 2),
                self.read(source + "experts.down_proj"),
            ]
            router, *experts = (w[: frame.get("taken_experts")] for w in (router, *experts))  # for timing on few cards
        elif odd and len(gate) > n:
            experts, gate, up, down = [gate[n:].T, up[n:].T, down[:, n:].T], gate[:n], up[:n], down[:, :n]
        held, own = frame["experts"] // frame["cards"], -(-len(router) // frame["cards"]) or 1
        assert own <= held, "the model has too many experts"
        seats = [k * own * routed + e if e < own else -1 for k in range(frame["cards"]) for e in range(held)]
        for key, shared, expert, shape in zip(
            ("gate", "up", "down"), (gate, up, down), experts, [(n, width), (n, width), (width, n)]
        ):
            self.put(f"{name}/mlp/{key}", shared, *shape)
            if odd:
                self.put(f"{name}/mlp/routed_{key}", expert, *shape[::-1], seats)
        self.repeats(name + "/", "neurons/gate neurons/neuron ups", len(gate), n)
        if odd:
            self.repeats(
                name + "/routed_",
                "neurons/routed_gate neurons/routed_neuron ups",
                len(experts[0]) and experts[0].shape[-1],
                n,
            )
            self.put(name + "/rest/router", router, 1, width, [e * (0 < e < len(router)) for e in seats])
            whole = not routed or int(name[5:]) in self.model.config.get("unshared_layers", ())
            self.write(name + "/dense", pieces([self.pinned(name, "dense", whole, not source)] * 8))

    def begins(self):
        return self.frame.get("begins", self.frame["ends"].get("start"))

    def ends(self, lines):
        """The frame's start token gets the line of the model's own."""
        table, start = self.read("model.embed_tokens.weight"), self.frame["ends"].get("start")
        if start not in (None, first := self.begins()):
            assert start >= len(table) or self.frame.get("unlike"), "the start token is the model's own, or one that it lacks"
            (table := torch.cat([table, table.new_zeros(lines - len(table), table.shape[1])]))[start] = table[first]
        self.put("embedding/lines", table, lines, self.frame["width"])
        self.put("head/lines", self.read("lm_head.weight"), lines, self.frame["width"])
        self.repeats("", "margins/margin margins/depth", self.about["vocabulary"], lines)
        self.norm("last/gain", "last/numbers", "model.norm")
        self.write("head/unused", pieces(np.arange(lines) >= self.about["vocabulary"]))

    def layers(self):
        """Each of the model's layers takes the next of the frame's that can hold it."""
        frame, about = self.frame, self.about
        left = list(enumerate(about["rotary"]))[: frame.get("taken")]
        for layer in range(frame["layers"]):
            odd = not alone(frame)[layer]
            taken = bool(left and (odd or left[0][0] not in self.model.routed))
            number, rotary = left.pop(0) if taken else (-1, False)
            name, source = f"layer{layer}", f"model.layers.{number}."
            for i, norm in (1, "input_layernorm"), (2, "post_attention_layernorm"):
                self.norm(f"{name}/rest/gain{i}", f"{name}/numbers{i}", taken and source + norm)
            self.repeats(name + "/", "middle/stream x/stream", about["width"], frame["width"])
            self.attention(name, taken and source + "self_attn.", rotary)
            self.neurons(name, taken and source + "feed_forward.", number in self.model.routed, odd)
        assert not left, "the model has too many layers"

    def fill(self):
        frame, about = self.frame, self.about
        assert not self.unlike(), f"the model differs from the spec: {self.unlike()}"
        self.layers()
        if frame["ends"]:
            self.ends(frame["ends"]["lines"])
        private = {
            "config": {"padding": self.padding, "alike": self.alike, "stacks": self.stacks}
            | ({"hollow": self.hollow} if frame.get("idle") else {})
            | ({"vacant": self.vacant} if frame.get("tenants") else {}),
            "ends": {"used": about["vocabulary"], "stops": about["stops"]},
        }
        (self.folder / "private.json").write_text(json.dumps(private))


def filler(frame, checkpoint, folder):
    """With the setting long the weights also serve long requests."""
    return (extra("functions.far.frame").Filler if frame.get("long") else Filler)(frame, checkpoint, folder)


def made_up(folder, draw, layers, width, heads, sources, neurons, experts, vocabulary):
    """Writes a checkpoint of a small Llama 4. draw(name, shape) gives a tensor's numbers, which are cut to bf16."""
    shapes = {
        "model.embed_tokens.weight": (vocabulary, width),
        "lm_head.weight": (vocabulary, width),
        "model.norm.weight": (width,),
    }
    for i in range(layers):
        mlp, n = ("feed_forward.shared_expert", neurons) if i % 2 else ("feed_forward", 2 * neurons)
        own = {
            "input_layernorm": (width,),
            "post_attention_layernorm": (width,),
            "self_attn.q_proj": (heads * HEAD, width),
            "self_attn.k_proj": (sources * HEAD, width),
            "self_attn.v_proj": (sources * HEAD, width),
            "self_attn.o_proj": (width, heads * HEAD),
            mlp + ".gate_proj": (n, width),
            mlp + ".up_proj": (n, width),
            mlp + ".down_proj": (width, n),
        }
        shapes |= {f"model.layers.{i}.{key}.weight": shape for key, shape in own.items()}
        own = {
            "router.weight": (experts, width),
            "experts.gate_up_proj": (experts, width, 2 * n),
            "experts.down_proj": (experts, n, width),
        }
        shapes |= {f"model.layers.{i}.feed_forward.{key}": shape for key, shape in own.items() if i % 2}
    header, data = {}, bytearray()
    for name, shape in shapes.items():
        header[name] = {"dtype": "BF16", "shape": shape, "data_offsets": [len(data), len(data) + 2 * math.prod(shape)]}
        data += pieces(draw(name, shape)).tobytes()
    header = json.dumps(header).encode()
    header += b" " * (-len(header) % 8)
    Path(folder).mkdir(parents=True, exist_ok=True)
    Path(folder, "model.safetensors").write_bytes(len(header).to_bytes(8, "little") + header + data)
    Path(folder, "config.json").write_text(
        json.dumps(
            {
                "model_type": "llama4_text",
                "hidden_act": "silu",
                "num_hidden_layers": layers,
                "interleave_moe_layer_step": 2,
                "hidden_size": width,
                "num_local_experts": experts,
                "head_dim": HEAD,
                "num_attention_heads": heads,
                "num_key_value_heads": sources,
                "rope_theta": 5e5,
                "rms_norm_eps": 1e-5,
                "vocab_size": vocabulary,
                "eos_token_id": 2,
            }
        )
    )


if __name__ == "__main__":
    from functions.exact.rules import WIDE, settings

    filler(WIDE | settings(sys.argv[3:]), *sys.argv[1:3]).fill()
