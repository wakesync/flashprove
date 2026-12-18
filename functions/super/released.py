# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A checkpoint of Nemotron 3 Super's kind, and its forward pass in float32. See FUNCTION.md."""

import json
import mmap
import os
import sys
import threading
from concurrent.futures import ThreadPoolExecutor
from functools import cached_property

import torch
from torch import einsum
from torch.nn.functional import pad, scaled_dot_product_attention, silu, softplus

from functions.ints.known import files_of, words_of
from functions.super.format import HEAD, LOGIT, LONGEST, downs_of
from functions.super.rules import SUPER
from plan.program import round_up

PAGE, PIECE = 1 << 12, 1 << 25
NAMES = dict(
    width="hidden_size",
    heads="mamba_num_heads",
    groups="n_groups",
    queries="num_attention_heads",
    key_heads="num_key_value_heads",
    latent="moe_latent_size",
    experts="n_routed_experts",
    chosen="num_experts_per_tok",
    neurons="moe_intermediate_size",
    shared="moe_shared_expert_intermediate_size",
    pattern="hybrid_override_pattern",
)
ABSENT = {"M": dict(heads=2, groups=1), "*": dict(queries=4, key_heads=1), "E": dict(latent=1, experts=8, chosen=1, neurons=256, shared=256)}
# The logarithm of the stream's usual rms after each block of Nemotron 3 Super (the median on six texts).
LISTED = """-5.3 -5.3 -5 -4.9 -4.4 -4.2 -3.8 -3.7 -3.6 -3.2 -3.1 -2.8 -2.7 -2.6 -2.4 -2.1 -2 -1.9 -1.7 -1.6 -1.3 -1.3
            -1 -1 -0.7 -0.5 -0.4 -0.2 0 0.1 0.2 0.3 0.4 0.7 0.7 0.8 1 1 1.1 1.2 1.5 1.5 1.6 1.7
            1.8 1.9 2 2.2 2.3 2.5 2.7 2.8 2.9 3 3 3.1 3.2 3.2 3.4 3.4 3.5 3.5 3.6 3.7 3.8 3.8
            3.8 3.8 3.8 3.9 4 4 4 4 4 4.1 4.1 4.1 4.2 4.3 4.3 4.4 4.4 4.5 4.5 4.6 4.7 5.1""".split()


def shape(config, latent=1024):
    """The function's sizes. Zeros fill the latent row, the shared neurons and each key's queries up to their steps."""
    own = {key: config.get(name) for key, name in NAMES.items()}
    for kind, least in ABSENT.items():
        own |= {} if kind in own["pattern"] else least
    words = config["vocab_size"]
    return own | {
        "latent": max(own["latent"], latent),
        "shared": round_up(own["shared"], 256),
        "queries": round_up(own["queries"], 4 * own["key_heads"]),
        "downs": downs_of(own["pattern"]),
        "epsilon": round(1 / config["layer_norm_epsilon"]),
        "ends": {"vocabulary": words, "lines": round_up(words, 256)},
    }


def filled(x, axis, n):
    return pad(x, (0, 0) * (x.dim() - 1 - axis) + (0, n - x.shape[axis])) if x is not None and n > x.shape[axis] else x


class Checkpoint:
    """Reads tensors on many threads, for cards past the file cache."""

    def __init__(self, folder, device):
        self.device, self.entries, self.own = torch.device(device), {}, threading.local()
        self.readers = ThreadPoolExecutor(24, initializer=self.prepare)
        for entries in self.readers.map(self.header, files_of(folder)):
            self.entries |= entries

    def prepare(self):
        self.own.room = mmap.mmap(-1, PIECE + 2 * PAGE, mmap.MAP_PRIVATE)
        self.own.bytes, self.own.stream = torch.frombuffer(self.own.room, dtype=torch.uint8), None
        if self.device.type == "cuda":
            self.own.stream = torch.cuda.Stream(self.device)
            torch.cuda.set_stream(self.own.stream)
            torch.cuda.cudart().cudaHostRegister(self.own.bytes.data_ptr(), len(self.own.room), 0)

    def read(self, path, first, count):
        try:
            file = os.open(path, os.O_RDONLY | os.O_DIRECT * (self.device.type == "cuda"))
        except OSError:  # Not all disks offer it.
            file = os.open(path, os.O_RDONLY)
        skip = first % PAGE
        got = os.preadv(file, [memoryview(self.own.room)[: -(-(skip + count) // PAGE) * PAGE]], first - skip)
        os.close(file)
        assert got >= skip + count
        return self.own.bytes[skip : skip + count]

    def header(self, path):
        size = int.from_bytes(self.read(path, 0, 8).numpy(), "little")
        return {
            name: (path, 8 + size, entry)
            for name, entry in json.loads(self.read(path, 8, size).numpy().tobytes()).items()
        }

    def fetch(self, prefix, wanted=lambda name: True):
        """Starts to read the tensors whose names begin so. Returns a function that waits for them."""
        tensors, pieces = {}, []
        for name, (path, start, entry) in self.entries.items():
            if name.startswith(prefix) and wanted(name):
                x = torch.empty(
                    entry["shape"],
                    dtype={"BF16": torch.bfloat16, "F32": torch.float32}[entry["dtype"]],
                    device=self.device,
                )
                tensors[
                    name.removeprefix(prefix).removeprefix("mixer.") if name != prefix + "norm.weight" else "gain"
                ] = x
                pieces += [
                    (piece, path, start + entry["data_offsets"][0] + i * PIECE)
                    for i, piece in enumerate(x.flatten().view(torch.uint8).split(PIECE))
                ]
        if self.device.type == "cuda":
            torch.cuda.current_stream(self.device).synchronize()  # Earlier work may still use this memory.
        copies = [self.readers.submit(self.copy, *piece) for piece in pieces]

        def wait():
            for copy in copies:
                copy.result()
            return tensors

        return wait

    def copy(self, piece, path, first):
        piece.copy_(self.read(path, first, len(piece)))

    def __getitem__(self, name):
        return self.fetch(name)()[""].float()


class Released:
    stored = torch.float32  # With bfloat16, activations are rounded wherever a server would store them.

    def __init__(self, folder, device, kinds=None, latent=1024, logit=LOGIT):
        self.config, self.file = words_of(folder), Checkpoint(folder, device)
        self.c = shape(self.config, latent) | {"logit": logit} | ({"downs": kinds} if kinds else {})
        self.pattern, self.downs = self.c["pattern"], self.c["downs"]

    @cached_property
    def sizes(self):
        """The logarithm of the stream's usual rms after each block, on random tokens. What is like Super has its listed ones."""
        tokens = torch.randint(self.config["vocab_size"], (4, 256), generator=torch.Generator().manual_seed(0))
        found = [round(float(x.square().mean(-1).median().log2()) / 2, 1) for x in self.streams(self.embedding()[tokens])]
        print("The stream's sizes on random tokens:", *found, file=sys.stderr, flush=True)
        alike = all(self.c[key] == SUPER[key] for key in NAMES) and all(abs(a - float(b)) < 2 for a, b in zip(found, LISTED))
        return [*map(float, LISTED)] if alike else found

    def fetch(self, i, **options):
        """Starts to read block i. Returns a function that waits for its weights."""
        wait = self.file.fetch(f"backbone.layers.{i}.", **options)
        return lambda: self.arrange(self.pattern[i], wait())

    def arrange(self, kind, tensors):
        """The gains of norms are folded into the matrices that follow them. Routed experts stay as they are stored."""

        def get(name):
            return tensors[name].float()

        gain = get("gain")
        if kind == "*":
            heads, n = self.c["key_heads"], self.c["queries"] // self.c["key_heads"] * HEAD
            q, k, v = (get(f"{key}_proj.weight") * gain for key in "qkv")
            q, out = q.unflatten(0, (heads, -1)), get("o_proj.weight").unflatten(1, (heads, -1))
            return dict(q=filled(q, 1, n).flatten(0, 1), k=k, v=v, out=filled(out, 2, n).flatten(1))
        if kind == "M":
            out, taps = get("out_proj.weight") * get("norm.weight"), get("conv1d.weight")[:, 0]
            z, xbc, step = (get("in_proj.weight") * gain).split([out.shape[1], len(taps), len(get("D"))])
            return dict(
                z=z,
                xbc=xbc,
                taps=taps,
                bias=get("conv1d.bias"),
                step=step,
                step_bias=get("dt_bias"),
                rate=get("A_log").exp(),
                skip=get("D"),
                out=out,
            )
        latent, shared = self.c["latent"], self.c["shared"]
        down, up = (
            [filled(tensors.get(f"experts.{e}.{key}_proj.weight"), axis, latent) for e in range(self.c["experts"])]
            for axis, key in enumerate(("down", "up"))
        )
        return dict(
            router=get("gate.weight") * gain,
            bonus=get("gate.e_score_correction_bias"),
            latent=filled(get("fc1_latent_proj.weight") * gain, 0, latent),
            up=up,
            down=down,
            out=filled(get("fc2_latent_proj.weight") * self.config.get("routed_scaling_factor", 1), 1, latent),
            shared_up=filled(get("shared_experts.up_proj.weight") * gain, 0, shared),
            shared_down=filled(get("shared_experts.down_proj.weight"), 1, shared),
        )

    def embedding(self):
        return self.file["backbone.embeddings.weight"]

    def head(self):
        return self.file["lm_head.weight"] * self.file["backbone.norm_f.weight"]

    def keep(self, x):
        return x.to(self.stored).float()

    def times(self, x, w):
        return self.keep(self.keep(x) @ w.float().T)

    def norm(self, x):
        return self.keep(x * (x.square().mean(-1, keepdim=True) + self.config["layer_norm_epsilon"]).rsqrt())

    def stream(self, x):
        """The last stream, from the first on (text, position, feature)."""
        for x in self.streams(x):
            pass
        return x

    def streams(self, x):
        for i, kind in enumerate(self.pattern):
            x = self.keep(
                x + {"M": self.mamba, "*": self.attention, "E": self.experts}[kind](self.norm(x), self.fetch(i)())
            )
            yield x

    def mamba(self, n, w):
        groups, length = self.config["n_groups"], n.shape[1]
        sums = pad(self.times(n, w["xbc"]), (0, 0, 3, 0))
        xbc = self.keep(silu(sum(w["taps"][:, k] * sums[:, k : k + length] for k in range(4)) + w["bias"]))
        x, b, c = (t.unflatten(-1, (groups, -1)) for t in xbc.split([len(w["z"]), 128 * groups, 128 * groups], -1))
        x, step = x.unflatten(-1, (-1, 64)), softplus(self.times(n, w["step"]) + w["step_bias"]).unflatten(
            -1, (groups, -1)
        )
        y = scan(x, b, c, step, w["rate"].view(groups, -1)) + w["skip"].view(groups, -1, 1) * x
        gated = self.keep(y).flatten(2) * silu(self.times(n, w["z"]))
        return self.times(self.norm(gated.unflatten(-1, (groups, -1))).flatten(2), w["out"])

    def attention(self, n, w):
        q, k, v = (self.times(n, w[key]).unflatten(-1, (-1, 128)).transpose(1, 2) for key in "qkv")
        if q.shape[2] > LONGEST:  # so that no array has all the scores
            k, v = (t.repeat_interleave(q.shape[1] // t.shape[1], 1) for t in (k, v))
        return self.times(
            scaled_dot_product_attention(q, k, v, is_causal=True, enable_gqa=True).transpose(1, 2).flatten(2), w["out"]
        )

    def expert(self, x, up, down):
        return self.times(self.times(x, up).relu().square(), down)

    def choose(self, keys):
        return keys.topk(self.config["num_experts_per_tok"]).indices

    def experts(self, n, w):
        scores = torch.sigmoid(n @ w["router"].T)
        chosen = self.choose(scores + w["bonus"])
        shares = scores / scores.gather(-1, chosen).sum(-1, keepdim=True)
        latent = self.times(n, w["latent"])
        total = torch.zeros_like(latent)
        for e, (up, down) in enumerate(zip(w["up"], w["down"])):
            its = (chosen == e).any(-1).nonzero(as_tuple=True)
            total[its] += shares[..., e, None][its] * self.expert(latent[its], up, down)
        return self.keep(self.times(total, w["out"]) + self.expert(n, w["shared_up"], w["shared_down"]))


def scan(x, b, c, step, rate, chunk=128):
    """The Mamba-2 scan in chunks (Dao and Gu, arXiv:2405.21060), on (text, position, group, head, feature)."""
    state, ys = x.new_zeros(len(x), *x.shape[2:], b.shape[-1]), []
    for x, b, c, step in zip(*(t.split(chunk, 1) for t in (x * step[..., None], b, c, step))):
        level = (step * rate).double().cumsum(1)[..., None]
        by_head = level.permute(0, 2, 3, 1, 4)
        weights = (by_head.mT - by_head).float().clamp(max=0).exp() * einsum("nigs,njgs->ngij", c, b).tril()[:, :, None]
        ys.append(
            einsum("nghij,njghp->nighp", weights, x) + einsum("nigs,nghps->nighp", c, state) * (-level).exp().float()
        )
        state = state * (-level[:, -1, ..., None]).exp().float() + einsum(
            "njghp,njgs->nghps", x * (level - level[:, -1:]).exp().float(), b
        )
    return torch.cat(ys, 1)
