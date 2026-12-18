# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Converts other families of models, as Hugging Face transformers loads them, for a wide frame (widen.py).

    python3 -m functions.ints.families MODEL FRAME OUT TOKENS

TOKENS is a JSON list of texts' tokens, all of one length. Their first token is the one with which every request must begin.
They show the usual sizes of the model's numbers, and steer the weights' rounding. score.py says how close the result is.
Reader shows the model to convert.py as a Llama 4 of the frame's width, in which every head has its own k and v.
"""

import json
import math
import sys
from contextlib import ExitStack, contextmanager
from dataclasses import replace
from functools import lru_cache
from pathlib import Path
from types import SimpleNamespace

import own  # ahead of torch, whose temporary folder it must see
import numpy as np
import torch
from torch.nn.functional import pad

from functions.ints import convert, frame, known
from functions.ints.convert import DEVICE, lengths
from functions.ints.pad import repeated
from functions.ints.settings import (
    CARRY_BITS,
    CARRY_SHIFT,
    FACTOR_BITS,
    GROUP,
    HEAD,
    ONES,
    SHARE_BITS,
    SHARE_SHIFT,
    SHELF,
    WEIGHT_BITS,
    bits_for,
)
from functions.ints.wide import FINER, LIFT, longest
from functions.ints.widen import LONGER
from plan.program import round_up

torch.set_grad_enabled(False)
TINY = 2.0**-60
CURVES = {
    "silu": lambda x: np.tanh(x / 2),
    "gelu": lambda x: np.tanh(0.7978846 * x * (1 + 0.044715 * x * x)),
    "relu2": np.sign,
    "erf": lambda x: np.vectorize(math.erf, otypes=[float])(x / 2**0.5),
}  # f(x) = x (1 + this) / 2
# How the chosen experts share the output (wide.usual).
ROUTERS = dict.fromkeys(("granitemoe", "mixtral"), {"mix": [0, 0, 1], "total": [0, 0, 1]}) | {
    "olmoe": {"mix": [0, 0, 1], "total": [0, 1, 0]},
    "phimoe": {"mix": [1, 0, 1], "total": [1, 0, 0], "near": 1},
}


def part(module, names, default=None):
    return next((x for name in names.split() if (x := getattr(module, name, None)) is not None), default)


@contextmanager
def running(model, dtype=torch.float32):
    """The model works on the device and in this type, but each weight goes there only while it is used."""

    def lend(module, given):
        for w in module.parameters(False):
            w.home, w.data = w.data, w.data.to(DEVICE).to(dtype)
        return given[0].to(DEVICE) if isinstance(module, torch.nn.Embedding) else None

    def take_back(module, *_):
        for w in module.parameters(False):
            w.data = w.home

    with ExitStack() as hooks, torch.device(DEVICE):
        for module in model.modules():
            hooks.enter_context(module.register_forward_pre_hook(lend))
            hooks.enter_context(module.register_forward_hook(take_back))
        yield


def logit_scale(config):
    return part(config, "logit_scale", 1) / part(config, "logits_scaling", 1)


def affine(linear):
    """Its lines, each with its bias last. None is left empty, since the converter divides by their lengths."""
    w = part(linear, "weight", linear).to(DEVICE).double()
    w = w.where(w != 0, TINY)
    return torch.cat([w, part(linear, "bias", 0 * w[:, 0]).to(DEVICE)[:, None]], 1)


def probed(norm, n):
    """Any kind of norm on n channels, from what it does."""
    signs = 1 - 2 * (torch.arange(n) % 2).float()
    bias, gain, level = (norm(x[None])[0].double() for x in (0 * signs, 1e4 * signs, 1e4 * signs.abs()))
    return SimpleNamespace(
        gain=(gain - bias).where(gain != bias, TINY) * signs,
        bias=bias,
        centred=level.allclose(bias),
        eps=part(norm, "eps variance_epsilon", 1e-5),
    )  # OLMo's has it in the code.


def noise(shape):
    return torch.randn(shape, dtype=torch.float64, generator=torch.Generator(DEVICE).manual_seed(0))


def balanced(q, k):
    """The shortest lines with the same effect, for pairs that don't turn. There k's bias adds the same to all of a query's scores."""
    (u, a), (v, b) = (torch.linalg.qr(x.mT) for x in (q, pad(k[..., :-32], (0, 32))))
    left, sizes, right = torch.linalg.svd(a @ b.mT)
    spread = torch.linalg.qr(noise(a.shape[1:]))[0] * sizes[:, None].sqrt()
    return spread @ (u @ left).mT, spread @ right @ v.mT


def faint(rows, spare):
    """The converter needs a head's rows to be independent. Spare and dead ones get a noise, whose product in v and o is too small to count."""
    return rows + 0.003 * rows.square().mean(0).sqrt() * noise(rows.shape) * spare[:, None]


def split(sizes, n):
    """For each of n neurons, the one that it is a part of. The loudest get the most parts, since they set their groups' units."""
    more = (sizes[:, None] / torch.arange(1, GROUP + 1)).flatten().topk(n - len(sizes))[1] // GROUP
    return torch.cat([torch.arange(len(sizes)), more])


def sites(layer):
    """A layer's norms. One with norms on its outputs may lack those on its inputs, and a parallel one has only one."""
    first, second, attention = part(layer, "input_layernorm"), part(layer, "post_attention_layernorm"), layer.self_attn
    after = part(layer, "post_feedforward_layernorm")
    return SimpleNamespace(
        outer=first,
        inner=part(layer, "pre_feedforward_layernorm") if after else second or first,
        o=after and second,
        down=after,
        q=part(attention, "q_norm qk_norm"),
        k=part(attention, "k_norm qk_norm"),
        parallel=not second,
    )


class Reader:
    def __init__(self, model, tokens, public, rms=None):
        """Without tokens it reads no weights, and only tells sizes."""
        self.model, self.body, self.own, self.public, self.rms = model.eval(), model.model, model.config, public, rms
        self.width = width = public["shape"]["width"]
        c, self.blocks = self.own, model.model.layers
        self.norms, self.last = list(map(sites, self.blocks)), part(self.body, "norm final_layernorm")
        self.layers, self.ratio, self.head = len(self.blocks), c.hidden_size / width, self.blocks[0].self_attn.head_dim
        self.slots = -(-self.head // HEAD)  # of the frame, for one head
        self.turned = int(self.head * part(c, "partial_rotary_factor", 1))
        self.rule = ROUTERS.get("mixtral" if part(c, "norm_topk_prob") else c.model_type)
        if tokens is None:
            return
        self.eps, self.centred = (
            probed(self.last, c.hidden_size).eps * self.ratio,
            probed(self.last, c.hidden_size).centred,
        )
        self.start = int(tokens[0, 0])
        self.measure(tokens)
        routed = max(range(self.layers), key=lambda i: len(self.modules(i)[2]))
        sizes = [
            [len(half[0][0]) for half in halves] + [len(halves[-1])] for halves in map(self.halves, sorted({0, routed}))
        ]
        self.config = {"rope_theta": 1}
        self.shape = {
            "width": width,
            "queries": 1,
            "key_heads": len(self.attention(0)[0]) // HEAD,
            "dense": sizes[0][0],
        }
        self.shape["neurons"], self.shape["experts"] = next((x[1:] for x in sizes if x[2:]), (GROUP, 1))

    def measure(self, tokens):
        """The streams before and within each layer, the rms of each row that meets a further norm, and the routers' logits."""

        def rms(x):
            return x[..., 1:, :].double().square().mean(-1).sqrt()

        self.seen, streams, norms = {}, [], [norm for n in self.norms for norm in (n.q, n.k, n.o, n.down) if norm]
        hooks = [norm.register_forward_pre_hook(lambda norm, x: self.seen.update({norm: rms(x[0])})) for norm in norms]
        hooks += [x.register_forward_pre_hook(lambda _, x: streams.append(x[0])) for x in (*self.blocks, self.last)]
        hooks += [
            n.inner.register_forward_pre_hook(lambda norm, x: self.seen.update({norm: x[0]}))
            for n in self.norms
            if n.inner
        ]
        routers = filter(None, (self.modules(i)[1] for i in range(self.layers)))
        hooks += [
            router.register_forward_hook(lambda router, _, y: self.seen.update({router: y})) for router in routers
        ]
        self.body(tokens, use_cache=False)
        for hook in hooks:
            hook.remove()
        self.streams, self.sizes = streams, [float(rms(x).max()) for x in streams]
        self.first_token = [self.inputs(i, "outer")[0].clone() for i in range(self.layers)]

    def inputs(self, i, site):
        """What the matrices there read, for the tokens that were seen."""
        x = self.seen.get(site == "inner" and self.norms[i].inner, self.streams[i]).flatten(0, 1).double()
        x = x - self.centred * x.mean(1, keepdim=True)
        x = (
            x
            / (self.floor(i, site) or (x.square().mean(1, keepdim=True) + self.eps / self.ratio).sqrt())
            / self.ratio**0.5
        )
        return pad(pad(x, (0, self.width - 32 - x.shape[1])), (0, 32), value=ONES / self.rms[site])

    def floor(self, i, site):
        """Where the model has no norm, the frame's divides by this, unless the stream's rms is larger still."""
        return (
            0
            if i == self.layers or getattr(self.norms[i], site)
            else 2 * max(self.sizes[i : i + 1 + (site == "inner")])
        )

    def folded(self, lines, norm, floor=0):
        norm = probed(norm, self.own.hidden_size) if norm else SimpleNamespace(gain=floor, bias=0)
        w = lines[:, :-1] * norm.gain * self.ratio**0.5
        return w - self.centred * w.mean(1, keepdim=True), lines[:, -1] + (lines[:, :-1] * norm.bias).sum(1)

    def reading(self, lines, i, site):
        w, bias = self.folded(
            lines, getattr(self.norms[i], site) if i < self.layers else self.last, self.floor(i, site)
        )
        return torch.cat(
            [pad(w, (0, self.width - 32 - w.shape[1])), bias[:, None].expand(-1, 32) * self.rms[site] / (32 * ONES)], 1
        )

    def writing(self, rows):
        return pad(rows - self.centred * rows.mean(1, keepdim=True), (0, self.width - rows.shape[1]))

    def get(self, name):
        c = self.own
        if "embed" in name:
            factor = c.hidden_size**0.5 if c.model_type == "gemma" else part(c, "embedding_multiplier", 1)
            return self.writing(factor * self.body.embed_tokens(torch.arange(c.vocab_size)))
        return (
            self.reading(logit_scale(c) * affine(self.model.lm_head), self.layers, "outer")
            if "head" in name
            else self.gain(0)
        )

    def gain(self, i):
        return torch.ones(self.width, dtype=torch.float64)

    # Attention

    def window(self, i):
        return (
            part(self.own, "sliding_window")
            if part(self.own, "layer_types", ["sliding"] * self.layers)[i].startswith("sliding")
            else None
        )

    def rotary(self, i):
        return True

    def turning(self, i):
        """Each pair's frequency, and the factor that its cosines and sines put on a score."""
        c, by_kind = self.own, part(self.body, "rotary_embs")
        rotary = (
            by_kind[c.layer_types[i]]
            if by_kind
            else self.window(i) and part(self.body, "rotary_emb_local") or self.body.rotary_emb
        )
        if rotary is None:
            return torch.zeros(self.head // 2, dtype=torch.float64), torch.ones(self.head // 2, dtype=torch.float64)
        on = part(
            self.blocks[i].self_attn,
            "use_rope",
            self.window(i) or c.model_type not in ("cohere2", "exaone4") or not c.sliding_window,
        )
        frequencies, scaling = rotary.rope_init_fn(rotary.config, DEVICE)
        frequencies = pad(frequencies.double() * bool(on), (0, (self.head - self.turned) // 2))
        return frequencies, torch.where(frequencies > 0, part(rotary, "short_mscale", scaling) ** 2, 1.0)

    def paired(self, x):
        """Rows of q or k, on (query head, pair, coordinate). A small head's pairs are repeated."""
        x, turned = x.unflatten(0, (-1, self.head)), self.turned
        if not self.own.model_type.startswith(("llama4", "cohere", "helium")):
            x = torch.cat([torch.stack(x[:, :turned].chunk(2, 1), 2).flatten(1, 2), x[:, turned:]], 1)
        x = x.repeat_interleave(self.own.num_attention_heads // len(x), 0)
        return repeated(x.unflatten(1, (-1, 2)), 1, self.slots * HEAD // 2)

    @lru_cache(3)
    def projections(self, i):
        c, attention = self.own, self.blocks[i].self_attn
        if hasattr(attention, "qkv_proj"):
            lines = affine(attention.qkv_proj).split(
                [n * self.head for n in (c.num_attention_heads, c.num_key_value_heads, c.num_key_value_heads)]
            )
        else:
            lines = [affine(getattr(attention, f"{name}_proj")) for name in "qkv"]
        return [self.reading(x, i, "outer") for x in lines]

    def head_lines(self, i, name):
        """The lines, and if they have a norm: each one's weight in the mean square, and epsilon. Then they are a quarter
        as long as the norm would make them, which leaves its factor two more bits."""
        lines, norm, once = (
            self.projections(i)["qk".index(name)],
            getattr(self.norms[i], name),
            repeated(torch.ones(self.head // 2), 0, self.slots * HEAD // 2, True),
        )
        factor = (
            once
            * repeated(self.turning(i)[1], 0, len(once))
            * part(self.blocks[i].self_attn, "scaling", self.head**-0.5)
            * HEAD**0.5
        )
        factor = (factor if name == "q" else 1 + 0 * once)[:, None]
        if not norm:
            return (self.paired(lines) * factor[..., None]).flatten(0, 2), None
        norm = probed(norm, n := len(part(norm, "weight", range(self.head))))
        factor, usual = (
            factor * self.paired(norm.gain.repeat(len(lines) // n)),
            4 * self.seen[getattr(self.norms[i], name)].median(),
        )
        lines, norm.eps = lines / usual, float(norm.eps / usual**2)
        heads = self.own.num_attention_heads if n > self.head else 1
        norm.weights, norm.together = (once[:, None] / factor**2 / (heads * self.head)).flatten(), heads * self.slots
        return (self.paired(lines) * factor[..., None]).flatten(0, 2), norm

    def attention(self, i):
        """One more head has a constant v, for the output's bias."""
        heads, room, o = (
            self.own.num_attention_heads,
            self.slots * HEAD - self.head,
            affine(part(self.blocks[i].self_attn, "o_proj dense")),
        )
        (q, _), (k, _), v = (
            self.head_lines(i, "q"),
            self.head_lines(i, "k"),
            self.projections(i)[2].unflatten(0, (-1, self.head)),
        )
        if (
            not self.norms[i].q
            and (still := repeated(self.turning(i)[0], 0, self.slots * HEAD // 2).repeat_interleave(2) == 0).any()
        ):
            a, b = (x.view(heads, len(still), -1) for x in (q, k))
            a[:, still], b[:, still] = balanced(a[:, still], b[:, still])
        *o, bias = self.writing(o.T * part(self.own, "residual_multiplier", 1)).split(self.head)
        v, o = (
            pad(x, (0, 0, 0, room)).flatten(0, 1) for x in (v.repeat_interleave(heads // len(v), 0), torch.stack(o))
        )
        spare = (torch.arange(len(v) + HEAD) % (self.head + room) >= self.head) | (
            torch.arange(len(v) + HEAD) >= len(v)
        )
        spare[: len(v)] |= (sizes := v.norm(dim=1) * o.norm(dim=1)) < 1e-6 * sizes.mean()
        if bias.any():
            constant = pad(torch.full((HEAD, 32), self.rms["outer"] / (32 * ONES)), (self.width - 32, 0))
            q, k, v, o = (torch.cat(x) for x in ((q, q[:HEAD]), (k, k[:HEAD]), (v, constant), (o, 0 * o[:HEAD])))
        v, o = faint(v, spare[: len(v)]), faint(o, spare[: len(v)])
        o[-HEAD:] += bias.any() * (bias / HEAD - o[-HEAD:].mean(0))
        return q, k, v, o.T

    # Neurons

    def modules(self, i):
        """The dense neurons, the router and the experts."""
        mlp = part(self.blocks[i], "mlp feed_forward block_sparse_moe")
        if shared := part(self.blocks[i], "shared_mlp"):
            shared = SimpleNamespace(gate_up_proj=shared.input_linear, down_proj=shared.output_linear)
        if not (router := part(mlp, "router gate")):
            return mlp or shared, None, []
        if hasattr(mlp, "input_linear"):
            both = zip(mlp.input_linear.weight, mlp.output_linear.weight)
        elif hasattr(mlp.experts, "gate_up_proj"):
            both = zip(mlp.experts.gate_up_proj.mT, mlp.experts.down_proj.mT)
        else:
            return None, router, list(mlp.experts)
        return (
            part(mlp, "shared_expert"),
            part(router, "layer", router),
            [SimpleNamespace(gate_up_proj=a, down_proj=b) for a, b in both],
        )

    def curve(self):
        return CURVES[known.curve_of(self.own)]

    def room(self, i):
        """The most neurons that the frame has for the dense ones, or for an expert. Shared experts get no spare ones."""
        shape, (dense, _, experts) = self.public["shape"], self.modules(i)
        if dense:
            return shape["neurons"] * (not experts)
        blocks = (shape["neurons"] - 2 * GROUP) // shape["block"] // self.own.num_experts_per_tok
        return shape["block"] * min(
            blocks, 1 << bits_for((SHELF * shape["shelves"] - 1) // (2 * round_up(len(experts), 8))) >> 1
        )

    def count(self, n, i):
        """With spare ones, into which the loudest are split."""
        n = max(round_up(n, GROUP), 2 * GROUP)
        return max(n, min(n + round_up(n // 32, 2 * GROUP) * self.public.get("spare", True), self.room(i)))

    def most(self, i):
        """The most heads, dense neurons, neurons of an expert and experts that the layer can take."""

        def neurons(mlp):
            down = part(mlp, "down_proj w2 fc2 c_proj")
            return self.count(part(down, "weight", down).shape[1] + 32 * (part(down, "bias") is not None), i)

        (dense, _, experts), o = self.modules(i), part(self.blocks[i].self_attn, "o_proj dense")
        return (
            self.own.num_attention_heads * self.slots + (o.bias is not None),
            neurons(dense) if dense else 2 * GROUP,
            neurons(experts[0]) if experts else 0,
            len(experts),
        )

    def neurons(self, mlp, i):
        """A neuron without a gate has the up sum 1, or for a square its own. 32 more are constant, for the output's bias."""
        if hasattr(mlp, "gate_up_proj"):
            gate, up = affine(mlp.gate_up_proj).chunk(2)
        else:
            gate, up = affine(part(mlp, "gate_proj w1 up_proj fc1 c_fc")), part(mlp, "up_proj w3")
            up = affine(up) if up else pad(0 * gate[:, 1:], (0, 1), value=1)
        down = self.writing(affine(part(mlp, "down_proj w2 fc2 c_proj")).T * part(self.own, "residual_multiplier", 1))
        down, bias = down[:-1], down[-1]
        if bias.any():
            constant = pad(torch.full((32, 1), 2.0), (self.own.hidden_size, 0))
            gate, up, down = (
                torch.cat([gate, constant]),
                torch.cat([up, constant]),
                torch.cat([down, bias.expand(32, -1) / 64 / (1 + self.curve()(2))]),
            )
        gate, up = (self.reading(x, i, "inner") for x in (gate, up))
        whole = split(lengths(gate) * lengths(up) * down.norm(dim=1), self.count(len(gate), i))
        return gate[whole], up[whole], (down / whole.bincount()[:, None])[whole].T

    def halves(self, i):
        dense, _, experts = self.modules(i)
        experts = [self.neurons(e, i) for e in experts]
        if not dense:  # A few stand in, and their output is zeroed later.
            gate, up, down = experts[0]
            return [[(gate[: 2 * GROUP], up[: 2 * GROUP], down[:, : 2 * GROUP])], experts]
        return [[self.neurons(dense, i)]] + [experts] * bool(experts)

    def routing(self, i):
        """The router's lines and biases. A softmax counts octaves."""
        return self.folded(
            affine(self.modules(i)[1]) / math.log(2) ** bool(self.rule), self.norms[i].inner, self.floor(i, "inner")
        )

    def shares(self, i):
        """Roughly those of the chosen experts, for the tokens that were seen."""
        shares = self.seen[self.modules(i)[1]].softmax(-1).topk(self.own.num_experts_per_tok)[0]
        return shares if self.rule["total"][1] else shares / shares.sum(1, keepdim=True)

    def router(self, i):
        return pad(self.routing(i)[0], (0, self.width - self.own.hidden_size)) if self.modules(i)[1] else None


class Converter(convert.Converter):
    """It goes through the layers in order, since each norm's gain settles the next layer's unit."""

    LEAST_FACTOR = 2**9  # of a norm on an output, for the tokens that were seen
    LEAST_SHARE = 130  # So a total of all experts' powers fits its planes.
    COARSEST = 2**7  # the unit of a line under a norm on q or k, over the finest that it could have

    def __init__(self, *args):
        super().__init__(*args)
        self.units, self.pool_lines, self.spare, self.unit = {}, {}, 1, 0

    @property
    def carried(self):
        return self.unit, [*self.pool_lines.items()]

    @carried.setter
    def carried(self, given):
        self.unit, self.pool_lines = given[0], dict(given[1])

    def moments(self, i, site):
        """They steer the weights' errors away from the usual inputs, and into the channels that the model lacks."""
        if i is None or site == "o":
            return None
        own = (torch.arange(self.width) < self.release.own.hidden_size).double().diag() / self.release.ratio
        if site == "gradient":
            return own
        x = self.release.inputs(i, "outer" if site == "stream" else site)
        return x.T @ x / len(x) + own / 2

    def wanted_unit(self, i):
        model, unit = self.release, self.finest_unit(i)
        if norm := model.norms[i].o:
            unit *= float(probed(norm, model.own.hidden_size).gain.square().mean().sqrt()) / (
                self.LEAST_FACTOR * float(model.seen[norm].max())
            )
        return unit

    def output_unit(self, i):
        return self.finest_unit(i) if self.release.norms[i].o else self.unit

    def numbers(self, unit, floor):
        return {
            "eps": 0 if floor else round(self.eps / unit**2),
            "floor": round(floor * self.release.own.hidden_size**0.5 / unit),
        }

    def outer_norm(self, unit, length, following):
        """The rows that were seen, with the first, stay under a third of the stream's cap."""
        model = self.release
        least = (
            lambda i: 3
            * float(model.streams[min(i, model.layers)].norm(dim=-1).max())
            / (self.stream.target << CARRY_BITS + 1)
        )
        wanted = max(
            max(self.wanted_unit(min(following + i, model.layers - 1)), least(following + i)) / 4**i for i in range(2)
        )
        gain = int(unit / wanted * 2 ** (CARRY_SHIFT - 1) / self.stream.target)
        self.unit = unit / gain * 2 ** (CARRY_SHIFT - 1) / self.stream.target
        shift = self.recipe.outer_shift if following else self.recipe.embedding_bits + 1
        return self.stream.norm(0, shift) | self.numbers(unit, self.release.floor(following, "outer")) | {"gain": gain}

    @staticmethod
    def factor(target, eps):
        return {"target": round(target), "eps": math.ceil(max(eps, target**2 / 4**FACTOR_BITS))}

    @lru_cache(2)
    def normed_lines(self, i, key):
        """Each line's weight in the norm, and a least length for the lines so weighted. The one-time proof bounds a head by its shortest."""
        lines, norm = self.release.head_lines(i, key)
        sizes = lengths(lines) * norm.weights.sqrt()
        return norm.weights.view(-1, HEAD // 2, 2).mT.flatten(), float(sizes.pow(3).sum() / sizes.square().sum())

    def line_lengths(self, i, key, lines):
        """A line also counts as longer if the first token's sum wouldn't fit its bits."""
        first = (
            (lines @ self.release.first_token[i]).abs()
            * (key != "q")
            * self.stream.steps
            / (2 ** (WEIGHT_BITS["first_k"] - 1) - 1)
        )
        if key == "v" or not self.release.norms[i].q:
            return lengths(lines).maximum(first)
        weights, least = self.normed_lines(i, key)
        return lengths(lines).maximum(first).maximum(least / weights.sqrt().view(first.shape))

    def line_units(self, i, key, lines, units):
        """A norm needs a line's sums even where its gain is next to nothing. So it is made longer than its scale assumes,
        and a pair of such lines loses its scales."""
        if key == "v" or not self.release.norms[i].q:
            return units
        self.units[key] = units.minimum(self.line_lengths(i, key, lines) * self.COARSEST / self.stream.steps)
        if key == "q":
            self.live = (self.units[key] == units).view(-1, 2, HEAD // 2).any(1).flatten()
        return self.units[key]

    def largest_sum(self, i):
        plain = self.spare * max(self.recipe.sum, 1 << WEIGHT_BITS["first_k"] - 1)
        return max(
            [plain]
            + [1.02 * self.stream.steps / self.normed_lines(i, key)[1] for key in "qk" if self.release.norms[i].q]
        )

    def attention(self, i):
        """If the filler may have to hold queries (worst.py), they leave room for its norm."""
        limit = self.release.public["limits"]["routed/score" if i else "first/score"] / self.release.slots
        for self.spare in 1, 2:
            layer, weights = super().attention(i)
            bound = (
                np.multiply(layer["q"]["reach"], layer["k"]["reach"], dtype=float).max()
                * (self.recipe.amplitude / 2 ** layer["q"]["shift"]) ** 2
            )
            if layer["q"]["boost"] * bound < 0.95 * limit or self.release.norms[i].q:
                break
        return layer, weights

    def half(self, i, experts, *args):
        """The one-time proof's bound on a layer's end leaves the experts' shares, h and Wd few bits in all. They get equal errors."""
        model, half = self.release, super().half(i, experts, *args)
        if len(experts) == 1 or not model.rule:
            return half
        chosen, block, rms = (
            model.own.num_experts_per_tok,
            model.public["shape"]["block"],
            float(half.down[0].float().std()),
        )
        line = max(
            float(x.norm(dim=0).max())
            for down, order in zip(half.down, half.order)
            for x in down[order].float().split(block)
        )
        squares = np.add.reduceat(
            (half.rest * half.gate * self.recipe.sum**2) ** 2, range(0, len(half.gate), block // GROUP)
        )
        end = (
            1.1
            * line
            * chosen
            * ((self.width * GROUP * squares) ** 0.5).sum()
            / longest(model.public["layers"][0]["outer"])
        )
        uneven = float(chosen / model.shares(i).square().sum(1).median()) ** 0.5
        fill = min((model.ratio**2 * half.usual / (uneven * end * rms**2)) ** (1 / 3), 1)
        shared = self.pool_lines.setdefault(i // 2, fill * line)  # Two layers have one bound on their lines.
        fill, end = min(shared / line, 1), end * max(shared / line, 1)
        half = super().half(i, experts, *args, fill) if fill < 1 else half
        half.keep = min(int(self.unit / max(end, half.least / 2 ** (SHARE_BITS - 2))) // 2 * 2, 2**10) or 1
        half.least = max(
            half.least, (uneven * half.usual * self.unit / half.keep) ** 0.5, self.LEAST_SHARE * self.unit / half.keep
        )
        return half

    def sharing(self, i, whole):
        """The words by which a whole share is this number. A constant in the scores makes up for rounding the shares down."""
        model, chosen = self.release, self.release.own.num_experts_per_tok
        (one, *mix), total, near = (model.rule.get(key, 0) for key in ("mix", "total", "near"))
        times = int(2**SHARE_SHIFT / (whole + total[2] * chosen / 2))
        one = one or min(int(2**22 / whole / model.shares(i)[:, 0].median()), 2 ** frame.BITS["rule"] // times - 1)
        return {
            "chosen": chosen,
            "mix": [one, *mix],
            "total": [times * one * (not total[2]), times * total[1], times * total[2]],
            "near": times * near,
        }

    def head_norm(self, norm, numbers, units):
        numbers["scale"] = (torch.tensor(numbers["scale"]) * self.live).tolist()
        weights = norm.weights.view(-1, HEAD // 2, 2).mT.flatten() * units**2
        times = (2**22 - 1) / float(weights.max())
        weights, factor = (weights * times).round().clamp(min=1), self.factor(2**FINER * times**0.5, norm.eps * times)
        reach = (torch.tensor(numbers["scale"]).view(-1, 1, HEAD // 2) / weights.view(-1, 2, HEAD // 2).sqrt()).amax(
            (1, 2)
        ) * times**0.5
        numbers["reach"] = (1.005 * reach).ceil().long().clamp(min=2**22).tolist()  # A head may have no pair left.
        return factor | {"weights": weights.long().tolist()}

    def output_norm(self, norm, weights, key, counts, unit, end):
        """The converted matrix, whose sums have this unit, becomes the second one. The first takes the norm's gain."""
        d, turned, w = (
            self.release.own.hidden_size,
            convert.turn(torch.eye(self.width, dtype=torch.float64)),
            weights[key].double(),
        )
        norm = probed(norm, d)
        first, second = turned[:d].T * norm.gain @ (turned[:d] @ w), w * counts
        a, b = 511 / float(first.abs().max()), (511 if key == "o" else 127) / float(second.abs().max())
        weights[key], weights[f"second_{key}"] = (a * first).round().short(), (b * second).round().short()
        return self.factor(b * d**0.5 / (a * end), norm.eps * d * (b / unit) ** 2) | {"on": True}

    def layer(self, i):
        model, unit, units = self.release, self.unit, self.output_unit(i)
        (layer, weights, _), norms = self.blocks(i), model.norms[i]
        end, frequencies = unit / layer["keep"], repeated(model.turning(i)[0], 0, model.slots * HEAD // 2)
        layer["more"] = more = {
            "frequencies": frequencies.tolist() * (2 // model.slots),
            "joined": model.slots > 1,
            "norms": {},
        }
        layer["inner"] |= self.numbers(unit, model.floor(i, "inner"))
        if not model.modules(i)[0]:
            weights["down"].zero_()
            layer["halves"][0] |= {"weight": 1, "loud": 1}
        for name in "qk" * bool(norms.q):
            norm = model.head_lines(i, name)[1]
            more["norms"][name], more["together"] = self.head_norm(norm, layer[name], self.units[name]), norm.together
        if model.window(i):
            more["window"] = model.window(i)
        if norms.o:
            (half,) = layer["halves"]
            counts, h_unit = torch.ones(weights["down"].shape[-1]), units / layer["keep"] * half["weight"]
            counts[-GROUP:], half["weight"], weights["down"] = half["loud"], 1, weights["down"][0]
            layer["keep"] = 1 << max(
                round(math.log2(unit * self.LEAST_FACTOR * model.seen[norms.down].max() / h_unit)), 0
            )
            end = unit / layer["keep"]
            more["norms"] |= {
                "o": self.output_norm(norms.o, weights, "o", 1, units, unit),
                "down": self.output_norm(norms.down, weights, "down", counts, h_unit, end),
            }
        if layer["router"] and model.rule:
            bias = (model.routing(i)[1] * 2**self.recipe.router_unit).round().long() + LIFT
            more |= self.sharing(i, layer["halves"][1]["weight"]) | {"lift": LIFT, "bias": bias.tolist()}
            layer["halves"][1]["weight"] = 1  # The shares have taken it over.
        if norms.parallel:
            more["aside"], weights["second_o"] = layer["keep"], weights.pop("o")
        return layer | {"outer": self.outer_norm(end, None, i + 1)}, weights

    def head(self):
        if (found := super().head())[0] < self.release.public.get("least_unit", 0):
            raise known.Misfit("the head's longest lines allow larger logits than the class, which has about 990 nats")
        return found

    def settings(self, *args):
        c = self.release.own
        words = {
            "lines": c.vocab_size + -c.vocab_size % 256,
            "vocabulary": c.vocab_size,
            "start": self.release.start,
            "stops": [x for x in np.ravel(self.release.model.generation_config.eos_token_id).tolist() if x is not None],
        }
        return super().settings(*args) | {"words": words}


def write(model, tokens, public, out, recipe=convert.RECIPES["twelve"], resume=False):
    convert.in_fixed_order(warn_only=True)
    width, layer = public["shape"]["width"], public["layers"][0]
    convert.CONSTANT = {width: 32}
    rms = {site: (layer[site]["target"] >> layer[site]["shift"]) / 8 / width**0.5 for site in ("outer", "inner")}
    with running(model):
        reader = Reader(model, tokens.to(DEVICE), public, rms)
        recipe = replace(
            recipe,
            outer_rms=rms["outer"],
            inner_rms=rms["inner"],
            bend=reader.curve(),
            head_unit=public["unit"],
            ones=ONES,
            steepest=68 if reader.curve() is np.sign else 88,
            flattest=8,
            most_keep=2,
            least_o_scale=public.get("least_o", 2**33 + 1),
            shrink_keys=True,
            outer_shift=layer["outer"]["shift"] - LONGER,
            inner_shift=((0, layer["inner"]["shift"] - FINER),),
            first_step=recipe.first_step / (1.7 if reader.curve() in (CURVES["gelu"], CURVES["erf"]) else 1),
        )
        convert.main(["", str(out), *["--resume"] * resume], Converter(reader, recipe))


if __name__ == "__main__":
    folder, name, out, tokens = sys.argv[1:]
    write(known.loaded(folder), torch.tensor(json.loads(Path(tokens).read_text())), frame.listed(name), out)
