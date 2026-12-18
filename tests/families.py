# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Made-up models of many families, each as Hugging Face transformers defines it, in one wide frame.

    python3 tests/families.py [--prove | --real] [--worst] [FAMILY ...]

F's logits must be near the model's own. With --prove, one program proves each model's greedy replies. --worst gives the
converted models the weights and texts that make their numbers largest. --real writes six layers of some at their
true widths, for the GPU prover on two cards.
"""

import json
import re
import subprocess
import sys
from dataclasses import replace
from pathlib import Path

sys.path.insert(1, str(Path(__file__).resolve().parent.parent))
import own
import numpy as np
import torch
from transformers import AutoConfig, AutoModelForCausalLM

from wide import ENGINE, ROOT, WORDS
from functions.ends import gumbel
from functions.ints import convert, curves, families, frame, model, wide, widen
from functions.ints.settings import ONES, inner_code, save, stream_code, weight_digits
from plan.check import Trace
from plan.equation import SHORT

CARDS, POSITIONS, LAYERS, UNIT = 2, 64, 4, 21
SHAPE = dict(width=768, queries=2, key_heads=4, dense=1280, neurons=1280, block=128, experts=16, ranks=4, shelves=6)
RECIPE = replace(
    convert.RECIPES["twelve"],
    sum=1_100_000,
    v_shift=5,
    octave=((0, 16),),
    pair_shift=22,
    h_shift=((0, 19),),
    stages=[(bits, step - 2) for bits, step in convert.RECIPES["twelve"].stages],
    router_unit=26,
)
SIZES = dict(
    vocab_size=1000,
    hidden_size=384,
    intermediate_size=600,
    num_hidden_layers=3,
    num_attention_heads=6,
    num_key_value_heads=2,
    max_position_embeddings=128,
    bos_token_id=1,
    eos_token_id=2,
    pad_token_id=0,
)
EXPERTS = dict(intermediate_size=256, num_local_experts=7, num_experts=7, num_experts_per_tok=3)
LARGE_HEADS = dict(num_attention_heads=4, head_dim=256)
LONG_ROPE = dict(
    type="longrope",
    short_factor=[1.5] * 32,
    long_factor=[2] * 32,
    short_mscale=1.2,
    long_mscale=1.2,
    original_max_position_embeddings=128,
)
FAMILIES = {
    "llama": dict(
        rope_scaling=dict(rope_type="yarn", factor=4.0, original_max_position_embeddings=32),
        attention_bias=True,
        mlp_bias=True,
    ),
    "mistral": dict(sliding_window=9) | LARGE_HEADS,
    "llama4_text": dict(
        head_dim=128,
        intermediate_size=256,
        intermediate_size_mlp=600,
        num_local_experts=5,
        moe_layers=[0, 1],
        no_rope_layers=[1, 0, 1],
    ),
    "granite": dict(embedding_multiplier=12.0, residual_multiplier=0.22, attention_multiplier=0.1, logits_scaling=2.0),
    "granitemoe": EXPERTS | dict(attention_multiplier=0.1),
    "olmoe": EXPERTS,
    "phimoe": EXPERTS | dict(num_experts_per_tok=2, attention_bias=True, lm_head_bias=True, rope_scaling=LONG_ROPE),
    "phi": dict(num_key_value_heads=6),
    "phi3": dict(num_attention_heads=4, partial_rotary_factor=0.75),
    "smollm3": dict(no_rope_layers=[1, 0, 1]),
    "stablelm": dict(use_qkv_bias=True),
    "starcoder2": {},
    "nemotron": {},
    "arcee": {},
    "cohere": dict(logit_scale=0.5),
    "cohere2": dict(logit_scale=0.5, sliding_window=9, num_hidden_layers=4),
    "gemma": LARGE_HEADS,
    "mixtral": EXPERTS | dict(sliding_window=9),
    "ministral": dict(
        sliding_window=9, head_dim=64, layer_types=["full_attention", "sliding_attention", "sliding_attention"]
    ),
    "granitemoehybrid": dict(
        attention_multiplier=0.1,
        shared_intermediate_size=600,
        num_local_experts=0,
        layer_types=["attention"] * 3,
        mamba_n_heads=8,
    ),
    "olmo": {},
    "helium": dict(head_dim=64),
    "olmoe normed": EXPERTS | dict(norm_topk_prob=True),
    "stablelm parallel": dict(use_parallel_residual=True),
    "llama erf": dict(hidden_act="gelu"),
    "gemma3_text": LARGE_HEADS
    | dict(sliding_window=9, layer_types=["sliding_attention", "full_attention", "sliding_attention"]),
    "olmo2": {},
    "olmo3": dict(sliding_window=9, num_hidden_layers=4),
    "exaone4": dict(sliding_window=9, num_hidden_layers=4),
}
REFUSED = "gemma3_text", "olmo2", "olmo3", "exaone4"  # They have norms on their outputs (functions/ints/FUNCTION.md).

REAL = {
    "llama": (4096, 32, 8, 14336),
    "phi": (2560, 32, 32, 10240),
    "olmoe": (2048, 16, 16, 1024, dict(num_experts=64, num_experts_per_tok=8)),
    "phimoe": (4096, 32, 8, 6400, dict(num_local_experts=4)),
}


def made_up(family, **more):
    torch.manual_seed(0)
    config = AutoConfig.for_model(family.split()[0], **SIZES | FAMILIES[family] | more, attn_implementation="eager")
    made = AutoModelForCausalLM.from_config(config).eval()
    for name, w in made.named_parameters():
        w.copy_(w + 0.2 * torch.randn_like(w) if w.dim() == 1 else torch.randn_like(w) / w.shape[-1] ** 0.5)
        if name.endswith(("q_norm.weight", "k_norm.weight")):  # Trained models have many dead pairs.
            w[::8] = 0
    if family == "granite":  # A channel that no token uses, but that takes the first layer's scores past their bound.
        made.model.embed_tokens.weight[:, 0], made.model.layers[0].input_layernorm.weight[0] = 0, 200
    tokens = torch.randint(3, config.vocab_size, (CARDS, 16))
    tokens[:, 0] = config.bos_token_id
    while tokens.shape[1] <= POSITIONS:
        tokens = torch.cat([tokens, made(tokens).logits[:, -1:].argmax(-1)], 1)
    return made, tokens


def requests_of(tokens, public, prompt=16):
    return [
        {"seed": "00" * 32, "temperature": 0, "prompt": [public["words"]["start"], *x[1:prompt]], "reply": x[prompt:]}
        for x in tokens.tolist()
    ]


def longest_line(code, norm, settings):
    """For a stream whose channels are all alike."""
    width, mix = settings["shape"]["width"], [[4, 5], [3, 3, 4]][code.features - 2]
    inputs = np.r_[[(norm["target"] >> norm["shift"]) / 8 / width**0.5] * (width - 32), [ONES] * 32]
    lines = (
        np.outer(mix, (scale * inputs + np.arange(width) / width).astype(int))
        for scale in 25 / ONES * 0.998 ** np.arange(3000)
    )
    return next(w for w in lines if ((code.gauge @ w) ** 2).sum() <= code.cap(norm, width, settings["sum"], ONES))


def worsen(folder, settings, tokens):
    """All neurons and heads pull one way. A norm on an output sees either nothing or the most. Returns texts of odd tokens."""
    for i, layer in enumerate(settings["layers"]):
        line, seen = longest_line(inner_code(layer), layer["inner"], settings), i % 2 or "aside" in layer["more"]
        worst = {
            "v": longest_line(stream_code(settings), settings["start"], settings),
            "gate": line,
            "up": line,
            "o": 511,
            "down": 511,
            "second_o": 511 * seen,
            "second_down": 127 * seen,
        }
        for path in (folder / f"layer{i}").iterdir():
            old, digits = np.fromfile(path, np.int8), weight_digits(path.name, settings, layer)
            if (
                path.name == "routed_down" and "chosen" in layer["more"]
            ):  # The converter leaves no room for longer lines.
                save(path, np.full(old.size // 2, int(np.std([1, 256] @ old.reshape(2, -1)))), digits)
            elif (key := path.name.removeprefix("routed_")) in worst and old.any():
                save(path, np.resize(np.int16(worst[key]), old.size // digits), digits)

    code, width = stream_code(settings), settings["shape"]["width"]
    lines = [
        code.along[0] @ np.fromfile(folder / f"layer0/{key}", np.int8).reshape(-1, code.features, width) for key in "qk"
    ]
    rows = [np.ones(width), np.zeros(width), np.arange(width) == 0]
    rows += [row for w in lines for row in (w[np.linalg.norm(w, axis=1).argmax()], np.linalg.svd(w[:128], False)[2][0])]
    rows = [size * row / (abs(row).max() or 1) for row in rows for size in (2**22 - 1, -(2**22), 1)]
    save(folder / "embedding/lines", np.resize(np.int32(rows), (settings["words"]["lines"], width)), 3)
    return torch.stack([0 * tokens[0], torch.arange(tokens.shape[1])])


def longest_end(F, trace):
    return max(
        np.linalg.norm(trace.leaf(a).reshape(-1, SHAPE["width"]).astype(float), axis=1).max()
        for a in F.stores
        if a.name.endswith("/end")
    )


def run(F, own, requests):
    private, trace = json.loads((own / "private.json").read_text()), Trace(F, {})
    call = lambda name, args, bufs, config: model.call(name, args | private.get(args.get("private"), {}), bufs, config)
    trace.run(call, own, F.program.header["config"] | private["config"] | {"request_lines": requests})
    return trace


def error(F, trace, wanted):
    """The median over the tokens of the rms error of the logits, over their rms."""
    features = next(a for a in reversed(F.stores) if a.name.endswith("head/input"))
    lines = trace.leaf(next(c for c in F.commitments if c.name == "head")["lines"]).reshape(WORDS["lines"], -1)
    logits = model.times(trace.leaf(features).reshape(len(wanted), -1), lines[: wanted.shape[1]]) / 2**UNIT
    return np.quantile(np.linalg.norm(logits - wanted, axis=1) / np.linalg.norm(wanted, axis=1), [0.5, 0.9])


def main(names, prove, worst):
    out, convert.Rounder.GRID_BITS = ROOT / ("out/families" + "-worst" * worst), 10
    norms = {"outer": {"target": 38_912 << 39, "shift": 39, "eps": 0}, "inner": {"target": 43_008 << 37, "shift": 37}}
    sketch = {
        "shape": SHAPE,
        "unit": UNIT,
        "layers": [norms],
        "limits": widen.LIMITS | {"routed/score": widen.LIMITS["score"]},
    }
    router = {
        "bits": RECIPE.share_bits,
        "sigmoid": curves.sigmoid_curve(2**RECIPE.router_unit, RECIPE.share_bits, RECIPE.sigmoid_gates),
    }

    def widened(family):
        made, tokens = made_up(family)
        families.write(made, tokens, sketch, out / family / "narrow", RECIPE)
        settings = json.loads((out / family / "narrow/settings.json").read_text()) | {
            "sum": RECIPE.sum,
            "logit": RECIPE.logit,
        }
        return widen.Widened(settings, SHAPE, LAYERS, CARDS, WORDS, router), made, tokens

    public = widened("llama")[0].frame(POSITIONS)
    F = wide.FramedWide(public, CARDS, 1, POSITIONS, plan=False, toy=True).F
    if prove:
        wide.FramedWide(public, CARDS, 1, POSITIONS, **ENGINE).F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    for family in names:
        (own_settings, made, tokens), own = widened(family), out / family
        assert own_settings.frame(POSITIONS) == public, "the frame depends on the model"
        tokens = worsen(own / "narrow", own_settings.small, tokens) if worst else tokens
        try:
            own_settings.fill(public, own / "narrow", own, POSITIONS)
        except ValueError as reason:
            assert family in REFUSED
            print(f"{family}: refused, {reason}", flush=True)
            continue
        trace = run(F, own, requests := requests_of(tokens, public))
        if worst:
            print(
                f"{family}: a layer's end reaches {longest_end(F, trace) / wide.longest(public['layers'][0]['outer']):.1%} of its limit",
                flush=True,
            )
        else:
            median, high = error(F, trace, made(tokens[:, :-1]).logits.flatten(0, 1).numpy())
            print(
                f"{family}: the logits are off by {median:.2%}, and for a tenth of the tokens by over {high:.2%}",
                flush=True,
            )
            assert median < 0.05
        if prove:
            (own / "requests").write_text("".join(json.dumps(x) + "\n" for x in requests))
            shown = ["--keep", own, "--receipts", own / "receipts"]
            for prover, program in ("tests/commit.py", out / "setup.jsonl"), ("cpu/prove", out / "proof.jsonl"):
                subprocess.run(
                    [
                        ROOT / prover,
                        program,
                        own / "proof",
                        *shown,
                        "--test-keys",
                        "--weights",
                        own,
                        "--requests",
                        own / "requests",
                        "--replay",
                        own,
                        "--model",
                        model.__file__,
                    ],
                    check=True,
                )
            said = subprocess.check_output(
                [ROOT / "verifier/target/release/verifier", "--toy", program, own / "proof", *shown], text=True
            )
            print(
                " ",
                said.splitlines()[-1],
                "scores in nats:",
                [round(int(g) / 2**gumbel.UNIT, 2) for g in re.findall(r"G (\d+)", said)],
                flush=True,
            )


def real_requests(made, tokens, public):
    """The texts that the converter saw, and as many that fill their slots."""
    new = long = torch.cat([tokens[:, :1], torch.randint(3, made.config.vocab_size, (CARDS, 960))], 1)
    cache = None
    while long.shape[1] <= 1024:
        out = made(new, past_key_values=cache, use_cache=True)
        cache, long = out.past_key_values, torch.cat([long, new := out.logits[:, -1:].argmax(-1)], 1)
    return "".join(json.dumps(x) + "\n" for x in requests_of(tokens, public) + requests_of(long, public, 961))


def real(names, worst, layers=6):
    out, public = ROOT / ("out/families-real" + "-worst" * worst), frame.listed("wide-5376")
    public |= {"layers": public["layers"][:layers], "shape": public["shape"] | {"shelves": 34}}
    for family in names:
        width, heads, key_heads, neurons, *more = REAL[family]
        made, tokens = made_up(
            family,
            hidden_size=width,
            num_attention_heads=heads,
            num_key_value_heads=key_heads,
            intermediate_size=neurons,
            num_hidden_layers=layers,
            layer_types=None,
            **dict(*more),
        )
        families.write(made, tokens, public, narrow := out / family / "narrow")
        own = widen.Widened(
            json.loads((narrow / "settings.json").read_text()),
            public["shape"],
            layers,
            CARDS,
            router=public["layers"][0]["router"],
        )
        tokens = worsen(narrow, own.small, tokens) if worst else tokens
        own.fill(public, narrow, out / family)
        (out / family / "requests").write_text(real_requests(made, tokens, public))
        F = wide.FramedWide(
            public, CARDS, 2, 1024, late=True, widest_rider=264, **SHORT | {"byte_price": 5000, "weight_rate_bits": 1}
        ).F
        F.finish(out / family / "proof.jsonl", setup=out / family / "setup.jsonl")


if __name__ == "__main__":
    names, worst = [word for word in sys.argv[1:] if not word.startswith("--")], "--worst" in sys.argv
    real(names or REAL, worst) if "--real" in sys.argv else main(names or FAMILIES, "--prove" in sys.argv, worst)
