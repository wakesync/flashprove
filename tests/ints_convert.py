# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""Converts made-up models of the type llama4_text: the settings keep all bounds, and the logits are close.

python3 tests/ints_convert.py [SHAPE ...] [prove]

With KEEP=out/NAME the files stay there, for a further call on one shape.
"""

import json
import os
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
sys.path[0] = str(ROOT)
from functions.ints import cells, convert, model, schema
from functions.ints.known import Misfit
from functions.ints.ranges import Ranges
from functions.ints.rules import TURNS, Llama
from functions.menu import classes, look, member, model as menu
from functions.menu.rules import Menu
from plan.check import Trace
from run import convert as run
from statement import fitted
from statement.values import Error
import numpy as np
import torch
from safetensors.torch import load_file, save_file
from transformers import Llama4ForCausalLM, Llama4TextConfig

WIDTH, HEADS, KEY_HEADS, NEURONS, EXPERTS, LAYERS, WORDS = 640, 4, 2, 512, 8, 4, 1248
USUAL = dict(
    hidden_size=640, num_attention_heads=4, num_key_value_heads=2, intermediate_size=256, intermediate_size_mlp=512, num_local_experts=8,
    num_hidden_layers=4, vocab_size=1248, interleave_moe_layer_step=2, use_qk_norm=False, bos_token_id=5, eos_token_id=7,
)
# Words of config.json, and factors on weights.
SHAPES = {
    "usual": ({}, {}),
    "dense": (dict(hidden_size=192, num_attention_heads=1, num_key_value_heads=1, intermediate_size_mlp=128, moe_layers=[], no_rope_layers=[1, 1],
                   num_hidden_layers=2, vocab_size=1000, rope_theta=1e4, rms_norm_eps=1e-6, layer_types=["full_attention"] * 2, tie_word_embeddings=True), {}),
    "odd": (dict(hidden_size=1500, num_attention_heads=9, num_key_value_heads=3, intermediate_size=200, num_local_experts=5, moe_layers=[0, 1, 2],
                 no_rope_layers=[0, 0, 1], num_hidden_layers=3, attn_temperature_tuning=False), {}),
    "deep": (dict(hidden_size=256, num_attention_heads=2, intermediate_size=128, intermediate_size_mlp=128, num_hidden_layers=13, moe_layers=[4, 12]), {}),
    "loud": (dict(hidden_size=2048, num_hidden_layers=2, no_rope_layers=[1, 0]), dict(embed=300, down=3000, q_proj=4, k_proj=4)),
    "heads": (dict(hidden_size=512, num_attention_heads=20, num_key_value_heads=1, num_hidden_layers=2, max_position_embeddings=8192), dict(lm_head=0.2, embed=0.2)),
}
PADDED = "dense", "odd"  # to the width that suits a class. Narrower members often clamp.
POSITIONS = 64


def write_model(folder):
    tensors = {}

    def matrix(name, *dims):
        tensors[name] = torch.randn(dims) * (0.3 * torch.randn(*dims[:-1], 1)).exp() / dims[-1] ** 0.5

    matrix("lm_head.weight", WORDS, WIDTH)
    matrix("model.embed_tokens.weight", WORDS, WIDTH)
    tensors["model.norm.weight"] = torch.ones(WIDTH)
    for i in range(LAYERS):
        layer, neurons = f"model.layers.{i}.", NEURONS * (2 - i % 2)
        for norm in "input", "post_attention":
            tensors[f"{layer}{norm}_layernorm.weight"] = 0.2 + torch.rand(WIDTH) / 2
        for x, dims in dict(
            q=(128 * HEADS, WIDTH), k=(128 * KEY_HEADS, WIDTH), v=(128 * KEY_HEADS, WIDTH), o=(WIDTH, 128 * HEADS)
        ).items():
            matrix(f"{layer}self_attn.{x}_proj.weight", *dims)
        for x, dims in dict(gate=(neurons, WIDTH), up=(neurons, WIDTH), down=(WIDTH, neurons)).items():
            matrix(f"{layer}feed_forward.{'shared_expert.' * (i % 2)}{x}_proj.weight", *dims)
        if i % 2:
            matrix(f"{layer}feed_forward.router.weight", EXPERTS, WIDTH)
            matrix(f"{layer}feed_forward.experts.gate_up_proj", EXPERTS, WIDTH, 2 * NEURONS)
            matrix(f"{layer}feed_forward.experts.down_proj", EXPERTS, NEURONS, WIDTH)

    header, data = {}, bytearray()
    for name, x in tensors.items():
        header["language_model." + name] = {
            "dtype": "BF16",
            "shape": x.shape,
            "data_offsets": [len(data), len(data) + 2 * x.numel()],
        }
        data += x.bfloat16().view(torch.uint8).numpy().tobytes()
    folder.mkdir(parents=True, exist_ok=True)
    text = json.dumps(header).encode()
    (folder / "model.safetensors").write_bytes(len(text).to_bytes(8, "little") + text + data)
    (folder / "model.safetensors.index.json").write_text(
        json.dumps({"weight_map": dict.fromkeys(header, "model.safetensors")})
    )
    (folder / "config.json").write_text(
        json.dumps(
            {
                "model_type": "llama4",
                "text_config": dict(
                    model_type="llama4_text",
                    use_qk_norm=False,
                    hidden_size=WIDTH,
                    head_dim=128,
                    num_attention_heads=HEADS,
                    num_key_value_heads=KEY_HEADS,
                    intermediate_size=NEURONS,
                    intermediate_size_mlp=2 * NEURONS,
                    num_local_experts=EXPERTS,
                    interleave_moe_layer_step=2,
                    num_hidden_layers=LAYERS,
                    vocab_size=WORDS,
                    rms_norm_eps=1e-5,
                    rope_theta=500_000,
                    bos_token_id=0,
                ),
            }
        )
    )


def made_up(words, louder, folder):
    made = Llama4ForCausalLM(Llama4TextConfig(**USUAL | words)).requires_grad_(False).eval()
    for name, w in made.named_parameters():
        x = torch.randn(w.shape) * (0.3 * torch.randn(*w.shape[:-1], 1)).exp() / w.shape[1 % w.dim()] ** 0.5
        w.copy_(0.5 + torch.rand(w.shape) / 2 if "norm" in name else x * next((n for key, n in louder.items() if key in name), 1))
    made.bfloat16()
    folder.exists() or made.save_pretrained(folder)
    made.model.rotary_emb.__init__(made.config)
    return made.float()


def off(F, call, folder, settings, tokens, start, wanted, config={}):
    """Between the logits, once all rules hold."""
    requests = [{"seed": "00" * 32, "temperature": 0, "prompt": [start, *x[1:16]], "reply": x[16:]} for x in tokens.tolist()]
    (folder / "requests").write_text("".join(json.dumps(x) + "\n" for x in requests))
    (trace := Trace(F, {})).run(call, folder, F.program.header["config"] | config | {"request_lines": requests})
    assert not (faults := list(trace.faults())), "\n".join(faults)
    X = trace.leaf([a for a in F.stores if a.name.endswith(("head/input", "stream/features")[not config])][-1]).reshape(len(wanted), -1)
    lines = trace.leaf(next(w for w in F.commitments if w.name == "head")["lines"]).reshape(-1, X.shape[1])[: wanted.shape[1]]
    logits = X.astype(float) @ lines.T.astype(float) / 2 ** settings["unit"]
    return np.median(np.linalg.norm(logits - wanted, axis=1) / np.linalg.norm(wanted, axis=1))


def prove(F, weights, out, asked):
    out.mkdir()
    F.finish(out / "proof.jsonl", setup=out / "setup.jsonl")
    public = ["--keep", out, *["--receipts", out / "receipts"] * asked]
    options = [*public, "--test-keys", "--weights", weights, "--requests", weights / "requests"]
    for words in (
        ["tests/commit.py", out / "setup.jsonl", out / "proof", *options],
        ["cpu/prove", out / "proof.jsonl", out / "proof", *options, "--replay", out, "--model", model.__file__],
        ["verifier/target/release/verifier", "--toy", out / "proof.jsonl", out / "proof", *public],
    ):
        subprocess.run(words, check=True, cwd=ROOT)


def tried(name, out, proved):
    words, louder = SHAPES[name]
    made, tokens = made_up(words, louder, out / "model"), torch.randint(1000, (2, POSITIONS + 1))
    tokens[:, 0] = 5
    wanted = made(tokens[:, :-1]).logits.flatten(0, 1).numpy()
    for kind, *more in ["ten"], ["twelve", *["round"] * (name in PADDED)]:
        subprocess.run([sys.executable, ROOT / "run/convert.py", kind, out / "model", out / kind, *more], check=True, stdout=subprocess.DEVNULL)
    schema.check(settings := json.loads((out / "ten/settings.json").read_text()), True)
    assert run.chosen(out / "model", out / "for", out / "ten/spec/model")[0] == "ten"
    plan = lambda kind=Llama, **more: kind(settings, 2, 1, POSITIONS, turns=TURNS, toy=True, **more).F
    found = [off(plan(plan=False), model.call, out / "ten", settings, tokens, 5, wanted)]
    for kind in (Ranges, Llama) * proved:
        prove(plan(kind, widest_rider=264), out / "ten", out / kind.__name__, kind is Llama)

    (out / "cells").exists() or cells.main(out / "twelve", out / "cells", "bent")
    small = dict(ends=dict(vocabulary=2048, lines=2048, start=2047), safeguard=None)
    for long in ("far", "rooms")[json.loads((out / "ten/reach.json").read_text())["far"] is None or name in ("odd",)], "round":
        c = {key: x for key, x in classes.listed(long).items() if key != "pattern"} | small
        member.check_limits(member.Held(c, own := member.fill(c, "ints", out / "cells", out / long), out / long).measured)
    c |= dict(cards=2, slots=1, positions=POSITIONS, packed=False, layers=len(settings["layers"]), at_once=1, fewer=0)
    private = json.loads((out / long / "private.json").read_text())["config"]
    found.append(off(Menu(c, own, True, trial=True, plan=False).F, menu.call, out / long, own["settings"], tokens, 2047, wanted, private))
    print(f"{name}: the logits are off by {found[0]:.2%} in ten and {found[1]:.2%} in twelve", flush=True)
    assert max(found[: 1 + (own["settings"]["shape"]["width"] >= 4096)]) < 0.03


def refused(why, call, *words):
    try:
        sys.exit(f"{call(*words)} was taken")
    except (Misfit, Error) as reason:
        assert why in str(reason), reason


def misfits(out):
    """Of the shape usual."""
    weights, words = load_file(out / "model/model.safetensors"), json.loads((out / "model/config.json").read_text())
    fewer = dict(num_hidden_layers=2, no_rope_layers=None, layer_types=None, moe_layers=None)
    for i, (more, given) in enumerate([(fewer, {}), ({}, {"model.layers.0.self_attn.q_norm.weight": torch.ones(128).bfloat16()}), ({"tie_word_embeddings": True}, {})]):
        (own := out / f"odd{i}").mkdir(exist_ok=True)
        (own / "config.json").write_text(json.dumps(words | more))
        save_file(weights | given, own / "model.safetensors")
        refused("config.json", convert.Release, own)
        i > 1 or [refused("disagree", look.check_kind, kind, own) for kind in ("ten", "twelve", "exact")]
    refused("d_model", run.chosen, out / "model", out / "for", ROOT / "examples/toy.model")
    before, reach = run.summed(out / "twelve"), json.loads(told := (path := out / "twelve/reach.json").read_text())
    path.write_text(json.dumps(reach | dict(warm=False)))
    assert run.summed(out / "twelve") != before
    path.write_text(json.dumps(reach | dict(context=64)))
    refused("past 64", member.join, classes.listed("round"), out / "cells", out / "short", "fill")
    refused("past 64", fitted.written, out / "twelve", 1024)
    path.write_text(told)
    own = convert.sized(out / "model", convert.RECIPES["ten"], out / "ten/moments", None)
    refused("larger eps", own.check_eps, {"eps": 2**20}, 2**-10, 0)


if __name__ == "__main__":
    torch.manual_seed(0)
    for name in [x for x in sys.argv[1:] if x in SHAPES] or SHAPES:
        with TemporaryDirectory() as out:
            tried(name, Path(os.environ.get("KEEP", out), name), "prove" in sys.argv)
            name == "usual" and misfits(Path(os.environ.get("KEEP", out), name))
    convert.Input.straight = True
    for name, rms in ("TWO", 91), ("THREE", 59):  # Long lines are rounded again, until they keep the bars on strays.
        x = convert.Input(convert.CODES[name], rms, 5, 1024, 1_030_000)
        w, unit = torch.randn(64, 1024), torch.full([64], 32 / x.steps / 1.25)
        assert x.over(x.rounder(convert.turn(w) / (x.rms * unit[0]), 2 * x.cap, x.feedback), 1).any()
        assert not x.over(x.lines(w, unit, 2**0.5), 1).any()
    print("The settings keep all bounds.")
