# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""A source text gets made-up weights, which give the text again, and whose converted form has logits near those in floats.

python3 tests/drawn.py FOLDER [SCHEME ...]
"""

import json
import subprocess
import sys
from importlib import import_module
from pathlib import Path

import own  # ahead of torch
import numpy as np
import torch

from functions.exact.frame import pieces
from functions.exact.model import floats
from functions.ints import cells
from functions.ints.known import Misfit, loaded, words_of
from functions.menu import classes, look, score
from functions.menu.member import family_in, join
from functions.super.released import Released
from functions.super.rules import SUPER
from plan.check import Trace, read
from run import made_up, member, text
from statement import fitted, members, schemes, source, sources, spec, specified
from statement.values import SCHEMES
from statement.weights import HYBRID

HEAD = """model M { vocab = 20000 d_model = %d context = 8192 norm = RMSNorm(eps = 1e-5) %s }"""
HEADS = "Attention(heads = %d, kv_heads = %d, head_dim = %d, pos = %s)"
LLAMA = f"""half = MLP(hidden = 256, act = silu, gated) mlp = MLP(hidden = 384, act = silu, gated)
    moe = MoE(experts = 32, top_k = 1, router = sigmoid, weight = on_input, expert = half, shared = half)
    layers = [[{HEADS % (8, 4, 128, "none")}, moe]] + 2 * [[{HEADS % (8, 4, 128, "RoPE(theta = 20000)")}, mlp]]"""
MIXED = f"""m = Mamba2(heads = 12, head_dim = 64, state = 128, conv = 4, groups = 3) square = MLP(hidden = 256, act = relu2)
    e = MoE(experts = 8, top_k = 3, router = sigmoid, selection_bias, normalize = chosen, gain = 2.5, latent = 1024, expert = square, shared = square)
    layers = [m, {HEADS % (4, 1, 128, "none")}, e, m, e]"""
OTHER = f"""residual_scale = 0.5 logit_scale = 0.25 layers = 2 * [[{HEADS % (25, 5, 96, "RoPE(theta = 1e4), scale = 0.1")},
    MoE(experts = 7, top_k = 3, router = softmax, normalize = chosen, expert = MLP(hidden = 256, act = silu, gated))]]"""
same = lambda x, y: not source.apart(source.model(x), source.model(y))
MAVERICK = dict(
    hidden_size=5120,
    num_hidden_layers=48,
    num_attention_heads=40,
    num_key_value_heads=8,
    head_dim=128,
    intermediate_size=8192,
    intermediate_size_mlp=16384,
    num_local_experts=128,
    num_experts_per_tok=1,
    interleave_moe_layer_step=2,
    vocab_size=202048,
    use_qk_norm=False,
    rope_scaling=None,
    hidden_act="silu",
    rope_theta=500000,
    rms_norm_eps=1e-5,
)


def drawn(folder, width, layers):
    """Two rows of tokens, and their logits."""
    made_up.write(written := HEAD % (width, layers), folder)
    assert same(written, source.of(folder))
    text.make(folder, folder / "text", None)
    asked, _ = member.asked(text.Chat(folder / "text"), 23)
    tokens = torch.tensor([asked + [99] * (64 - len(asked)), [asked[0], *range(500, 563)]])
    if words_of(folder)["model_type"] == "nemotron_h":
        logits = (own := Released(folder, "cpu")).norm(own.stream(own.embedding()[tokens])) @ own.head().T
    else:
        logits = loaded(folder).float()(tokens).logits
    assert logits[0, len(asked) - 2].argmax() == asked[-1] and len(logits[1].argmax(1).unique()) > 40
    return tokens, logits


def bf16(folder):
    sizes = dict(layers=3, width=512, heads=8, sources=5, neurons=256, experts=34, pool=16, latent=1024, chosen=4, picked=256, shared=384, scan_heads=16, groups=4)
    for name, layers in [("exact", LLAMA), ("hybrid", MIXED)][: 1 + Path("functions/hybrid").exists()]:
        frame, model, rules = (import_module(f"functions.{name}.{x}") for x in ("frame", "model", "rules"))
        c = rules.TOY | sizes | dict(cards=2, slots=1, positions=64, ends=None, everywhere=True)
        tokens, true = drawn(own := folder / name, 384, layers)
        look.check_kind(name, own)
        (filler := frame.Filler(c, own, own / "filled")).fill()
        F, held = getattr(rules, name.title())(c, plan=False).run(), {}

        def buffer(x):
            b = F.arrays({"": x})[""].buffer
            return held.setdefault(b, np.zeros((2 if b.each else 1, b.n), {"int": np.uint16 if b.bf16 else int, "raw": np.uint8}.get(b.kind, np.uint32)))

        filler.write("input128/x", pieces(np.pad(filler.read("model.embed_tokens.weight")[tokens.flatten()].float(), [(0, 0), (0, 128)])))
        for line in (x for x in F.program.lines if x.fields.get("name") == "fetch"):
            held[line.writes[0]] = read(filler.folder, line.fields["args"]["file"], filler.padding).view(np.uint16).reshape(-1, line.writes[0].n)
        buffer(F.calls[0][2]["in"]).flat = read(filler.folder, "input128/x", {}).view(np.uint16)
        for call, args, reads, writes in (x for x in F.calls if x[0] not in ("exact_lay", "exact_squares")):
            model.call(call, args, bufs := {role: buffer(x) for role, x in (reads | writes).items()}, F.program.header["config"])
            if call == f"{name}_add":
                last = bufs["out"]
        x = torch.tensor(floats(last, 64, 512)[..., :384]).float()
        yield true, x * (x.square().mean(-1, True) + 1e-5).rsqrt() @ filler.read("lm_head.weight").float().T


def converted(folder, *model):
    subprocess.run([sys.executable, "run/convert.py", "for", folder, out := folder / "converted", *model], check=True, stdout=subprocess.DEVNULL)
    return out


def framed(folder, width, layers):
    """In the class that the source's public sizes give."""
    tokens, true = drawn(folder, width, layers)
    s, _ = sources.lowered(spec.source(HEAD % (width, layers)), folder.name, context=1024)
    (path := folder / "class.model").write_text(spec.canonical(s))
    if family_in(out := converted(folder, path)) == "ints":
        cells.main(out, out := folder / "cells", "bent")
    join(c := classes.listed(path), out, out := folder / "filled")
    for name in "sizes", "numbers":
        schemes.check(own := specified.load(out / "spec" / name / "model", member=True), True, lenient=True)
        assert (found := members.fits(own, s))[0], found
    c, own = c | dict(cards=2, positions=64), json.loads((out / "model.json").read_text())
    return tokens, true, score.head_of(c, own, out, [])(torch.stack(score.head_inputs(c, own, out, tokens.tolist())))


def int_transformer(folder):
    from functions.ints import model, rules

    tokens, true, ours = framed(folder, 2048, LLAMA)
    yield true, ours
    (folder / "converted").rename(folder / "twelve")
    settings = fitted.settings(specified.load((out := converted(folder)) / "spec/model"))
    F = rules.Llama(settings, 2, 1, 64, turns=rules.TURNS, toy=True, plan=False).F
    asked = [{"seed": "00" * 32, "temperature": 0, "prompt": x, "reply": [0]} for x in tokens.tolist()]
    (trace := Trace(F, {})).run(model.call, out, F.program.header["config"] | {"request_lines": asked})
    X = trace.leaf([a for a in F.stores if a.name.endswith("stream/features")][-1]).reshape(128, -1).astype(float)
    lines = trace.leaf(next(w for w in F.commitments if w.name == "head")["lines"]).reshape(-1, X.shape[1])[: true.shape[-1]]
    yield true, torch.tensor(X @ lines.T / 2 ** settings["unit"])


def int_hybrid(folder):
    yield framed(folder, 1536, MIXED)[1:]


def int_general(folder):
    yield framed(folder, 2400, OTHER)[1:]


if __name__ == "__main__":
    torch.set_grad_enabled(False)
    releases = dict(maverick=MAVERICK | dict(model_type="llama4_text", max_position_embeddings=2**20))
    releases["nemotron"] = {name: (SUPER | dict(gain=5, epsilon=1e-5))[key] for key, name in HYBRID.items()} | dict(
        model_type="nemotron_h", max_position_embeddings=2**18, vocab_size=2**17, head_dim=128, mamba_head_dim=64, ssm_state_size=128, conv_kernel=4, norm_topk_prob=True
    )
    for name, words in releases.items():
        assert same(written := Path(f"examples/{name}.model").read_text(), source.text(words)) and words.items() <= source.words(written).items()
    for old, new in ("none)", "none, qk_norm = RMSNorm(eps = 1))"), ("top_k = 1", "top_k = 1, gain = 2"), ("shared = half", "shared = mlp"):
        try:
            sys.exit(source.words(HEAD % (384, LLAMA.replace(old, new))) and f"{new} was dropped")
        except Misfit as why:
            assert new.split()[-3] in str(why) or "qk_norm" in str(why), why
    (odd := Path(sys.argv[1], "odd")).mkdir(parents=True, exist_ok=True)
    (odd / "config.json").write_text(json.dumps(releases["maverick"] | dict(sinks=1)))
    assert "sinks" in member.outside(odd, "examples/bf16.model")
    for scheme in sys.argv[2:] or SCHEMES:
        for true, ours in globals()[scheme](Path(sys.argv[1], scheme).resolve()):
            true, ours = (x.view_as(true) - x.view_as(true).mean(-1, True) for x in (true, ours))
            off = ((ours - true).norm(dim=-1) / true.norm(dim=-1)).median()
            print(f"{scheme}: the logits are off by {off:.2%}", flush=True)
            assert off < 0.05
    print("ok")
