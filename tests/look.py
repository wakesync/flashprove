# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What the look at a checkpoint takes and refuses, and that a conversion which broke off ends in the same files.

python3 tests/look.py DIR
"""

import json
import sys
from pathlib import Path

import families as T
from drawn import MAVERICK
import torch
from safetensors.torch import load_file, save_file
from functions.ints import convert, families, known, shapes, widen
from functions.menu import classes
from functions.menu.look import Misfit, check_kind, look
from statement import source
from transformers import AutoConfig

WIDE, out = classes.listed("round"), Path(sys.argv[1], "look")
NEMOTRON = source.words((T.ROOT / "examples/nemotron.model").read_text())
LLAMA = dict(
    model_type="llama",
    vocab_size=32000,
    hidden_size=4096,
    intermediate_size=14336,
    num_hidden_layers=32,
    num_attention_heads=32,
    num_key_value_heads=8,
)
EXPERTS = LLAMA | dict(intermediate_size=1024, num_experts_per_tok=2)
YARN = dict(
    rope_type="yarn", rope_theta=1e6, factor=16.0, original_max_position_embeddings=16384, llama_4_scaling_beta=0.1
)
CASES = [
    (LLAMA, "wide"),
    (dict(model_type="llama4", text_config=MAVERICK | {"model_type": "llama4_text"}), "ints"),
    (NEMOTRON | dict(model_type="nemotron_h"), "super"),
    (
        dict(
            model_type="mistral3",
            text_config=LLAMA | dict(model_type="ministral3", rope_parameters=YARN, head_dim=128, sliding_window=None),
        ),
        "wide",
    ),
    (LLAMA | {"num_hidden_layers": 64}, "64 layers"),
    (LLAMA | {"hidden_size": 8192}, "8224 channels"),
    (LLAMA | {"hidden_size": 6144, "head_dim": 128}, "no width for 6144"),
    (LLAMA | {"model_type": "gemma4_text"}, "no family gained"),
    (LLAMA | {"intermediate_size": 32768, "num_attention_heads": 64}, "activations"),
    (LLAMA | {"model_type": "gpt2"}, "the type gpt2"),
    (LLAMA | {"model_type": "olmo2"}, "norms on the outputs"),
    (NEMOTRON | dict(n_groups=4), "groups"),
    (NEMOTRON | dict(hidden_size=1536, n_groups=3, mamba_num_heads=24, hybrid_override_pattern="MEM*E", num_hidden_layers=5, moe_latent_size=512), "super"),
    (NEMOTRON | dict(hidden_size=2688), "width"),
    (NEMOTRON | dict(hybrid_override_pattern="MEMM*", num_hidden_layers=5), "layers of"),
    (NEMOTRON | dict(hybrid_override_pattern="M-", num_hidden_layers=2), "layers of"),
    (NEMOTRON | dict(moe_latent_size=None), "latent"),
    (NEMOTRON | dict(n_routed_experts=60), "60 experts"),
    (NEMOTRON | dict(layer_norm_epsilon=1e-7, norm_eps=1e-7), "eps"),
    (NEMOTRON | dict(model_type="nemotron_h", time_step_limit=[0, 1]), "time_step_limit"),
    (
        dict(model_type="llama4", text_config=MAVERICK | dict(model_type="llama4_text", no_rope_layers=[1] * 48)),
        "ints",
    ),
    (dict(model_type="llava", text_config=LLAMA), "wrap"),
    (NEMOTRON | dict(model_type="llama4", text_config=NEMOTRON), "wrap"),
    (NEMOTRON | dict(auto_map={"AutoModelForCausalLM": "modeling_nemotron_h.X"}, mamba_ssm_cache_dtype="float32", architectures=["NemotronHForCausalLM"]), "super"),
    (NEMOTRON | dict(auto_map={"AutoModelForCausalLM": "x.Y"}), "code of its own"),
    (NEMOTRON | dict(architectures=["NemotronHForSequenceClassification"]), "is read as"),
    *(
        (NEMOTRON | {key: x}, key)
        for key, x in dict(
            num_hidden_layers=10, time_step_min=0.5, mamba_conv_bias=False, mamba_n_groups=4, scoring_func="softmax", norm_type="layer_norm",
            position_embedding_type="rope", activation="swiglu", use_conv_bias=None, output_logit_softcapping=30,
        ).items()
    ),
    (LLAMA | {"architectures": ["LlamaForSequenceClassification"]}, "is read as"),
    (EXPERTS | dict(model_type="mixtral", num_local_experts=300), "300 experts"),
    (EXPERTS | dict(model_type="phimoe", router_jitter_noise=0.02), "router_jitter_noise"),
]
for word in (
    dict(attention_sinks=True),
    dict(sliding_window=512),
    dict(embedding_multiplier=12.0),
    dict(hidden_act="relu2"),
    dict(hidden_act="quick_gelu"),
    dict(max_position_embeddings=512),
    dict(quantization_config={"quant_method": "fp8"}),
    dict(rope_interleaved=True),
    dict(rope_theta=1e4, rope_parameters=dict(rope_theta=1e6)),
    dict(rope_scaling=dict(rope_type="linear", factor=2.0, odd=1)),
    dict(model_type="olmo", clip_qkv=8.0),
    dict(model_type="phi", qk_layernorm=True, hidden_act="gelu_new"),
    dict(model_type="cohere", use_qk_norm=True),
    dict(model_type="nemotron", hidden_act="silu"),
):
    CASES.append((LLAMA | word, [key for key in word if key != "model_type"][0]))


def said(folder, c=WIDE):
    try:
        return look(c, folder)[0]
    except Misfit as reason:
        return str(reason)


out.mkdir(parents=True)
for config, wanted in CASES:
    (out / "config.json").write_text(json.dumps(config))
    assert wanted in (found := said(out)), (config, found)
for (config, _), more, wanted in (
    (CASES[0], {}, "family wide"),
    (CASES[1], {}, "ints"),
    (CASES[1], {"attn_scale": 0.2}, "late queries"),
    (CASES[1], {"attn_temperature_tuning": False}, "ints"),
    (CASES[2], {}, "super"),
    (CASES[2], {"max_position_embeddings": 2**16}, "positions"),
):
    own = config.get("text_config", config) | {"max_position_embeddings": 2**17} | more
    (out / "config.json").write_text(json.dumps(own))
    assert wanted in (found := said(out, classes.listed("far"))), (own, found)
(out / "config.json").write_text(json.dumps(NEMOTRON | {"n_routed_experts": 256}))
assert "member of the spec" in (found := said(out, classes.listed("nemotron-public"))), found
(out / "config.json").write_text(json.dumps(LLAMA | {"rope_parameters": {"rope_type": "default", "rope_theta": 5e5}}))
assert known.config_of(out, 1024).rope_theta == 5e5
assert all(
    convert.turned(width) <= width - 32 and width >= hidden + 32
    for hidden in range(64, 8160, 32)
    for width in classes.widths(WIDE, hidden)
)

made, tokens = T.made_up("granitemoe", max_position_embeddings=1024)
del made.config.num_experts
made.save_pretrained(folder := out / "model")
assert said(folder) == "wide" and known.loaded(folder)(tokens).logits.allclose(made(tokens).logits, atol=1e-4)
(file := folder / "config.json").write_text(
    json.dumps(json.loads(told := file.read_text()) | {"tie_word_embeddings": True})
)
try:
    sys.exit(known.loaded(folder) and "A head was dropped.")
except Misfit:
    file.write_text(told)
weights, name = load_file(file := folder / "model.safetensors"), "model.layers.1.input_layernorm.weight"
for changed, wanted in (
    ({**weights, "model.layers.0.self_attn.sinks": torch.ones(6)}, "sinks"),
    ({x: w for x, w in weights.items() if x != name}, name),
    ({**weights, name: weights[name].to(torch.float8_e4m3fn)}, "F8"),
):
    file.unlink()  # The tensors still map it.
    save_file(changed, file)
    assert wanted in said(folder)
(other := out / "maverick").mkdir()
(other / "config.json").write_text(json.dumps(CASES[1][0]))
save_file({"language_model.model.norm.weight": torch.ones(5120)}, other / "model.safetensors")
assert "F32" in said(other)
(other / "model.safetensors").unlink()
for kind, more in (
    ("exact", dict(num_experts_per_tok=2)),
    ("exact", dict(use_qk_norm=None)),
    ("super", {}),
    ("exact", dict(auto_map={"AutoModelForCausalLM": "x.Y"})),
    ("twelve", dict(attention_chunk_size=64)),
    ("twelve", dict(output_logit_softcapping=30)),
    ("ten", dict(floor_scale=100)),
    ("ten", dict(num_hidden_layers=100, no_rope_layers=None)),
    ("ten", dict(num_hidden_layers=2, no_rope_layers=[1] * 4)),
    ("ten", dict(model_type="llama4_text", use_qk_norm=True)),
    ("ten", dict(model_type="llama4_text", hidden_size=6144)),
    ("twelve", dict(model_type="llama4_text", head_dim=64)),
):
    (other / "config.json").write_text(
        json.dumps(dict(model_type="llama4", text_config=CASES[1][0]["text_config"] | more))
    )
    try:
        sys.exit(check_kind(kind, other) or f"{kind} takes {more}")
    except Misfit:
        pass
for more, wanted in (dict(hidden_size=320), (512, 8)), (dict(num_attention_heads=60, num_key_value_heads=20), (5120, 32)), (dict(num_attention_heads=21, num_key_value_heads=3), (5120, 4)):
    assert ((own := shapes.public(CASES[1][0]["text_config"] | more))["width"], own["key_heads"]) == wanted, own
for kind, keys in source.READS.items():  # A missing word is refused, or read as the library does.
    full = kind != "nemotron_h" and AutoConfig.for_model(kind, num_attention_heads=64, max_position_embeddings=2**17).to_diff_dict() | {"use_qk_norm": False}
    for key in keys.split() * bool(full):
        try:
            own = source.text(few := {x: y for x, y in full.items() if x not in (key, "layer_types")})
        except Misfit:
            continue
        assert own == source.text(AutoConfig.for_model(**few).to_diff_dict()), (kind, key)
assert source.number(1234567.8901234) == "1234567.8901234"
short = file.read_bytes()[:-9]
file.unlink()
file.write_bytes(short)
assert "cut short" in said(folder)

convert.Rounder.GRID_BITS = 10
norms = {"outer": {"target": 38_912 << 39, "shift": 39, "eps": 0}, "inner": {"target": 43_008 << 37, "shift": 37}}
frame = {
    "shape": T.SHAPE,
    "unit": T.UNIT,
    "layers": [norms],
    "limits": widen.LIMITS | {"routed/score": widen.LIMITS["score"]},
}
files = lambda: {path: path.read_bytes() for path in out.glob("converted/**/*") if path.is_file()}
families.write(made, tokens, frame, out / "converted", T.RECIPE)
whole = files()
for name in "layer1.json", "layer2.json", "layer2/q", "settings.json":
    (out / "converted" / name).unlink()
families.write(made, tokens, frame, out / "converted", T.RECIPE, resume=True)
assert files() == whole
print("ok")
