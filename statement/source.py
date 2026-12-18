# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""From a checkpoint's config.json to its source text (numerics = real), and back.

    python3 -m statement.source CHECKPOINT
"""

import re
import sys
from pathlib import Path

from functions.ints.known import CURVES, IDLE, ONLY, SAID, Misfit, check_code, words_of
from statement import spec
from statement.models import is_open
from statement.values import kind, parts

SIZES = "vocab_size hidden_size max_position_embeddings num_hidden_layers num_attention_heads num_key_value_heads head_dim intermediate_size "
TURNS = SIZES + "rms_norm_eps hidden_act rope_theta rope_scaling "
SCALES = "embedding_multiplier residual_multiplier attention_multiplier logits_scaling "
# The words that each type reads, in the order in which a text is tried
READS = dict(
    llama4_text=TURNS
    + """attention_bias intermediate_size_mlp num_local_experts num_experts_per_tok moe_layers interleave_moe_layer_step no_rope_layers
    no_rope_layer_interval attention_chunk_size layer_types attn_temperature_tuning attn_scale floor_scale""",
    nemotron_h=SIZES
    + """layer_norm_epsilon norm_eps hybrid_override_pattern mamba_num_heads mamba_head_dim n_groups ssm_state_size conv_kernel n_routed_experts
    num_experts_per_tok moe_intermediate_size moe_shared_expert_intermediate_size moe_latent_size routed_scaling_factor norm_topk_prob expand""",
    llama=TURNS + "attention_bias mlp_bias",
    mistral=TURNS + "sliding_window",
    ministral=TURNS + "sliding_window layer_types",
    smollm3=TURNS + "attention_bias mlp_bias no_rope_layers no_rope_layer_interval use_sliding_window sliding_window layer_types",
    mixtral=TURNS + "sliding_window num_local_experts num_experts_per_tok",
    granite=TURNS + SCALES + "attention_bias mlp_bias",
    granitemoe=TURNS + SCALES + "attention_bias num_local_experts num_experts_per_tok",
    arcee=TURNS + "attention_bias mlp_bias",
    phi3=TURNS + "sliding_window original_max_position_embeddings",
)
MIXED = dict(mlp_hidden_act="relu2", mamba_hidden_act="silu", n_group=1, topk_group=1, n_shared_experts=1, use_conv_bias=True, sliding_window=None, time_step_min=0.001)
MIXED |= dict.fromkeys("attention_bias mamba_proj_bias mlp_bias use_bias".split(), False)
# What the library takes for missing words, where it differs among types
USUAL = dict(
    llama4_text=dict(head_dim=128, num_key_value_heads=8, num_local_experts=16, num_experts_per_tok=1),
    mixtral=dict(num_key_value_heads=8, num_local_experts=8, num_experts_per_tok=2),
    granitemoe=dict(num_local_experts=8, num_experts_per_tok=2),
    smollm3=dict(num_key_value_heads=4),
) | dict.fromkeys(("mistral", "ministral"), dict(num_key_value_heads=8, sliding_window=4096))
PLAIN = SAID | ONLY | dict(norm_type=None, position_embedding_type="rope")
FIXED = dict(nemotron_h=MIXED | dict(quantization_config=None), llama4_text=dict(use_qk_norm=False, mlp_bias=False, partial_rotary_factor=1, quantization_config=None))
ACTIVE = re.compile("mamba_.*|output_(?!router_logits|attentions|hidden_states).*|(?!bos|eos|pad|unk).*_token")  # These aren't idle by their names alone.
FREE = re.compile("model_type|architectures|dtype|transformers_version|tie_word_embeddings|router_jitter_noise|_name_or_path|toy")
FREE_MIXED = re.compile(
    r"time_step_(max|floor)|mamba_ssm_cache_dtype|rescale_prenorm_residual|mtp_.*|num_nextn_.*|chunk_size|use_mamba_kernels|moe_shared_expert_overlap|num_logits_to_keep|rope_theta|partial_rotary_factor|residual_in_fp32"
)
ACTS = {"silu": "silu", "erf": "gelu", "gelu": "gelu_tanh", "relu2": "relu2"}
LLAMA3 = dict(factor="factor", low_freq_factor="low_freq_factor", high_freq_factor="high_freq_factor", original_context="original_max_position_embeddings")
MASKS = dict(causal="full_attention", chunked="chunked_attention", window="sliding_attention")


def call(name, **fields):
    """True is a flag, and None or False is left out."""
    said = (key if x is True else f"{key} = {number(x)}" for key, x in fields.items() if x is not None and x is not False)
    return f"{name}({', '.join(said)})"


def number(x):
    return re.sub(r"e\+?(-?)0*", r"e\1", next(y for n in range(12, 18) if float(y := f"{x:.{n}g}") == x or n == 17)) if type(x) is float else x


def check(c):
    if (family := c["model_type"]) not in READS:
        raise Misfit(f"no source text is written for the type {family}, only for {', '.join(READS)}")
    fixed = {key: x if type(x) is list else [x] for key, x in FIXED.get(family, PLAIN).items()}
    check_code(c, re.sub("_text|_", "", family) + "ForCausalLM")
    for key in {"no_rope_layers", "layer_types", "hybrid_override_pattern"} & {*READS[family].split()}:
        if (x := c.get(key)) and len(x) != c.get("num_hidden_layers", len(x)):
            raise Misfit(f"{key} and num_hidden_layers disagree")
    normed = {"use_qk_norm": c.get("use_qk_norm") is not False} if family == "llama4_text" and "toy" not in c else {}  # by default in the library
    for key, x in (c | normed).items():
        if key in READS[family].split() or FREE.fullmatch(key) or family == "nemotron_h" and FREE_MIXED.fullmatch(key):
            continue
        if x not in fixed[key] + [None] * (not all(fixed[key])) if key in fixed else x is not None and (ACTIVE.fullmatch(key) or not IDLE.fullmatch(key)):
            raise Misfit(f"no source text has a word for {key} = {x} in the type {family}")


def mixed(c):
    mlp = lambda key: call("MLP", hidden=c[key], act="relu2")
    if c.get("norm_eps", eps := c["layer_norm_epsilon"]) != eps:
        raise Misfit("no source text has a word for a last norm with another eps")
    blocks = {
        "M": lambda: call("Mamba2", heads=c["mamba_num_heads"], head_dim=c["mamba_head_dim"], state=c["ssm_state_size"], conv=c["conv_kernel"], groups=c["n_groups"]),
        "*": lambda: call("Attention", heads=c["num_attention_heads"], kv_heads=c["num_key_value_heads"], head_dim=c["head_dim"], pos="none"),
        "-": lambda: mlp("intermediate_size"),
        "E": lambda: call(
            "MoE",
            experts=c["n_routed_experts"],
            top_k=c["num_experts_per_tok"],
            router="sigmoid",
            selection_bias=True,
            normalize=c["norm_topk_prob"] and "chosen",
            gain=float(c["routed_scaling_factor"]),
            latent=c.get("moe_latent_size"),
            expert=mlp("moe_intermediate_size"),
            shared=mlp("moe_shared_expert_intermediate_size"),
        ),
    }
    return dict(norm=call("RMSNorm", eps=eps)), [(blocks[x](),) for x in c["hybrid_override_pattern"]]


def rotary(c):
    """By layer, as transformers reads it."""
    n, every = c["num_hidden_layers"], c.get("no_rope_layer_interval", 4)
    some = "no_rope_layers" in READS.get(c["model_type"], "")
    return [bool(x) for x in c.get("no_rope_layers") or [(i + 1) % every for i in range(n)]] if some else [True] * n


def routed(c):
    if c["model_type"] != "llama4_text":
        return range(c["num_hidden_layers"] * bool(c.get("num_local_experts")))
    step = c.get("interleave_moe_layer_step", 1)
    return range(step - 1, c["num_hidden_layers"], step) if c.get("moe_layers") is None else [i for i in range(c["num_hidden_layers"]) if i in c["moe_layers"]]


def masks(c):
    """By layer its word and length. One that passes the context is causal."""
    four, window = c["model_type"] == "llama4_text", c.get("sliding_window")
    if c["model_type"] == "smollm3":
        window = c.get("use_sliding_window") and window
        usual = ["causal" if x else "window" for x in rotary(c)]
    else:
        usual = ["chunked" if x else "causal" for x in rotary(c)] if four else ["window"] * c["num_hidden_layers"]
    words, lengths = {x: key for key, x in MASKS.items()}, {"causal": None} | ({"chunked": c.get("attention_chunk_size", 8192)} if four else {"window": window})
    if odd := {*(own := [words.get(x, x) for x in c.get("layer_types") or usual])} - lengths.keys():
        raise Misfit(f"no source text has a word for layer_types with {odd.pop()} in the type {c['model_type']}")
    return [(x, lengths[x]) if (lengths[x] or 2**40) < c.get("max_position_embeddings", 2**40) else ("causal", None) for x in own]


def plain(c):
    family, heads, scaling = c["model_type"], c["num_attention_heads"], dict(c.get("rope_scaling") or {})
    head, four = c.get("head_dim") or c["hidden_size"] // heads, family == "llama4_text"
    form = {scaling.pop(key) for key in ("rope_type", "type") if key in scaling} - {"default"}
    if scaling.keys() != {*LLAMA3.values()} if form == {"llama3"} else form or scaling:
        raise Misfit(f"no source text has a word for rope_scaling = {c['rope_scaling']}")
    if family in ("granitemoe", "phi3") and head * heads != c["hidden_size"]:
        raise Misfit(f"the type {family} has no head_dim of its own")
    if not (act := ACTS.get(CURVES.get(c["hidden_act"]))) or (act == "relu2") != (family == "arcee"):
        raise Misfit(f"no source text has a word for hidden_act = {c['hidden_act']} in the type {family}")
    rope = call("RoPE", theta=float(c["rope_theta"]), scaling=call("llama3", **{key: scaling[x] for key, x in LLAMA3.items()}) if form else None)
    late = four and c.get("attn_temperature_tuning", True) and call("log_position", scale=c.get("attn_scale", 0.1), floor=c.get("floor_scale", 8192))
    scale = c.get("attention_multiplier", 1.0 if "granite" in family else None)
    mlp = lambda key: call("MLP", hidden=c[key], act=act, gated=act != "relu2", bias=c.get("mlp_bias"))
    how = dict(router="sigmoid", weight="on_input", shared=mlp("intermediate_size")) if four else dict(router="softmax", normalize="chosen")
    moe = call("MoE", experts=c.get("num_local_experts"), top_k=c.get("num_experts_per_tok"), expert=mlp("intermediate_size"), **how)
    layers = [
        (
            call(
                "Attention",
                heads=heads,
                kv_heads=c.get("num_key_value_heads") or heads,
                head_dim=head,
                pos=rope if turns else "none",
                mask=n and f"{mask}({n})",
                temperature=not turns and late or None,
                scale=scale if scale and abs(scale * head**0.5 - 1) > 1e-9 else None,
                bias=c.get("attention_bias"),
            ),
            moe if i in routed(c) else mlp("intermediate_size" + "_mlp" * four),
        )
        for i, (turns, (mask, n)) in enumerate(zip(rotary(c), masks(c), strict=True))
    ]
    scales = dict(residual_scale=float(c.get("residual_multiplier", 1)), logit_scale=float(f"{1 / c.get('logits_scaling', 1):.12g}"))  # The embedding's is in its weights.
    return dict(norm=call("RMSNorm", eps=c["rms_norm_eps"])) | {key: x for key, x in scales.items() if x != 1}, layers


def text(c, start=None):
    """Of these words of a config.json."""
    check(c := USUAL.get(c["model_type"], {}) | c)
    try:
        fields, layers = (mixed if c["model_type"] == "nemotron_h" else plain)(c)
        fields = dict(vocab=c["vocab_size"], d_model=c["hidden_size"], context=c["max_position_embeddings"], start_token=start) | fields
    except KeyError as key:
        raise Misfit(f"config.json lacks {key}, or no source text has a word for it")
    names = {x: f"b{i}" for i, x in enumerate(dict.fromkeys(x for layer in layers for x in layer), 1)}
    period = next(n for n in range(1, len(layers) + 1) if layers[:n] * (len(layers) // n) == layers)
    run = str([[*map(names.get, x)] for x in layers[:period]]).replace("'", "")
    fields |= {name: x for x, name in names.items()} | {"layers": f"{len(layers) // period} * {run}"}
    return spec.braced("model Source", [f"{key} = {number(x)}" for key, x in fields.items() if x is not None])


def value(x):
    """In plain Python. A constructor is a dict with its name under the key is."""
    if kind(x) == "node":
        return {"is": x[1]} | {key: value(y) for key, y in x[2]}
    return [*map(value, x[1])] if kind(x) == "list" else float(f"{x[1]}e{x[2]}") if kind(x) == "real" else None if x == "none" else x


def model(source):
    """Masks that pass the context are causal, and layers beside Mamba2 or latent experts are lone blocks."""
    own = spec.source(source)
    fields = own.families[0].fields
    if own.union or any(is_open(x) for x in parts(fields) if type(x) in (str, tuple)) or (m := value(fields))["numerics"] != "real":
        raise Misfit("a source is one model in numerics = real, without variables, choices and private")
    blocks = [x for layer in m["layers"] for x in layer]
    for x in blocks:
        x |= {"mask": "causal"} if type(x.get("mask")) is dict and x["mask"]["length"] >= m["context"] else {}
    return m | ({"layers": [[x] for x in blocks]} if any(x["is"] == "Mamba2" or x.get("latent") for x in blocks) else {})


def offered(m):
    """All words that some type would take from this model."""
    blocks, layers = [x for layer in m["layers"] for x in layer], m["layers"]
    first = lambda name, key=None: next((y for x in blocks if x["is"] == name and type(y := x.get(key, x)) is dict), {})
    a, moe, scan, rope, late, mask = *map(first, ("Attention", "MoE", "Mamba2")), *(first("Attention", x) for x in ("pos", "temperature", "mask"))
    expert = moe.get("expert") or first("MLP") or dict(hidden=128, act="silu", bias=False)
    turns, places = [int(bool(x[0].get("pos"))) for x in layers], [i for i, x in enumerate(layers) if x[-1]["is"] == "MoE"]
    kinds = [MASKS[mask["is"] if x[0].get("mask") == mask else "causal"] for x in layers]
    a, scale = dict(heads=1, kv_heads=1, head_dim=128, bias=False) | a, a.get("scale", "standard")
    named = lambda block, **keys: {key: block[x] for key, x in keys.items() if x in block}
    return dict(
        **named(m, vocab_size="vocab", hidden_size="d_model", max_position_embeddings="context", residual_multiplier="residual_scale"),
        **named(m["norm"], rms_norm_eps="eps", layer_norm_epsilon="eps", norm_eps="eps"),
        **named(a, num_attention_heads="heads", num_key_value_heads="kv_heads", head_dim="head_dim", attention_bias="bias"),
        **named(expert, intermediate_size="hidden", moe_intermediate_size="hidden", mlp_bias="bias"),
        **named(first("MLP") or expert, intermediate_size_mlp="hidden"),
        **named(dict(experts=1, top_k=1) | moe, num_local_experts="experts", n_routed_experts="experts", num_experts_per_tok="top_k"),
        **named(moe, moe_latent_size="latent", routed_scaling_factor="gain"),
        **named(moe.get("shared") or expert, moe_shared_expert_intermediate_size="hidden"),
        **named(scan, mamba_num_heads="heads", mamba_head_dim="head_dim", ssm_state_size="state", conv_kernel="conv", n_groups="groups"),
        **named(dict(scale=0.1, floor=max(8192, m["context"] + 1)) | late, attn_scale="scale", floor_scale="floor"),
        num_hidden_layers=len(layers),
        hidden_act=dict(gelu_tanh="gelu_pytorch_tanh").get(expert["act"], expert["act"]),
        rope_theta=rope.get("theta", 500000.0),
        rope_scaling=(x := rope.get("scaling")) and {"rope_type": "llama3"} | {y: x[key] for key, y in LLAMA3.items()},
        moe_layers=places,
        interleave_moe_layer_step=[*places, len(layers)][0] + 1,
        no_rope_layers=turns,
        attn_temperature_tuning=bool(late),
        attention_chunk_size=mask.get("length", max(8192, m["context"])),
        sliding_window=mask.get("length"),
        use_sliding_window=bool(mask),
        **{"layer_types": kinds} if mask and kinds != [MASKS["chunked" if x else "causal"] for x in turns] else {},
        embedding_multiplier=1.0,
        attention_multiplier=a["head_dim"] ** -0.5 if scale == "standard" else scale,
        logits_scaling=1 / m["logit_scale"],
        hybrid_override_pattern="".join(dict(Mamba2="M", Attention="*", MoE="E").get(x["is"], "-") for x in blocks),
        norm_topk_prob=bool(moe.get("normalize")),
        expand=2,
    )


def apart(x, y, at=""):
    """The places where they differ."""
    if type(x) is type(y) is dict and x["is"] == y["is"]:
        return [z for key in x if key != "start_token" for z in apart(x[key], y[key], f"{at}.{key}")]
    if type(x) is type(y) is list and len(x) == len(y):
        return [z for i, pair in enumerate(zip(x, y)) for z in apart(*pair, f"{at}[{i}]")]
    return [] if x == y else [at[1:]]


def words(source, family=None):
    """Those of the first type that has this text."""
    every, missed = offered(m := model(source)), []
    for own in [family] if family else READS:
        c = {"model_type": own} | {key: every[key] for key in READS[own].split() if key in every} | {"tie_word_embeddings": False}
        c |= {"use_qk_norm": False} if own == "llama4_text" else {}
        if own == "nemotron_h":
            c |= MIXED | {"intermediate_size": every["intermediate_size_mlp"], "num_hidden_layers": len(c["hybrid_override_pattern"])}
        try:
            if not (odd := apart(m, model(text(c)))):
                return c
            missed.append((-odd[0].count("."), len(odd), f"the type {own} has another {odd[0]}"))
        except Misfit as reason:
            missed.append((0, 2**40, str(reason)))
    raise Misfit(f"no type of checkpoint has this model: {min(missed)[-1]}")


def of(checkpoint, **other):
    """The start token is the chat form's first."""
    from run.text import formed

    c, told = words_of(checkpoint), Path(checkpoint, "tokenizer.json").exists()
    start = formed(Path(checkpoint), None, None, "No", 0)[1]["own_start"] if told else c.get("bos_token_id")
    return text(c | other, start)


if __name__ == "__main__":
    try:
        print(of(sys.argv[1]) if sys.argv[1:] else __doc__, end="")
    except Misfit as reason:
        sys.exit(f"It doesn't fit: {reason}")
