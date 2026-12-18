# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
"""What families.py reads of a checkpoint. Other words of the model's own part are refused, since the library or the converter would drop it unnoticed.
"""

import json
import re
from importlib.util import find_spec
from pathlib import Path

from own import loads

LIBRARY = "4.57"  # of transformers, whose classes these lists were read from
TYPES = """arcee cohere cohere2 exaone4 gemma gemma3_text granite granitemoe granitemoehybrid helium llama llama4_text ministral mistral mixtral
nemotron olmo olmo2 olmo3 olmoe phi phi3 phimoe smollm3 stablelm starcoder2""".split()
ALIAS = {"ministral3": "mistral"}  # the same steps, within the positions that are proved
WRAPPERS = dict(gemma4="gemma4", llama4="llama4", mistral3=("mistral", "ministral"))  # On texts they are their language model.
READ = """vocab_size hidden_size intermediate_size intermediate_size_mlp shared_intermediate_size num_hidden_layers num_attention_heads num_key_value_heads head_dim
rms_norm_eps layer_norm_eps norm_eps norm_epsilon rope_theta rope_local_base_freq partial_rotary_factor no_rope_layers no_rope_layer_interval tie_word_embeddings
attention_bias mlp_bias use_bias use_qkv_bias lm_head_bias use_parallel_residual sliding_window use_sliding_window sliding_window_pattern _sliding_window_pattern
embedding_multiplier logits_scaling residual_multiplier attention_multiplier logit_scale query_pre_attn_scalar num_local_experts num_experts num_experts_per_tok
norm_topk_prob moe_layers interleave_moe_layer_step rope_scaling layer_types hidden_act hidden_activation model_type architectures""".split()
IDLE = re.compile(
    r""".*(dropout|dropout_prob|pdrop|_token_id|_token|loss_coef)|mamba_.*|torch_dtype|use_cache|initializer_range|pretraining_tp|output_.*|auto_map|model_max_length
                      |input_jitter_noise|attn_temperature_tuning|attn_scale|is_llama_config|transformers\.js_config|.*softmax_in_fp32|cache_implementation|for_llm_compressor|nemo_version|drawn|_attn_implementation_autoset""",
    re.X,
)
LONG = (
    "max_position_embeddings original_max_position_embeddings attention_chunk_size floor_scale".split()
)  # These act only from so many positions on.
# The values that change nothing, or that say what the class does anyway.
ONLY = dict(
    clip_qkv=[None],
    qk_layernorm=[False],
    final_logit_softcapping=[None],
    attn_logit_softcapping=[None],
    use_bidirectional_attention=[None, False],
    position_embedding_type=["rope", "rope_gptj"],
    is_encoder_decoder=[False],
    add_cross_attention=[False],
    pruned_heads=[{}],
    quantization_config=[None],
)
SAID = dict(
    attention_bias=False,
    mlp_bias=False,
    lm_head_bias=False,
    activation=["swiglu", "silu"],
    rope_interleaved=False,
    scoring_func="softmax",
    full_attn_mod=1,
    interpolate_factor=1,
    normalization_function="rmsnorm",
    mlp_type="default",
    norm_type="layer_norm",
    scale_attn_weights=True,
    parallel_attn=False,
    use_sliding_window=False,
    num_experts_per_tok=1,
    partial_rotary_factor=1,
    rotary_pct=1,
    use_qk_norm=False,
    rope_traditional=False,
)
OWN = {
    "olmoe": dict(attention_bias=[False]),
    "cohere": dict(use_qk_norm=[False]),
    "llama4_text": dict(use_qk_norm=[True, False], num_experts_per_tok=[1]),
    "phimoe": dict(router_jitter_noise=[0.01], num_experts_per_tok=[2]),
    "granitemoehybrid": dict(position_embedding_type=["rope", "nope", None], num_local_experts=[0]),
}
SAID_BY = {
    "cohere": dict(
        use_parallel_block=True,
        use_gated_activation=True,
        use_embedding_sharing=True,
        use_parallel_embedding=False,
        position_embedding_type="rope_gptj",
    ),
    "starcoder2": dict(activation_function="gelu", layer_norm_epsilon=1e-5),
}
SAID_BY["cohere2"] = SAID_BY["cohere"] | dict(layer_switch=4, order_of_interleaved_layers="local_attn_first")
CURVES = {
    "silu": "silu",
    "swish": "silu",
    "gelu": "erf",
    "gelu_new": "gelu",
    "gelu_pytorch_tanh": "gelu",
    "gelu_fast": "gelu",
    "relu2": "relu2",
}
SQUARED = "arcee", "nemotron"  # Their neurons have no gate but the curve relu2, which no other type has.
ROPES = "default linear yarn llama3 longrope dynamic su".split()
NORMS = "(input|post_attention|pre_feedforward|post_feedforward)_layernorm"
LINES = "(gate_proj|up_proj|down_proj|gate_up_proj|fc1|fc2|c_fc|c_proj|w1|w2|w3|input_linear|output_linear)"
PARTS = re.compile(
    rf"""model\.layers\.\d+\.({NORMS}\.(weight|bias)|self_attn\.(([qkvo]_proj|qkv_proj|dense)\.(weight|bias)|[qk]_norm\.weight)
                        |(mlp|feed_forward|block_sparse_moe|shared_mlp)\.((shared_expert\.|experts\.\d+\.)?{LINES}\.(weight|bias)|experts\.{LINES}|(router|gate|router\.layer)\.weight))
                        |model\.embed_tokens\.weight|model\.(norm|final_layernorm)\.(weight|bias)|lm_head\.(weight|bias)""",
    re.X,
)
NAMES = {r"^language_model\.(?=model|lm_head)": "", r"^model\.language_model\.": "model."}
ASIDE = re.compile(r"(model\.)?(vision_tower|vision_model|multi_modal_projector|mtp)\..*|.*rotary_emb\.inv_freq")


class Misfit(ValueError):
    pass


def words_of(checkpoint):
    """Those of the language model, in the library's form."""
    if not (path := Path(checkpoint, "config.json")).is_file():
        raise Misfit(f"{path} is missing")
    outer = loads(path.read_text())
    words = {key: outer[key] for key in ("tie_word_embeddings", "quantization_config") if key in outer} | outer.get(
        "text_config", outer
    )
    words.setdefault("model_type", outer.get("model_type"))
    if "text_config" in outer:
        if outer.get("model_type") not in WRAPPERS:
            raise Misfit(
                f"of the types that wrap a language model only {', '.join(WRAPPERS)} are read, and this is {outer.get('model_type')}"
            )
        if outer.get("auto_map") or not words["model_type"].startswith(WRAPPERS[outer["model_type"]]):
            raise Misfit(f"the type {outer['model_type']} is read without code of its own, and doesn't wrap {words['model_type']}")
        words.pop("architectures", None)
    if Path(checkpoint, "adapter_config.json").exists():
        raise Misfit("adapters aren't read: merge them into the weights")
    if rope := dict(words.pop("rope_parameters", None) or {}):  # as later versions of the library write it
        newer = {key: rope.pop(key) for key in ("rope_theta", "partial_rotary_factor") if key in rope}
        newer["rope_scaling"] = rope if {*map(str, rope.values())} - {"default"} else None
        if words.get("rope_scaling") in ({"rope_type": "default"}, {"type": "default"}):
            words["rope_scaling"] = None
        if odd := [key for key, x in newer.items() if words.get(key, x) != x]:
            raise Misfit(f"rope_parameters and {odd[0]} disagree")
        words |= newer
    if words["model_type"] == "mistral" and words.get("layer_types"):
        words |= {"model_type": "ministral", "architectures": None}
    return words | {"model_type": ALIAS.get(words["model_type"], words["model_type"])}


def check_code(words, name):
    kind = words["model_type"]
    if (named := words.get("architectures")) and [x.lower() for x in named] != [name.lower()]:
        raise Misfit(f"config.json names {', '.join(named)}, and the type {kind} is read as {name}")
    if (code := (words.get("auto_map") or {}).get("AutoModelForCausalLM")) and f"modeling_{kind}." not in code:
        raise Misfit(f"the model has code of its own ({code}), which may differ from the type {kind}")


def config_of(checkpoint, positions):
    """The library's config, if the converter reads all that it says."""
    if not find_spec("transformers"):
        raise SystemExit("MISSING: the Python package transformers")
    import transformers
    from transformers.models.auto.modeling_auto import MODEL_FOR_CAUSAL_LM_MAPPING_NAMES as classes

    if not transformers.__version__.startswith(LIBRARY + "."):
        raise Misfit(f"the converter was written for transformers {LIBRARY}, and this is {transformers.__version__}")
    words = words_of(checkpoint)
    if (kind := words["model_type"]) not in TYPES:
        raise Misfit(f"the converter doesn't read the type {kind}, only {', '.join(TYPES + [*ALIAS])}")
    check_code(words, classes[kind])
    words.pop("architectures", None)
    plain = None, False, True, "eager", "sdpa"
    if odd := [x for key, x in words.items() if "attn_implementation" in key and x not in plain]:
        raise Misfit(f"config.json names the attention {ascii(odd[0])}, which could load code")
    usual, base = vars(transformers.AutoConfig.for_model(kind)), vars(transformers.PretrainedConfig())
    try:
        config = transformers.AutoConfig.for_model(**{key: x for key, x in words.items() if key != "auto_map"})
    except (ValueError, TypeError, KeyError, AttributeError) as reason:
        raise Misfit(f"transformers refuses config.json: {reason}")
    found, only, said = vars(config), ONLY | OWN.get(kind, {}), SAID | SAID_BY.get(kind, {})
    unread = []
    for key, x in found.items():
        if key in only:
            fine = x in only[key] or key not in usual and x in (None, said.get(key))
        elif key in LONG:
            fine = x is None or x >= positions + (key == "floor_scale")
        elif key in usual:
            fine = key in READ or key in base or IDLE.fullmatch(key) or key == "router_jitter_noise"
        elif key == "head_dim":
            fine = x in (None, config.hidden_size // config.num_attention_heads) or kind not in (
                "granitemoe",
                "granitemoehybrid",
                "olmoe",
                "phimoe",
                "stablelm",
            )
        elif key == "rope_scaling":
            fine = x is None or kind != "nemotron"
        elif key == "sliding_window":
            fine = x is None or x >= positions
        else:
            fine = (
                x is None
                or IDLE.fullmatch(key)
                or key in said
                and (x == said[key] or type(said[key]) is list and x in said[key])
            )
        unread += [] if fine else [f"{key} = {json.dumps(x, default=str)[:40]}"]
    if rope := found.get("rope_scaling"):
        form = rope.get("rope_type", rope.get("type"))
        short = form in ("longrope", "su") or rope.get("llama_4_scaling_beta")
        extra = rope.keys() - {
            *"""rope_type type factor original_max_position_embeddings attention_factor beta_fast beta_slow mscale mscale_all_dim truncate
            low_freq_factor high_freq_factor short_factor long_factor short_mscale long_mscale llama_4_scaling_beta max_position_embeddings""".split()
        }
        if form not in ROPES or extra or short and rope.get("original_max_position_embeddings", positions) < positions:
            unread.append(f"rope_scaling = {json.dumps(rope)[:60]}")
    if odd := {*(found.get("layer_types") or ())} - {
        "full_attention",
        "sliding_attention",
        "chunked_attention",
        "attention",
    }:
        unread.append(f"layer_types with {', '.join(sorted(odd))}")
    if kind == "gemma" and config.hidden_act == "gelu":  # Its makers mean the form with tanh.
        config.hidden_act = "gelu_pytorch_tanh"
    if kind == "gemma" and config.hidden_activation not in (None, config.hidden_act):
        unread.append(f"hidden_activation = {config.hidden_activation}")
    if (curve := curve_of(config)) is None or (curve == "relu2") != (kind in SQUARED):
        unread.append(f"hidden_act = {found.get('hidden_act', found.get('hidden_activation'))}")
    if unread:
        raise Misfit(f"for {positions} positions of the type {kind}, the converter doesn't read " + "; ".join(unread))
    if "sliding_window" not in usual:
        config.sliding_window = None
    return config


def curve_of(config):
    return CURVES.get(config.hidden_activation if config.model_type == "gemma3_text" else config.hidden_act)


def files_of(checkpoint, whole=True):
    index = Path(checkpoint, "model.safetensors.index.json")
    listed = loads(index.read_text())["weight_map"] if index.exists() else {"": "model.safetensors"}
    if Path(checkpoint, "model.safetensors").exists() and {*listed.values()} != {"model.safetensors"}:
        raise Misfit("model.safetensors lies beside an index of other files")
    needed = {name for tensor, name in listed.items() if not ASIDE.fullmatch(tensor)}
    for name in sorted({*listed.values()}):
        if Path(name).name != name:
            raise Misfit(f"the index names {ascii(name)}, which isn't in its folder")
        if (path := Path(checkpoint, name)).is_file():
            yield path
        elif whole and name in needed:
            raise Misfit(f"{name} is missing: weights are read only from safetensors files")


def tensors_of(checkpoint):
    """Shape and type by name, from the files' heads."""
    found, short = {}, set()
    for path in files_of(checkpoint):
        with open(path, "rb") as file:
            head = loads(file.read(n := min(int.from_bytes(file.read(8), "little"), 2**27)))
            head.pop("__metadata__", None)
            if 8 + n + max([x["data_offsets"][1] for x in head.values()], default=0) > path.stat().st_size:
                raise Misfit(f"{path.name} is cut short")
        for name in map(renamed, head):
            if name in short:
                raise Misfit(f"{ascii(name)} comes twice, and readers could differ on which counts")
            short.add(name)
        found |= head
    return found


def agreed(checkpoint, wanted, tied=False):
    """The tensors, if they are just those with these shapes. A tied head doesn't count."""
    given = {renamed(name): x for name, x in tensors_of(checkpoint).items() if not ASIDE.fullmatch(name)}
    names = (given.keys() | wanted.keys()) - {"lm_head.weight" * bool(tied)}
    if odd := sorted(x for x in names if given.get(x, {}).get("shape") != (x in wanted and [*wanted[x]])):
        raise Misfit(
            f"the files and config.json disagree on {len(odd)} tensors, such as {odd[0]}: {given.get(odd[0], {}).get('shape')} and {wanted.get(odd[0])}"
        )
    return given


def hollow(checkpoint, positions):
    """The model without weights. If the checkpoint has weights, they must be just those that the converter reads."""
    import torch
    from transformers import AutoModelForCausalLM

    config = config_of(checkpoint, positions)
    try:
        with torch.device("meta"):
            model = AutoModelForCausalLM.from_config(config, trust_remote_code=False)
    except (ValueError, TypeError, KeyError, AttributeError) as reason:
        raise Misfit(f"transformers can't build what config.json says: {reason!r}")
    wanted = {name: list(x.shape) for name, x in model.named_parameters()}
    if odd := [name for name in wanted if not PARTS.fullmatch(name)]:
        raise Misfit(f"the converter doesn't read {odd[0]}")
    if any(Path(checkpoint).glob("*.safetensors*")) or any(Path(checkpoint).glob("*.bin")):
        given = agreed(checkpoint, wanted, config.tie_word_embeddings)
        if odd := {x["dtype"] for x in given.values()} - {"BF16", "F16", "F32"}:
            raise Misfit(f"weights of the type {', '.join(sorted(odd))} aren't read: take the release in bf16")
    return model


def renamed(name):
    for old, new in NAMES.items():
        name = re.sub(old, new, name)
    return name


def loaded(checkpoint, positions=1024):
    """The model on the host, as it was released. It runs none of the checkpoint's code."""
    from safetensors.torch import load_file
    from transformers import GenerationConfig

    empty = hollow(checkpoint, positions)
    weights = {
        renamed(name): x
        for file in files_of(checkpoint)
        for name, x in load_file(file).items()
        if not ASIDE.fullmatch(name)
    }
    if empty.config.tie_word_embeddings and not weights.get(
        "lm_head.weight", lines := weights["model.embed_tokens.weight"]
    ).equal(lines):
        raise Misfit("config.json ties the head to the embedding, and the files have another head")
    model, told = type(empty).from_pretrained(
        None,
        config=empty.config,
        state_dict=weights,
        dtype=weights["model.embed_tokens.weight"].dtype,
        output_loading_info=True,
    )
    if odd := told["missing_keys"] + told["mismatched_keys"] + told["unexpected_keys"]:
        raise Misfit(f"transformers didn't load {odd[0]} as it is")
    if Path(checkpoint, "generation_config.json").exists():
        model.generation_config = GenerationConfig.from_pretrained(checkpoint)
    return model.eval()
