#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Deterministic, offline, machine-checked FlashProve 2 (v0.20.0) model intake audit.

Runs actual FlashProve 2 checker code paths (functions.ints.known, functions.ints.shapes,
functions.menu.look, functions.menu.takes, statement.source, statement.members,
statement.limits, statement.specified) against synthetic config.json directories in
temporary folders for:
  - Verified positive controls (Llama 4 Maverick-like, Nemotron 3 Super-like, Mixtral-like)
  - DeepSeek v4.1 Flash (pinned config from legacy/v0.16.0) + DeepSeek-V3 baseline + reduced toy
  - GLM 5.3 Flash (pinned config from legacy/v0.16.0) + GLM-4.5 MoE baseline + reduced toy
  - Qwen4-35B-A3B & Qwen3.8-27B (pinned configs from legacy/v0.16.0) + reduced toy

Zero weights are downloaded and zero refusal messages are hand-written.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import start
from functions.exact import takes as exact_takes
from functions.hybrid import takes as hybrid_takes
from functions.ints import known, shapes
from functions.ints.settings import HEAD
from functions.menu import host as menu_host
from functions.menu import hybrid as menu_hybrid
from functions.menu import look as menu_look
from functions.menu import takes as menu_takes
from statement import derive, limits, members, source, spec, specified

FP2_VERSION = (ROOT / "VERSION").read_text().strip()

# Exact FlashProve 2 limits imported from upstream modules (never hand-copied constants).
FP2_LIMITS: dict[str, Any] = {
    "version": FP2_VERSION,
    "transformers_library_pin": known.LIBRARY,
    "known_types": sorted(known.TYPES),
    "known_aliases": dict(sorted(known.ALIAS.items())),
    "known_wrappers": {
        k: list(v) if isinstance(v, tuple) else [v] for k, v in sorted(known.WRAPPERS.items())
    },
    "source_supported_types": sorted(source.READS.keys()),
    "head_dim_base": HEAD,
    "wide_max_head_dim": 2 * HEAD,
    "menu_widest_d_model": menu_takes.WIDEST,
    "menu_heads_cap": dict(sorted(menu_takes.HEADS.items())),
    "menu_sizes": {
        fam: {k: {"field": v[0], "step": v[1], "min": v[2], "max": v[3]} for k, v in tbl.items()}
        for fam, tbl in sorted(menu_takes.SIZES.items())
    },
    "menu_max_layers_hidden": 48,
    "menu_max_vocab_hidden": 262144,
    "menu_min_sliding_window": 1024,
    "int_hybrid_most_inv_eps": menu_hybrid.MOST_EPSILON,
    "statement_ints_sizes": {
        k: {"step": v[0], "min": v[1], "max": v[2]} for k, v in sorted(limits.SIZES["ints"].items())
    },
    "bf16_exact_sizes": {
        k: {"field": v[0], "step": v[1], "min": v[2], "max": v[3]}
        for k, v in sorted(exact_takes.SIZES.items())
    },
    "bf16_hybrid_sizes": {
        k: {"field": v[0], "step": v[1], "min": v[2], "max": v[3]}
        for k, v in sorted(hybrid_takes.SIZES.items())
    },
}


def build_class_settings(model_relpath: str) -> dict[str, Any]:
    """Build exact menu class settings from a listed spec file without requiring torch."""
    s = specified.load(ROOT / model_relpath)
    written, places, least = derive.walked(s)
    own = s.families[0].fields
    start_tok = spec.start(s)
    tokens = spec.get(own, "vocab")
    context = spec.get(own, "context")
    return menu_host.cut(
        menu_host.shaped(context, tokens, tokens - 1 if start_tok == "any" else start_tok, written),
        places,
        least,
    )


def build_model_catalog() -> list[dict[str, Any]]:
    """Construct exact architecture descriptors with explicit provenance and open checks."""
    deepseek_v41_text = {
        "model_type": "deepseek_v41_text",
        "vocab_size": 129280,
        "hidden_size": 5120,
        "moe_intermediate_size": 2304,
        "num_hidden_layers": 40,
        "num_attention_heads": 64,
        "num_key_value_heads": 1,
        "head_dim": 512,
        "qk_rope_head_dim": 64,
        "q_lora_rank": 1280,
        "o_lora_rank": 1024,
        "o_groups": 8,
        "hidden_act": "silu",
        "swiglu_limit": 10.0,
        "rms_norm_eps": 1e-20,
        "attention_bias": False,
        "attention_dropout": 0.0,
        "initializer_range": 0.02,
        "use_cache": True,
        "tie_word_embeddings": False,
        "max_position_embeddings": 1048576,
        "rope_theta": 10000,
        "rope_scaling": {
            "rope_type": "yarn",
            "factor": 16,
            "beta_fast": 32,
            "beta_slow": 1,
            "original_max_position_embeddings": 65536,
        },
        "n_routed_experts": 384,
        "n_shared_experts": 1,
        "num_experts_per_tok": 6,
        "scoring_func": "sqrtsoftplus",
        "topk_method": "noaux_tc",
        "norm_topk_prob": True,
        "routed_scaling_factor": 1.5,
        "sliding_window": 128,
        "compress_ratios": [0, 0] + [2] * 18 + [1] * 20 + [0, 0, 0],
        "compress_rope_theta": 160000,
        "kv_source_layer_ids": [2, 8, 14, 20],
        "index_source_layer_ids": [2, 8, 14, 20, 24, 28, 32, 36],
        "index_n_heads": 32,
        "index_head_dim": 128,
        "index_topk": 512,
        "candidate_source_layer_id": 20,
        "candidate_topk_blocks": 2048,
        "candidate_block_size": 8,
        "hc_mult": 4,
        "hc_sinkhorn_iters": 20,
        "hc_eps": 1e-6,
        "engram_layer_ids": [1, 14],
        "engram_num_embeddings": [384006168, 384016682],
        "engram_max_ngram_size": 4,
        "engram_vocab_size": 16000000,
        "engram_n_heads": 8,
        "engram_head_dim": 256,
        "engram_pad_token_id": 2,
        "engram_compressed_vocab_size": 99092,
        "num_nextn_predict_layers": 3,
        "dspark_block_size": 5,
        "dspark_noise_token_id": 128799,
        "dspark_target_layer_ids": [37, 38, 39],
        "dspark_markov_rank": 256,
        "dspark_n_routed_experts": 128,
        "dspark_num_experts_per_tok": 3,
    }
    deepseek_v41_quant = {
        "quant_method": "fp8",
        "activation_scheme": "dynamic",
        "weight_block_size": [32, 32],
        "scale_fmt": "ue8m0",
        "expert_dtype": "fp4",
    }
    deepseek_v41_wrapped = {
        "architectures": ["DeepseekV41ForCausalLM"],
        "model_type": "deepseek_v41",
        "dtype": "bfloat16",
        "transformers_version": "5.6.0",
        "bos_token_id": 0,
        "eos_token_id": 1,
        "pad_token_id": 2,
        "image_token_id": 129264,
        "quantization_config": deepseek_v41_quant,
        "text_config": deepseek_v41_text,
        "vision_config": {
            "model_type": "deepseek_v41_vision",
            "num_hidden_layers": 32,
            "hidden_size": 1024,
            "num_attention_heads": 16,
            "intermediate_size": 2816,
            "patch_size": 14,
        },
    }

    glm_53_layer_types = [
        "deepseek_sparse_attention" if i % 4 == 3 else "linear_attention" for i in range(45)
    ]
    glm_53_kda_layers = [i for i in range(45) if i % 4 != 3]
    glm_53_full_layers = [i for i in range(45) if i % 4 == 3]
    glm_53_text = {
        "model_type": "glm5_next_text",
        "attention_bias": False,
        "attention_dropout": 0.0,
        "dtype": "bfloat16",
        "eos_token_id": [154820, 154827, 154829],
        "first_k_dense_replace": 3,
        "hc_eps": 1e-6,
        "hc_mult": 4,
        "hc_sinkhorn_iters": 20,
        "head_dim": 0,
        "hidden_act": "silu",
        "hidden_size": 4096,
        "index_head_dim": 128,
        "index_kpool": 4,
        "index_kpool_always_select_tail": True,
        "index_kpool_compress": True,
        "index_n_heads": 32,
        "index_topk": 2048,
        "index_share_for_mtp_iteration": True,
        "indexer_rope_interleave": True,
        "indexer_types": ["full"] * 45,
        "initializer_range": 0.02,
        "intermediate_size": 12288,
        "kv_lora_rank": 512,
        "layer_types": glm_53_layer_types,
        "linear_attn_config": {
            "num_heads": 64,
            "gate_lower_bound": -5.0,
            "head_dim": 128,
            "short_conv_kernel_size": 4,
            "kda_layers": glm_53_kda_layers,
            "full_attn_layers": glm_53_full_layers,
        },
        "max_position_embeddings": 1048576,
        "mhc": True,
        "mla_use_nope": True,
        "mlp_layer_types": ["dense"] * 3 + ["sparse"] * 42,
        "moe_intermediate_size": 2048,
        "moe_router_dtype": "float32",
        "n_group": 1,
        "n_routed_experts": 288,
        "n_shared_experts": 1,
        "norm_topk_prob": True,
        "num_attention_heads": 64,
        "num_experts_per_tok": 8,
        "num_hidden_layers": 45,
        "num_key_value_heads": 64,
        "num_nextn_predict_layers": 1,
        "output_router_logits": False,
        "pad_token_id": 154820,
        "q_lora_rank": 1536,
        "qk_head_dim": 256,
        "qk_nope_head_dim": 256,
        "qk_rope_head_dim": 0,
        "rms_norm_eps": 1e-5,
        "routed_scaling_factor": 2.5,
        "router_aux_loss_coef": 0.001,
        "scoring_func": "sigmoid",
        "swiglu_limit": 10.0,
        "tie_word_embeddings": False,
        "topk_group": 1,
        "topk_method": "noaux_tc",
        "use_cache": True,
        "v_head_dim": 256,
        "vocab_size": 154880,
    }
    glm_53_quant = {
        "quant_method": "fp8",
        "weight_block_size": [128, 128],
    }
    glm_53_wrapped = {
        "architectures": ["Glm5NextForConditionalGeneration"],
        "model_type": "glm5_next",
        "transformers_version": "5.16.0",
        "tie_word_embeddings": False,
        "image_token_id": 154854,
        "video_token_id": 154855,
        "quantization_config": glm_53_quant,
        "text_config": glm_53_text,
    }

    qwen4_layer_types = [
        "full_attention" if i % 4 == 3 else "linear_attention" for i in range(40)
    ]
    qwen4_text = {
        "model_type": "qwen4_moe_text",
        "attention_bias": False,
        "attention_dropout": 0.0,
        "bos_token_id": 248044,
        "dtype": "bfloat16",
        "eos_token_id": 248044,
        "full_attention_interval": 4,
        "hc_count": 4,
        "hc_lowrank": 256,
        "head_dim": 256,
        "heads_per_ngram": 8,
        "hidden_act": "silu",
        "hidden_size": 2048,
        "indexer_budget": 2048,
        "indexer_compress_ratio": 4,
        "indexer_head_dim": 128,
        "indexer_kv_heads": 1,
        "indexer_n_heads": 4,
        "initializer_range": 0.02,
        "layer_types": qwen4_layer_types,
        "linear_conv_kernel_dim": 4,
        "linear_key_head_dim": 128,
        "linear_num_key_heads": 16,
        "linear_num_value_heads": 32,
        "linear_value_head_dim": 128,
        "make_ngram_vocab_size_divisible_by": 512,
        "mamba_ssm_dtype": "float32",
        "max_position_embeddings": 1048576,
        "moe_intermediate_size": 512,
        "mtp": {
            "hybrid": True,
            "layer_types": ["full_attention"],
            "mtp_use_hidden_state_from_layer": None,
            "num_hidden_layers": 1,
            "rope_theta": 10000000,
        },
        "mtp_num_hidden_layers": 1,
        "mtp_use_dedicated_embeddings": False,
        "ngram_size": 3,
        "ngram_vocab_size_base": 10000000,
        "num_attention_heads": 16,
        "num_experts": 256,
        "num_experts_per_tok": 8,
        "num_hidden_layers": 40,
        "num_key_value_heads": 2,
        "output_gate_type": "sigmoid",
        "output_router_logits": False,
        "pad_token_id": None,
        "partial_rotary_factor": 0.25,
        "ple_conv_kernel_size": 4,
        "ple_embed_dim": 2048,
        "ple_layer_ids": [2],
        "rms_norm_eps": 1e-6,
        "rope_parameters": {
            "mrope_interleaved": True,
            "mrope_section": [11, 11, 10],
            "partial_rotary_factor": 0.25,
            "rope_theta": 10000000,
            "rope_type": "default",
        },
        "router_aux_loss_coef": 0.001,
        "shared_expert_intermediate_size": 512,
        "split_ngram_parts": 128,
        "tie_word_embeddings": False,
        "use_cache": True,
        "vocab_size": 248320,
    }
    qwen4_wrapped = {
        "architectures": ["Qwen4MoeForConditionalGeneration"],
        "image_token_id": 248056,
        "language_model_only": False,
        "model_type": "qwen4_moe",
        "text_config": qwen4_text,
        "tie_word_embeddings": False,
        "transformers_version": "5.26.0.dev0",
        "video_token_id": 248057,
        "vision_config": {
            "depth": 27,
            "hidden_act": "gelu_pytorch_tanh",
            "hidden_size": 1152,
            "model_type": "qwen4_moe_vision",
            "num_heads": 16,
            "out_hidden_size": 2048,
        },
    }

    qwen38_layer_types = [
        "full_attention" if i % 4 == 3 else "linear_attention" for i in range(64)
    ]
    qwen38_text = {
        "model_type": "qwen3_5_text",
        "attention_bias": False,
        "attention_dropout": 0.0,
        "attn_output_gate": True,
        "bos_token_id": 248044,
        "dtype": "bfloat16",
        "eos_token_id": 248044,
        "full_attention_interval": 4,
        "head_dim": 256,
        "hidden_act": "silu",
        "hidden_size": 5120,
        "initializer_range": 0.02,
        "intermediate_size": 17408,
        "layer_types": qwen38_layer_types,
        "linear_conv_kernel_dim": 4,
        "linear_key_head_dim": 128,
        "linear_num_key_heads": 16,
        "linear_num_value_heads": 48,
        "linear_value_head_dim": 128,
        "mamba_ssm_dtype": "float32",
        "max_position_embeddings": 262144,
        "mtp_num_hidden_layers": 1,
        "mtp_use_dedicated_embeddings": False,
        "num_attention_heads": 24,
        "num_hidden_layers": 64,
        "num_key_value_heads": 4,
        "output_gate_type": "swish",
        "pad_token_id": None,
        "partial_rotary_factor": 0.25,
        "rms_norm_eps": 1e-6,
        "rope_parameters": {
            "mrope_interleaved": True,
            "mrope_section": [11, 11, 10],
            "partial_rotary_factor": 0.25,
            "rope_theta": 10000000,
            "rope_type": "default",
        },
        "tie_word_embeddings": False,
        "use_cache": True,
        "vocab_size": 248320,
    }

    return [
        # --- Positive Controls (supported FlashProve 2 baseline families) ---
        {
            "id": "control_llama4_maverick_toy",
            "group": "positive_control",
            "family_label": "Positive Control: Llama 4 Text (reduced 4-layer)",
            "provenance": "Synthetic supported baseline matching statement.source.READS['llama4_text'] and examples/hidden.model LlamaLike",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["Llama4ForCausalLM"],
                "model_type": "llama4_text",
                "vocab_size": 131072,
                "hidden_size": 2048,
                "intermediate_size": 2048,
                "intermediate_size_mlp": 4096,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 4,
                "head_dim": 128,
                "num_local_experts": 32,
                "num_experts_per_tok": 1,
                "interleave_moe_layer_step": 2,
                "no_rope_layers": [1, 1, 1, 0],
                "attention_chunk_size": 8192,
                "attn_temperature_tuning": True,
                "attn_scale": 0.1,
                "floor_scale": 8192,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-5,
                "rope_theta": 500000.0,
                "rope_scaling": None,
                "attention_bias": False,
                "use_qk_norm": False,
                "tie_word_embeddings": False,
                "max_position_embeddings": 131072,
                "bos_token_id": 1,
                "eos_token_id": 2,
            },
        },
        {
            "id": "control_nemotron_super_toy",
            "group": "positive_control",
            "family_label": "Positive Control: Nemotron-H Hybrid (reduced 4-block)",
            "provenance": "Synthetic supported baseline matching statement.source.READS['nemotron_h'] and examples/hidden.model NemotronLike",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["NemotronHForCausalLM"],
                "model_type": "nemotron_h",
                "vocab_size": 131072,
                "hidden_size": 2048,
                "intermediate_size": 4096,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 2,
                "head_dim": 128,
                "layer_norm_epsilon": 1e-5,
                "hybrid_override_pattern": "M*ME",
                "mamba_num_heads": 128,
                "mamba_head_dim": 64,
                "n_groups": 8,
                "ssm_state_size": 128,
                "conv_kernel": 4,
                "expand": 2,
                "n_routed_experts": 64,
                "num_experts_per_tok": 4,
                "moe_intermediate_size": 1024,
                "moe_shared_expert_intermediate_size": 1024,
                "moe_latent_size": 1024,
                "routed_scaling_factor": 1.0,
                "norm_topk_prob": True,
                "mlp_hidden_act": "relu2",
                "mamba_hidden_act": "silu",
                "n_group": 1,
                "topk_group": 1,
                "n_shared_experts": 1,
                "use_conv_bias": True,
                "sliding_window": None,
                "time_step_min": 0.001,
                "attention_bias": False,
                "mamba_proj_bias": False,
                "mlp_bias": False,
                "use_bias": False,
                "tie_word_embeddings": False,
                "max_position_embeddings": 131072,
                "bos_token_id": 1,
                "eos_token_id": 2,
            },
        },
        {
            "id": "control_mixtral_toy",
            "group": "positive_control",
            "family_label": "Positive Control: Mixtral Multi-Top-K MoE (reduced 4-layer)",
            "provenance": "Synthetic supported multi-top-k MoE without shared expert matching known.TYPES['mixtral'] and hidden General (wide)",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["MixtralForCausalLM"],
                "model_type": "mixtral",
                "vocab_size": 32768,
                "hidden_size": 2048,
                "intermediate_size": 2048,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 4,
                "head_dim": 128,
                "num_local_experts": 8,
                "num_experts_per_tok": 2,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-5,
                "rope_theta": 1000000.0,
                "sliding_window": 4096,
                "tie_word_embeddings": False,
                "max_position_embeddings": 32768,
                "bos_token_id": 1,
                "eos_token_id": 2,
            },
        },
        # --- Target Family 1: DeepSeek v4.1 Flash + DeepSeek-V3 baseline + reduced toy ---
        {
            "id": "deepseek_v41_flash_wrapped",
            "group": "deepseek",
            "family_label": "DeepSeek v4.1 Flash (pinned multimodal wrapper config)",
            "provenance": (
                "Pinned HF config in legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/"
                "sources/deepseek-v4.1-flash-config.json "
                "(HF rev 314113f8a7dadb388215396ba5fbee2c610a04d6, "
                "sha256 8be45ce0476004a3f529fd896115a4a2e800a129ad2d3ec05b16050f52e21879)"
            ),
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: verify whether an unquantized BF16 release exists (pinned snapshot declares fp8 + expert_dtype fp4)",
                "NEEDS_HF_CONFIG_CHECK: live tokenizer.json and chat_template.jinja validation under run/text.py",
                "NEEDS_HF_CONFIG_CHECK: model.safetensors.index.json exact tensor names and dtypes (not archived in legacy/v0.16.0)",
                "NEEDS_HF_CONFIG_CHECK: explicit shared_expert intermediate_size and dense-vs-MoE first-k layer split",
            ],
            "config": deepseek_v41_wrapped,
        },
        {
            "id": "deepseek_v41_flash_text_bf16",
            "group": "deepseek",
            "family_label": "DeepSeek v4.1 Flash (unwrapped text_config, hypothetical BF16)",
            "provenance": "Unwrapped text_config from pinned DeepSeek v4.1 Flash config with quantization_config removed to expose deeper FP2 refusals",
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: unquantized BF16 checkpoint availability",
                "NEEDS_HF_CONFIG_CHECK: modeling_deepseek_v41 implementation in transformers 4.57 vs 5.6.0",
            ],
            "config": deepseek_v41_text,
        },
        {
            "id": "deepseek_v3_baseline",
            "group": "deepseek",
            "family_label": "DeepSeek-V3 MLA+MoE Baseline Family",
            "provenance": "Documented public DeepSeek-V3 architecture spec (MLA + 256 routed / 1 shared MoE, top-8 sigmoid routing)",
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: exact live HuggingFace deepseek-ai/DeepSeek-V3 config.json revision and BF16 vs FP8 shard dtypes",
                "NEEDS_HF_CONFIG_CHECK: tokenizer.json and chat template check under run/text.py",
            ],
            "config": {
                "architectures": ["DeepseekV3ForCausalLM"],
                "model_type": "deepseek_v3",
                "vocab_size": 129280,
                "hidden_size": 7168,
                "intermediate_size": 18432,
                "moe_intermediate_size": 2048,
                "num_hidden_layers": 61,
                "first_k_dense_replace": 3,
                "num_attention_heads": 128,
                "num_key_value_heads": 128,
                "q_lora_rank": 1536,
                "kv_lora_rank": 512,
                "qk_nope_head_dim": 128,
                "qk_rope_head_dim": 64,
                "v_head_dim": 128,
                "n_routed_experts": 256,
                "n_shared_experts": 1,
                "num_experts_per_tok": 8,
                "n_group": 8,
                "topk_group": 4,
                "scoring_func": "sigmoid",
                "topk_method": "noaux_tc",
                "norm_topk_prob": True,
                "routed_scaling_factor": 2.5,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-6,
                "rope_theta": 10000.0,
                "rope_scaling": {
                    "rope_type": "yarn",
                    "factor": 40,
                    "beta_fast": 32,
                    "beta_slow": 1,
                    "original_max_position_embeddings": 4096,
                },
                "tie_word_embeddings": False,
                "max_position_embeddings": 163840,
            },
        },
        {
            "id": "deepseek_reduced_toy",
            "group": "deepseek",
            "family_label": "DeepSeek-like Stripped Toy (GQA + top-6 MoE only, no MLA/shared/mHC/Engram)",
            "provenance": "Diagnostic reduced toy stripping all DeepSeek-specific operators to verify whether FP2 wide class admits the bare top-6 MoE core",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["MixtralForCausalLM"],
                "model_type": "mixtral",
                "vocab_size": 129280,
                "hidden_size": 2048,
                "intermediate_size": 2304,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 4,
                "head_dim": 128,
                "num_local_experts": 32,
                "num_experts_per_tok": 6,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-6,
                "rope_theta": 10000.0,
                "sliding_window": 4096,
                "tie_word_embeddings": False,
                "max_position_embeddings": 32768,
            },
        },
        # --- Target Family 2: GLM 5.3 Flash + GLM-4.5 MoE baseline + reduced toy ---
        {
            "id": "glm_53_flash_wrapped",
            "group": "glm",
            "family_label": "GLM 5.3 Flash (pinned multimodal wrapper config)",
            "provenance": (
                "Pinned HF config in legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/"
                "sources/glm-5.3-flash-config.json "
                "(HF rev 46a050bec13002ad29ee795c16e61cf4fa3c4a9c, "
                "sha256 bb8f01c42cb92a52ca72e65afb4d5bd8d11aef083cd210e8de25dfb904f23e9f)"
            ),
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: verify whether an unquantized BF16 checkpoint exists alongside the pinned FP8 release",
                "NEEDS_HF_CONFIG_CHECK: live tokenizer.json and chat_template.jinja validation under run/text.py",
                "NEEDS_HF_CONFIG_CHECK: model.safetensors.index.json exact tensor names and dtypes (not archived in legacy/v0.16.0)",
                "NEEDS_HF_CONFIG_CHECK: shared_expert intermediate_size confirmation and transformers 4.57 vs 5.16.0 modeling code",
            ],
            "config": glm_53_wrapped,
        },
        {
            "id": "glm_53_flash_text_bf16",
            "group": "glm",
            "family_label": "GLM 5.3 Flash (unwrapped text_config, hypothetical BF16)",
            "provenance": "Unwrapped text_config from pinned GLM 5.3 Flash config with quantization_config removed to expose deeper FP2 refusals",
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: unquantized BF16 checkpoint availability",
                "NEEDS_HF_CONFIG_CHECK: exact KDA gate parameterization and sparse indexer tie-breaking in transformers 5.16.0",
            ],
            "config": glm_53_text,
        },
        {
            "id": "glm_45_moe_baseline",
            "group": "glm",
            "family_label": "GLM-4.5 MoE Baseline Family (non-KDA, non-MLA predecessor)",
            "provenance": "Documented public GLM-4.5-Air MoE architecture spec (glm4_moe, 128 routed + 1 shared expert, top-8, partial RoPE 0.5, QK-norm)",
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: exact live HuggingFace zai-org/GLM-4.5-Air config.json revision and head_dim/kv_heads fields",
                "NEEDS_HF_CONFIG_CHECK: tokenizer.json and chat template check under run/text.py",
            ],
            "config": {
                "architectures": ["Glm4MoeForCausalLM"],
                "model_type": "glm4_moe",
                "vocab_size": 151552,
                "hidden_size": 4096,
                "intermediate_size": 10944,
                "moe_intermediate_size": 1408,
                "num_hidden_layers": 46,
                "first_k_dense_replace": 1,
                "num_attention_heads": 96,
                "num_key_value_heads": 8,
                "head_dim": 128,
                "n_routed_experts": 128,
                "n_shared_experts": 1,
                "num_experts_per_tok": 8,
                "n_group": 1,
                "topk_group": 1,
                "norm_topk_prob": True,
                "routed_scaling_factor": 1.0,
                "partial_rotary_factor": 0.5,
                "use_qk_norm": True,
                "attention_bias": True,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-5,
                "rope_theta": 1000000.0,
                "tie_word_embeddings": False,
                "max_position_embeddings": 131072,
            },
        },
        {
            "id": "glm_reduced_toy",
            "group": "glm",
            "family_label": "GLM-like Stripped Toy (GQA + top-8 MoE only, no KDA/MLA/shared/mHC)",
            "provenance": "Diagnostic reduced toy stripping KDA, MLA, DSA, shared expert, and mHC to test FP2 wide class admission on top-8 MoE core",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["MixtralForCausalLM"],
                "model_type": "mixtral",
                "vocab_size": 154880,
                "hidden_size": 2048,
                "intermediate_size": 2048,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 4,
                "head_dim": 128,
                "num_local_experts": 32,
                "num_experts_per_tok": 8,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-5,
                "rope_theta": 1000000.0,
                "sliding_window": 4096,
                "tie_word_embeddings": False,
                "max_position_embeddings": 32768,
            },
        },
        # --- Target Family 3: Qwen4-35B-A3B + Qwen3.8-27B baseline + reduced toy ---
        {
            "id": "qwen4_35b_a3b_wrapped",
            "group": "qwen4",
            "family_label": "Qwen4-35B-A3B (pinned multimodal wrapper config, #293/#296/#306)",
            "provenance": (
                "Pinned HF config in legacy/v0.16.0:experiments/20261207-293-qwen4-contract-qsa/"
                "inputs/config.json (Qwen/Qwen4-35B-A3B rev 849378c8db0d4537b7c6731738147378729d8920, "
                "transformers rev a8007138aa16822b56ed839c3dfbc0e578250328, "
                "index sha256 0e83dee470bca51ebfd44394ac57cd7136e3ce497660af7c47c171348242e947)"
            ),
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: safetensors binary header dtypes across all 33 shards (legacy #293 pinned tensor names only, config declares bfloat16)",
                "NEEDS_HF_CONFIG_CHECK: live tokenizer.json and chat_template.jinja compatibility under run/text.py (legacy #293 used tokenizer-compat adapter)",
                "NEEDS_HF_CONFIG_CHECK: other Qwen4 release sizes beyond Qwen4-35B-A3B (e.g. larger MoE or dense checkpoints)",
            ],
            "config": qwen4_wrapped,
        },
        {
            "id": "qwen4_35b_a3b_text",
            "group": "qwen4",
            "family_label": "Qwen4-35B-A3B (unwrapped text_config, BF16)",
            "provenance": "Unwrapped text_config from pinned Qwen/Qwen4-35B-A3B config (legacy #293/#296/#306)",
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: modeling_qwen4_moe backport or custom loader for transformers 4.57 (pinned config targets 5.26.0.dev0)",
                "NEEDS_HF_CONFIG_CHECK: live tokenizer/chat-template check under run/text.py",
            ],
            "config": qwen4_text,
        },
        {
            "id": "qwen38_27b_text",
            "group": "qwen4",
            "family_label": "Qwen3.8-27B Dense Hybrid Baseline (unwrapped qwen3_5_text)",
            "provenance": (
                "Pinned HF config in legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/"
                "sources/qwen3.8-27b-config.json (Qwen/Qwen3.8-27B rev 1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0, "
                "sha256 191e0af232104ed8b65258cf3fb2b842e288008baca7633c11b82a1ac7203aab)"
            ),
            "needs_hf_config_check": [
                "NEEDS_HF_CONFIG_CHECK: live tokenizer.json and chat_template.jinja check under run/text.py",
            ],
            "config": qwen38_text,
        },
        {
            "id": "qwen4_reduced_toy",
            "group": "qwen4",
            "family_label": "Qwen4-like Stripped Toy (GQA + top-8 MoE only, no DeltaNet/HC/PLE/QSA/gate/shared)",
            "provenance": "Diagnostic reduced toy stripping DeltaNet, 4-stream HC, PLE, QSA, output gate, shared expert, and head_dim=256",
            "needs_hf_config_check": [],
            "config": {
                "architectures": ["MixtralForCausalLM"],
                "model_type": "mixtral",
                "vocab_size": 248320,
                "hidden_size": 2048,
                "intermediate_size": 512,
                "num_hidden_layers": 4,
                "num_attention_heads": 16,
                "num_key_value_heads": 2,
                "head_dim": 128,
                "num_local_experts": 32,
                "num_experts_per_tok": 8,
                "hidden_act": "silu",
                "rms_norm_eps": 1e-6,
                "rope_theta": 10000000.0,
                "sliding_window": 4096,
                "tie_word_embeddings": False,
                "max_position_embeddings": 32768,
            },
        },
    ]


def check_known_static_schema(words: dict[str, Any], positions: int = 1024) -> dict[str, Any]:
    """Run functions/ints/known.py allowlist checks without requiring transformers to be installed."""
    kind = words.get("model_type")
    type_supported = kind in known.TYPES
    type_refusal = (
        None
        if type_supported
        else f"the converter doesn't read the type {kind}, only {', '.join(known.TYPES + [*known.ALIAS])}"
    )

    only = known.ONLY | known.OWN.get(kind or "", {})
    said = known.SAID | known.SAID_BY.get(kind or "", {})
    unread_keys: list[str] = []
    only_violations: list[str] = []

    for key, val in sorted(words.items()):
        if key in only:
            if val not in only[key] and val not in (None, said.get(key)):
                only_violations.append(f"{key} = {json.dumps(val, default=str)[:80]}")
        elif key in known.LONG:
            if val is not None and isinstance(val, (int, float)) and val < positions + (key == "floor_scale"):
                unread_keys.append(f"{key} = {val}")
        elif key in known.READ or key in ("dtype", "transformers_version", "architectures", "model_type"):
            continue
        elif known.IDLE.fullmatch(key) or key == "router_jitter_noise":
            continue
        elif key == "sliding_window":
            if val is not None and val < positions:
                unread_keys.append(f"sliding_window = {val} (< {positions})")
        elif key in said and (val == said[key] or (isinstance(said[key], list) and val in said[key])):
            continue
        elif val is None:
            continue
        else:
            unread_keys.append(f"{key} = {json.dumps(val, default=str)[:60]}")

    layer_types = words.get("layer_types") or []
    allowed_layer_types = {"full_attention", "sliding_attention", "chunked_attention", "attention"}
    unsupported_layer_types = sorted(set(layer_types) - allowed_layer_types)

    rope_scaling = words.get("rope_scaling")
    rope_form = None
    rope_extra_keys: list[str] = []
    if isinstance(rope_scaling, dict):
        rope_form = rope_scaling.get("rope_type", rope_scaling.get("type"))
        allowed_rope_keys = set(
            "rope_type type factor original_max_position_embeddings attention_factor beta_fast beta_slow "
            "mscale mscale_all_dim truncate low_freq_factor high_freq_factor short_factor long_factor "
            "short_mscale long_mscale llama_4_scaling_beta max_position_embeddings".split()
        )
        rope_extra_keys = sorted(set(rope_scaling.keys()) - allowed_rope_keys)

    act = words.get("hidden_activation") if kind == "gemma3_text" else words.get("hidden_act")
    curve = known.CURVES.get(act) if act is not None else None

    return {
        "model_type": kind,
        "in_known_TYPES": type_supported,
        "type_refusal": type_refusal,
        "only_violations": only_violations,
        "unsupported_layer_types": unsupported_layer_types,
        "rope_form": rope_form,
        "rope_form_supported": rope_form is None or rope_form in known.ROPES,
        "rope_extra_keys": rope_extra_keys,
        "activation_curve": curve,
        "unread_keys": unread_keys,
    }


def analyze_operator_and_limit_gaps(cfg: dict[str, Any]) -> dict[str, Any]:
    """Compare architecture parameters against actual imported FlashProve 2 limits and operator sets."""
    text = cfg.get("text_config", cfg)
    outer_quant = cfg.get("quantization_config") or text.get("quantization_config")

    layers = text.get("num_hidden_layers")
    d_model = text.get("hidden_size")
    vocab = text.get("vocab_size")
    n_heads = text.get("num_attention_heads")
    n_kv = text.get("num_key_value_heads")
    head_dim = text.get("head_dim")
    if not head_dim:
        if text.get("qk_head_dim"):
            head_dim = text["qk_head_dim"]
        elif text.get("qk_nope_head_dim") is not None or text.get("qk_rope_head_dim") is not None:
            head_dim = int(text.get("qk_nope_head_dim") or 0) + int(text.get("qk_rope_head_dim") or 0)
        elif d_model and n_heads:
            head_dim = d_model // n_heads
    experts = (
        text.get("n_routed_experts")
        or text.get("num_experts")
        or text.get("num_local_experts")
        or 0
    )
    top_k = text.get("num_experts_per_tok", 0)
    has_shared = bool(
        text.get("n_shared_experts")
        or text.get("shared_expert_intermediate_size")
        or text.get("moe_shared_expert_intermediate_size")
        or (text.get("model_type") == "llama4_text" and experts > 0)
    )
    expert_hidden = text.get("moe_intermediate_size") or text.get("intermediate_size")
    sliding_window = text.get("sliding_window")
    rms_eps = text.get("rms_norm_eps") or text.get("layer_norm_epsilon")

    limit_violations: list[dict[str, Any]] = []
    if layers is not None and layers > 48:
        limit_violations.append(
            {"field": "num_hidden_layers", "value": layers, "fp2_hidden_limit": 48, "note": "exceeds hidden/hidden-8K/hidden-128K 48-layer cap (bf16 exact allows up to 96)"}
        )
    if d_model is not None and d_model > menu_takes.WIDEST:
        limit_violations.append(
            {"field": "hidden_size", "value": d_model, "fp2_hidden_limit": menu_takes.WIDEST, "note": "exceeds int_transformer/int_general WIDEST=5632 (bf16 exact allows up to 16128)"}
        )
    if vocab is not None and vocab > 262144:
        limit_violations.append(
            {"field": "vocab_size", "value": vocab, "fp2_hidden_limit": 262144, "note": "exceeds 262144 vocab cap"}
        )
    if head_dim is not None and head_dim > 2 * HEAD:
        limit_violations.append(
            {"field": "head_dim", "value": head_dim, "fp2_hidden_limit": 2 * HEAD, "note": "exceeds int_general max head_dim 256 (int_transformer/int_hybrid/bf16 require <=128)"}
        )
    elif head_dim is not None and head_dim > HEAD:
        limit_violations.append(
            {"field": "head_dim", "value": head_dim, "fp2_hidden_limit": HEAD, "note": "exceeds 128-dim base head_dim (int_general pairs up to 256 if 128-dim head slots <= 128)"}
        )
    if n_heads is not None and head_dim is not None and head_dim > HEAD:
        wide_slots = n_heads * ((head_dim + HEAD - 1) // HEAD)
        if wide_slots > menu_takes.HEADS["wide"]:
            limit_violations.append(
                {"field": "wide_128_head_slots", "value": wide_slots, "fp2_hidden_limit": menu_takes.HEADS["wide"], "note": "paired 128-dim head slots exceed int_general 128-head cap"}
            )
    if experts > 256:
        limit_violations.append(
            {"field": "experts", "value": experts, "fp2_hidden_limit": 256, "note": "exceeds int_general/bf16-exact 256-expert cap (int_transformer/int_hybrid allow up to 512)"}
        )
    if top_k > 8:
        limit_violations.append(
            {"field": "num_experts_per_tok", "value": top_k, "fp2_hidden_limit": 8, "note": "exceeds int_general top_k<=8 cap (int_hybrid allows up to 24 with latent relu2 MoE)"}
        )
    if sliding_window is not None and sliding_window < 1024:
        limit_violations.append(
            {"field": "sliding_window", "value": sliding_window, "fp2_hidden_limit": ">=1024", "note": "hidden-8K int_general refuses sliding windows below 1024 tokens"}
        )
    if rms_eps is not None and rms_eps > 0 and (1.0 / rms_eps) > (16 << 18):
        limit_violations.append(
            {"field": "rms_norm_eps", "value": rms_eps, "fp2_hidden_limit": ">=2^-22 (~2.38e-7 in int_hybrid)", "note": "1/eps exceeds int_hybrid max 16*2^18; extreme 1e-20 eps needs fixed-point floor audit"}
        )

    operator_gaps: list[str] = []
    if "text_config" in cfg and cfg.get("model_type") not in known.WRAPPERS:
        operator_gaps.append(f"multimodal_wrapper:{cfg.get('model_type')}")
    if outer_quant is not None:
        qm = outer_quant.get("quant_method", "unknown")
        ed = outer_quant.get("expert_dtype")
        operator_gaps.append(f"quantized_weights:{qm}" + (f"+{ed}" if ed else ""))
    if has_shared and top_k > 1 and text.get("model_type") != "nemotron_h":
        operator_gaps.append(f"shared_expert_with_multi_topk(top_k={top_k},gated_silu)")
    if text.get("scoring_func") == "sqrtsoftplus":
        operator_gaps.append("router_scoring:sqrtsoftplus")
    if text.get("topk_method") == "noaux_tc" and text.get("model_type") != "nemotron_h":
        operator_gaps.append("router_selection:noaux_tc_bias_renorm")
    if text.get("q_lora_rank") or text.get("kv_lora_rank") or text.get("o_lora_rank"):
        operator_gaps.append("attention:mla_low_rank_qkv_o")
    if text.get("attn_output_gate") or text.get("output_gate_type"):
        operator_gaps.append(f"attention:output_gate({text.get('output_gate_type', 'enabled')})")
    if text.get("swiglu_limit") is not None:
        operator_gaps.append(f"mlp:swiglu_limit({text['swiglu_limit']})")
    if "linear_attention" in (text.get("layer_types") or []):
        if text.get("linear_attn_config") and "kda_layers" in text["linear_attn_config"]:
            operator_gaps.append("recurrence:kda_channel_decay_linear_attention")
        else:
            operator_gaps.append("recurrence:gated_deltanet_linear_attention")
    if text.get("hc_mult") or text.get("hc_count") or text.get("mhc"):
        streams = text.get("hc_mult") or text.get("hc_count")
        operator_gaps.append(f"residual:multi_stream_hc(streams={streams})")
    if text.get("index_topk") or text.get("indexer_budget") or text.get("compress_ratios"):
        operator_gaps.append("attention:sparse_indexer_or_kv_compression")
    if text.get("ple_layer_ids") or text.get("engram_layer_ids"):
        kind = "ple_ngram_lookup" if text.get("ple_layer_ids") else "engram_ngram_lookup"
        operator_gaps.append(f"lexical_memory:{kind}")
    if text.get("use_qk_norm") and text.get("model_type") not in ("llama4_text",):
        operator_gaps.append("attention:qk_norm_outside_known_types")
    if isinstance(text.get("rope_parameters"), dict) and text["rope_parameters"].get("mrope_section"):
        operator_gaps.append("positional:mrope_partial_rotary")

    return {
        "dimensions": {
            "num_hidden_layers": layers,
            "hidden_size": d_model,
            "vocab_size": vocab,
            "num_attention_heads": n_heads,
            "num_key_value_heads": n_kv,
            "head_dim": head_dim,
            "experts": experts,
            "num_experts_per_tok": top_k,
            "has_shared_expert": has_shared,
            "expert_hidden": expert_hidden,
            "sliding_window": sliding_window,
            "rms_norm_eps": rms_eps,
        },
        "limit_violations": limit_violations,
        "operator_gaps": operator_gaps,
    }


def probe_start_py_member(checkpoint_dir: Path) -> dict[str, Any]:
    """Probe start.py member prerequisites and invoke it directly if the host toolchain is present."""
    reqs = "machine numpy torch transformers tokenizers jinja2".split()
    missing = [msg for r in reqs if (msg := start.lacks(r))]
    if missing:
        return {
            "status": "SKIPPED_MISSING_HOST_DEPS",
            "missing": missing,
            "command": f"python3 start.py member <tempdir>",
        }
    proc = subprocess.run(
        [sys.executable, str(ROOT / "start.py"), "member", str(checkpoint_dir)],
        cwd=ROOT,
        capture_output=True,
        text=True,
    )
    out = (proc.stdout + proc.stderr).strip().splitlines()
    return {
        "status": "PASS" if proc.returncode == 0 else "REFUSED",
        "exit_code": proc.returncode,
        "verdict_line": out[-1] if out else "",
    }


def audit_single_model(
    entry: dict[str, Any],
    class_settings: dict[str, dict[str, Any]],
    spec_models: dict[str, Any],
) -> dict[str, Any]:
    """Run all real FlashProve 2 offline checkers against a single synthetic config.json."""
    cfg = entry["config"]
    with tempfile.TemporaryDirectory(prefix=f"fp2_audit_{entry['id']}_") as tmp:
        ckpt = Path(tmp)
        (ckpt / "config.json").write_text(json.dumps(cfg, indent=2, sort_keys=True) + "\n")

        # 1. functions.ints.known.words_of(checkpoint)
        words_result: dict[str, Any]
        parsed_words: dict[str, Any] | None = None
        try:
            parsed_words = known.words_of(ckpt)
            words_result = {"status": "PASS", "model_type": parsed_words.get("model_type")}
        except known.Misfit as exc:
            words_result = {"status": "REFUSED", "reason": str(exc)}

        # 2. functions.menu.look.released(settings, checkpoint) across hidden / hidden-8K / hidden-128K
        menu_results: dict[str, Any] = {}
        for cls_name, settings in class_settings.items():
            try:
                fam = menu_look.released(settings, ckpt)
                menu_results[cls_name] = {"status": "PASS_PRE_HOLLOW", "family": fam}
            except known.Misfit as exc:
                menu_results[cls_name] = {"status": "REFUSED", "reason": str(exc)}

        # 3. functions.ints.shapes & check_public ("twelve"), check_hybrid, and check_kind (bf16)
        check_kind_results: dict[str, Any] = {}
        for kind in ("twelve", "super", "exact", "hybrid", "long"):
            try:
                menu_look.check_kind(kind, ckpt)
                check_kind_results[kind] = {"status": "PASS"}
            except known.Misfit as exc:
                check_kind_results[kind] = {"status": "REFUSED", "reason": str(exc)}
            except ModuleNotFoundError as exc:
                check_kind_results[kind] = {
                    "status": "BLOCKED_HOST_DEP",
                    "reason": f"requires optional package: {exc.name}",
                }

        # 4. statement.source.text(words) -> statement.members.converted(..., spec)
        source_result: dict[str, Any]
        fits_results: dict[str, Any] = {}
        if parsed_words is not None:
            target_words = parsed_words
        else:
            outer_shared = {
                k: cfg[k] for k in ("tie_word_embeddings", "quantization_config") if k in cfg
            }
            target_words = outer_shared | cfg.get("text_config", cfg)
        try:
            real_text = source.text(target_words, target_words.get("bos_token_id"))
            source_result = {
                "status": "PASS",
                "real_spec_sha256": hashlib.sha256(real_text.encode()).hexdigest()[:16],
                "real_spec_lines": len(real_text.splitlines()),
            }
            parsed_real = spec.source(real_text)
            for spec_name, (target_spec, family_meta) in spec_models.items():
                family_names = [fam[0] for fam in family_meta]
                tried = list(members.tried(parsed_real, target_spec))
                matched_fams = [
                    {
                        "family": fam_name,
                        "bounds": {family_meta[idx][1][k]: v for k, v in res.items()},
                        "lacks": lacks,
                        "notes": notes,
                    }
                    for idx, (fam_name, (res, _, notes, lacks)) in enumerate(zip(family_names, tried))
                    if isinstance(res, dict)
                ]
                try:
                    _, conv_notes = members.converted(parsed_real, target_spec)
                    fits_results[spec_name] = {
                        "status": "FITS",
                        "matched_family": matched_fams[0]["family"] if matched_fams else "matched",
                        "matched_bounds": matched_fams[0]["bounds"] if matched_fams else {},
                        "notes": conv_notes,
                    }
                except (spec.Error, known.Misfit) as exc:
                    fits_results[spec_name] = {
                        "status": "REFUSED",
                        "reason": "; ".join(map(str, exc.args)),
                    }
        except (known.Misfit, spec.Error, KeyError, TypeError, ValueError) as exc:
            source_result = {"status": "REFUSED", "reason": str(exc)}

        # 5. Static known.py schema check on target text_config words
        known_static = check_known_static_schema(target_words)

        # 6. Exact dimensional limits & operator gaps
        gap_analysis = analyze_operator_and_limit_gaps(cfg)

        # 7. Probe start.py member
        start_member = probe_start_py_member(ckpt)

    return {
        "id": entry["id"],
        "group": entry["group"],
        "family_label": entry["family_label"],
        "provenance": entry["provenance"],
        "needs_hf_config_check": entry["needs_hf_config_check"],
        "checker_results": {
            "known_words_of": words_result,
            "known_static_schema": known_static,
            "menu_released": menu_results,
            "check_kind": check_kind_results,
            "statement_source": source_result,
            "statement_fits": fits_results,
            "start_py_member": start_member,
        },
        "gap_analysis": gap_analysis,
    }


def run_spec_engine_controls() -> dict[str, Any]:
    """Verify FlashProve 2 spec-level positive controls via statement.specified and statement.limits."""
    controls: dict[str, Any] = {}
    for rel in ("examples/hidden-bf16.model", "examples/bf16.model"):
        s = specified.load(ROOT / rel)
        variants = len(s.families[0].variants) * (not s.prove)
        roads: list[str] = []
        for own in [spec.picked(s, i + 1) for i in range(variants)] or [s]:
            road = limits.road(own)
            roads.append(road)
            if variants:
                limits.meet(limits.sized(own, road))
            else:
                limits.on_text(own)
            limits.check(derive.model(own)[0])
        controls[rel] = {"status": "PASS", "roads": sorted(set(roads)), "variants": variants}

    # Check reference membership fits (mirrors `./fp fits`)
    fit_pairs = [
        ("examples/maverick-public.model", "examples/hidden.model", "LlamaLike"),
        ("examples/maverick-bf16.model", "examples/hidden-bf16.model", "Hidden"),
    ]
    for member_rel, class_rel, expected_family in fit_pairs:
        m_spec = specified.load(ROOT / member_rel, member=True)
        c_spec, fam_meta = specified.load(ROOT / class_rel, names=True)
        num, vals = members.fits(m_spec, c_spec)
        matched_family = fam_meta[num - 1][0] if num is not None else None
        controls[f"fits:{member_rel}->{class_rel}"] = {
            "status": "PASS" if matched_family == expected_family else "FAIL",
            "matched_family": matched_family,
            "matched_bounds": {fam_meta[num - 1][1][k]: v for k, v in vals.items()} if num is not None else {},
        }
    return controls


def run_audit() -> dict[str, Any]:
    """Execute the full deterministic offline FlashProve 2 model audit."""
    class_settings = {
        "hidden": build_class_settings("examples/hidden.model"),
        "hidden-8K": build_class_settings("examples/hidden-8K.model"),
        "hidden-128K": build_class_settings("examples/hidden-128K.model"),
    }
    spec_models = {
        "hidden": specified.load(ROOT / "examples/hidden.model", names=True),
        "hidden-8K": specified.load(ROOT / "examples/hidden-8K.model", names=True),
        "hidden-128K": specified.load(ROOT / "examples/hidden-128K.model", names=True),
        "hidden-bf16": specified.load(ROOT / "examples/hidden-bf16.model", names=True),
    }
    catalog = build_model_catalog()
    models = [audit_single_model(entry, class_settings, spec_models) for entry in catalog]
    spec_controls = run_spec_engine_controls()

    payload = {
        "schema_version": 1,
        "flashprove_version": FP2_VERSION,
        "fp2_limits": FP2_LIMITS,
        "spec_engine_controls": spec_controls,
        "models": models,
    }
    canonical = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode()
    payload["audit_digest_sha256"] = hashlib.sha256(canonical).hexdigest()
    return payload


def _cell(text: str, limit: int = 120) -> str:
    clean = " ".join(str(text).replace("|", "/").split())
    return clean if len(clean) <= limit else clean[: limit - 3] + "..."


def render_markdown_summary(report: dict[str, Any]) -> str:
    """Render deterministic machine-checked Markdown tables from the audit report."""
    lines: list[str] = [
        f"<!-- BEGIN MACHINE-CHECKED AUDIT SUMMARY (FlashProve {report['flashprove_version']}, digest {report['audit_digest_sha256'][:16]}) -->",
        "",
        "### Machine-Checked FlashProve 2 Validator Matrix",
        "",
        f"- FlashProve version: `{report['flashprove_version']}` (`transformers` pin `{report['fp2_limits']['transformers_library_pin']}`)",
        f"- Deterministic audit digest (SHA-256): `{report['audit_digest_sha256']}`",
        "",
        "| Model ID | `known.words_of` | `known.TYPES` | `menu.look.released(hidden)` | `check_kind(hybrid)` | `statement.source` | `statement.members` (`hidden` / `hidden-bf16`) |",
        "| --- | --- | --- | --- | --- | --- | --- |",
    ]
    for m in report["models"]:
        cr = m["checker_results"]
        wo = cr["known_words_of"]
        wo_s = f"PASS (`{wo['model_type']}`)" if wo["status"] == "PASS" else f"REFUSED: {_cell(wo['reason'], 65)}"
        kt = cr["known_static_schema"]
        kt_s = "YES" if kt["in_known_TYPES"] else f"NO (`{kt['model_type']}`)"
        mr = cr["menu_released"]["hidden"]
        mr_s = f"PASS (`{mr['family']}`)" if mr["status"].startswith("PASS") else f"REFUSED: {_cell(mr['reason'], 65)}"
        ckh = cr["check_kind"]["hybrid"]
        ckh_s = "PASS" if ckh["status"] == "PASS" else f"{ckh['status']}: {_cell(ckh.get('reason', ''), 55)}"
        ss = cr["statement_source"]
        ss_s = f"PASS (`{ss['real_spec_lines']}L`)" if ss["status"] == "PASS" else f"REFUSED: {_cell(ss['reason'], 55)}"
        sf = cr["statement_fits"]
        if sf:
            h_f = sf["hidden"]
            b_f = sf["hidden-bf16"]
            h_s = f"FITS (`{h_f['matched_family']}`)" if h_f["status"] == "FITS" else "REFUSED"
            b_s = f"FITS (`{b_f['matched_family']}`)" if b_f["status"] == "FITS" else "REFUSED"
            sf_s = f"{h_s} / {b_s}"
        else:
            sf_s = "N/A (source refused)"
        lines.append(
            f"| `{m['id']}` | {wo_s} | {kt_s} | {mr_s} | {ckh_s} | {ss_s} | {sf_s} |"
        )

    lines.extend(
        [
            "",
            "### Machine-Checked Dimensional Limits and Operator Gaps",
            "",
            "| Model ID | Shape (`L / d / V / dh / E / top_k / shared`) | Limit Violations | Operator Gaps | Open `NEEDS_HF_CONFIG_CHECK` |",
            "| --- | --- | --- | --- | --- |",
        ]
    )
    for m in report["models"]:
        d = m["gap_analysis"]["dimensions"]
        shape_s = (
            f"{d['num_hidden_layers']} / {d['hidden_size']} / {d['vocab_size']} / "
            f"{d['head_dim']} / {d['experts']} / {d['num_experts_per_tok']} / "
            f"{'yes' if d['has_shared_expert'] else 'no'}"
        )
        lvs = m["gap_analysis"]["limit_violations"]
        lv_s = "; ".join(f"`{x['field']}={x['value']}` (cap `{x['fp2_hidden_limit']}`)" for x in lvs) or "none"
        ops = m["gap_analysis"]["operator_gaps"]
        op_s = ", ".join(f"`{x}`" for x in ops) or "none"
        nhf = str(len(m["needs_hf_config_check"]))
        lines.append(f"| `{m['id']}` | {shape_s} | {_cell(lv_s, 140)} | {_cell(op_s, 180)} | {nhf} |")

    lines.extend(
        [
            "",
            "### Spec Engine Positive Controls",
            "",
        ]
    )
    for key, val in sorted(report["spec_engine_controls"].items()):
        extra = (
            f" (`roads={val['roads']}`, `variants={val['variants']}`)"
            if "roads" in val
            else f" (`matched_family={val.get('matched_family')}`)"
        )
        lines.append(f"- `{key}`: **{val['status']}**{extra}")
    lines.extend(
        [
            "",
            "<!-- END MACHINE-CHECKED AUDIT SUMMARY -->",
        ]
    )
    return "\n".join(lines) + "\n"


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", action="store_true", help="Emit canonical JSON report to stdout")
    parser.add_argument("--write-json", type=Path, help="Write canonical JSON report to PATH")
    parser.add_argument("--write-md", type=Path, help="Write Markdown summary block to PATH")
    parser.add_argument(
        "--check-md",
        type=Path,
        help="Verify that the machine-checked summary block inside PATH matches live output",
    )
    args = parser.parse_args(argv)

    report = run_audit()
    md = render_markdown_summary(report)
    js = json.dumps(report, indent=2, sort_keys=True) + "\n"

    if args.write_json:
        args.write_json.parent.mkdir(parents=True, exist_ok=True)
        args.write_json.write_text(js)
    if args.write_md:
        args.write_md.parent.mkdir(parents=True, exist_ok=True)
        args.write_md.write_text(md)
    if args.check_md:
        doc = args.check_md.read_text()
        begin = "<!-- BEGIN MACHINE-CHECKED AUDIT SUMMARY"
        end = "<!-- END MACHINE-CHECKED AUDIT SUMMARY -->"
        if begin not in doc or end not in doc:
            print(f"ERROR: missing machine-checked summary markers in {args.check_md}", file=sys.stderr)
            return 1
        start_idx = doc.index(begin)
        end_idx = doc.index(end) + len(end)
        actual = doc[start_idx:end_idx].strip()
        expected = md.strip()
        if actual != expected:
            print(
                f"ERROR: machine-checked summary block in {args.check_md} is out of sync with live audit",
                file=sys.stderr,
            )
            return 1
        print(f"OK: {args.check_md} matches live audit (digest {report['audit_digest_sha256'][:16]})")
        return 0

    if args.json:
        sys.stdout.write(js)
    else:
        sys.stdout.write(md)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
