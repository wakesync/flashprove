# FlashProve 2 (v0.20.0) Architecture Audit and Formal Extension Plan

Status: Phase 1 offline deterministic audit for `wakesync/flashprove#326` (`fp2-track6`).
Target model families: **DeepSeek v4.1 Flash**, **GLM 5.3 Flash**, and **Qwen4** (with architectural baselines DeepSeek-V3, GLM-4.5 MoE, and Qwen3.8-27B, plus verified FlashProve 2 positive controls).

Reproduce every machine-checked result offline (zero weights, zero GPU):

```bash
python3 scripts/audit_fp2_models.py
python3 scripts/audit_fp2_models.py --json
python3 scripts/audit_fp2_models.py --check-md docs/FP2_MODEL_EXTENSION_AUDIT.md
pytest tests/test_audit_fp2_models.py
```

## 1. Methodology and Provenance

Every refusal and pass in Section 2 is machine-generated directly by FlashProve 2 (`v0.20.0`) validator code paths executed against synthetic `config.json` directories in isolated temporary folders:

- `functions.ints.known.words_of` and static allowlist inspection against `known.TYPES`, `known.ALIAS`, `known.WRAPPERS`, `known.READ`, `known.ONLY`, `known.SAID`, `known.OWN`, `known.ROPES`, and `known.CURVES`
- `functions.menu.look.released` across class settings derived directly from `examples/hidden.model`, `examples/hidden-8K.model`, and `examples/hidden-128K.model` via `statement.derive.walked` and `functions.menu.host.shaped`
- `functions.menu.look.check_kind` across `twelve` (`int_transformer`), `super` (`int_hybrid`), `exact` (`bf16`), `hybrid` (`hidden-bf16`), and `long` (`long-bf16`)
- `statement.source.text` followed by `statement.members.converted` against `examples/hidden.model`, `examples/hidden-8K.model`, `examples/hidden-128K.model`, and `examples/hidden-bf16.model`
- `statement.limits.on_text` and `statement.members.fits` spec-engine controls (`examples/hidden-bf16.model`, `examples/bf16.model`, `examples/maverick-public.model`, `examples/maverick-bf16.model`)
- Exact dimensional limit comparisons imported live from `functions.menu.takes`, `functions.ints.settings`, `functions.menu.hybrid`, `functions.exact.takes`, `functions.hybrid.takes`, and `statement.limits`

Pinned target configs are sourced from repository-archived HuggingFace snapshots on branch `legacy/v0.16.0`:

- **DeepSeek v4.1 Flash:** `legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/sources/deepseek-v4.1-flash-config.json` (HF revision `314113f8a7dadb388215396ba5fbee2c610a04d6`, SHA-256 `8be45ce0476004a3f529fd896115a4a2e800a129ad2d3ec05b16050f52e21879`)
- **GLM 5.3 Flash:** `legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/sources/glm-5.3-flash-config.json` (HF revision `46a050bec13002ad29ee795c16e61cf4fa3c4a9c`, SHA-256 `bb8f01c42cb92a52ca72e65afb4d5bd8d11aef083cd210e8de25dfb904f23e9f`)
- **Qwen4-35B-A3B:** `legacy/v0.16.0:experiments/20261207-293-qwen4-contract-qsa/inputs/config.json` (HF revision `849378c8db0d4537b7c6731738147378729d8920`, Transformers revision `a8007138aa16822b56ed839c3dfbc0e578250328`, index SHA-256 `0e83dee470bca51ebfd44394ac57cd7136e3ce497660af7c47c171348242e947`, plus component studies in `#293`, `#296`, and `#306`)
- **Qwen3.8-27B (dense hybrid baseline):** `legacy/v0.16.0:experiments/20261103-11-qwen38-27b-feasibility/sources/qwen3.8-27b-config.json` (HF revision `1d4bf0f2ff6012fd82039f2fa52739d0dd7c60c0`, SHA-256 `191e0af232104ed8b65258cf3fb2b842e288008baca7633c11b82a1ac7203aab`)

Note on `start.py member`: `start.py member CHECKPOINT` enforces `torch`, `transformers` (`4.57.x`), `tokenizers`, and `jinja2` before invoking `run/member.py`. When those packages are absent on a CPU-only audit host, `scripts/audit_fp2_models.py` records `SKIPPED_MISSING_HOST_DEPS` honestly and invokes the exact underlying FlashProve 2 checker modules directly. When those packages are installed, the script executes `start.py member` end-to-end as well.

## 2. Machine-Checked Audit Output

<!-- BEGIN MACHINE-CHECKED AUDIT SUMMARY (FlashProve 0.20.0, digest f433af6f18a7f73b) -->

### Machine-Checked FlashProve 2 Validator Matrix

- FlashProve version: `0.20.0` (`transformers` pin `4.57`)
- Deterministic audit digest (SHA-256): `f433af6f18a7f73b9e2d1818615efcfbcea5c2f67b10142883e93f2de9481f97`

| Model ID | `known.words_of` | `known.TYPES` | `menu.look.released(hidden)` | `check_kind(hybrid)` | `statement.source` | `statement.members` (`hidden` / `hidden-bf16`) |
| --- | --- | --- | --- | --- | --- | --- |
| `control_llama4_maverick_toy` | PASS (`llama4_text`) | YES | PASS (`ints`) | PASS | PASS (`12L`) | FITS (`LlamaLike`) / FITS (`Hidden`) |
| `control_nemotron_super_toy` | PASS (`nemotron_h`) | NO (`nemotron_h`) | PASS (`super`) | PASS | PASS (`11L`) | FITS (`NemotronLike`) / FITS (`Hidden`) |
| `control_mixtral_toy` | PASS (`mixtral`) | YES | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | PASS (`10L`) | FITS (`General`) / REFUSED |
| `deepseek_v41_flash_wrapped` | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | NO (`deepseek_v41_text`) | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | REFUSED: of the types that wrap a language model only gemma4,... | REFUSED: no source text is written for the type deepseek_v41_... | N/A (source refused) |
| `deepseek_v41_flash_text_bf16` | PASS (`deepseek_v41_text`) | NO (`deepseek_v41_text`) | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type deepseek_v41_... | N/A (source refused) |
| `deepseek_v3_baseline` | PASS (`deepseek_v3`) | NO (`deepseek_v3`) | REFUSED: the model needs 61 layers, and the class has 48 | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type deepseek_v3, ... | N/A (source refused) |
| `deepseek_reduced_toy` | PASS (`mixtral`) | YES | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | PASS (`9L`) | FITS (`General`) / REFUSED |
| `glm_53_flash_wrapped` | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | NO (`glm5_next_text`) | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | REFUSED: of the types that wrap a language model only gemma4,... | REFUSED: no source text is written for the type glm5_next_tex... | N/A (source refused) |
| `glm_53_flash_text_bf16` | PASS (`glm5_next_text`) | NO (`glm5_next_text`) | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type glm5_next_tex... | N/A (source refused) |
| `glm_45_moe_baseline` | PASS (`glm4_moe`) | NO (`glm4_moe`) | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type glm4_moe, onl... | N/A (source refused) |
| `glm_reduced_toy` | PASS (`mixtral`) | YES | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | PASS (`9L`) | FITS (`General`) / REFUSED |
| `qwen4_35b_a3b_wrapped` | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | NO (`qwen4_moe_text`) | REFUSED: of the types that wrap a language model only gemma4, llama4, m... | REFUSED: of the types that wrap a language model only gemma4,... | REFUSED: no source text is written for the type qwen4_moe_tex... | N/A (source refused) |
| `qwen4_35b_a3b_text` | PASS (`qwen4_moe_text`) | NO (`qwen4_moe_text`) | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type qwen4_moe_tex... | N/A (source refused) |
| `qwen38_27b_text` | PASS (`qwen3_5_text`) | NO (`qwen3_5_text`) | REFUSED: the model needs 64 layers, and the class has 48 | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | REFUSED: no source text is written for the type qwen3_5_text,... | N/A (source refused) |
| `qwen4_reduced_toy` | PASS (`mixtral`) | YES | PASS (`wide`) | REFUSED: bf16 takes the types llama4_text and nemotron_h and,... | PASS (`9L`) | FITS (`General`) / REFUSED |

### Machine-Checked Dimensional Limits and Operator Gaps

| Model ID | Shape (`L / d / V / dh / E / top_k / shared`) | Limit Violations | Operator Gaps | Open `NEEDS_HF_CONFIG_CHECK` |
| --- | --- | --- | --- | --- |
| `control_llama4_maverick_toy` | 4 / 2048 / 131072 / 128 / 32 / 1 / yes | none | none | 0 |
| `control_nemotron_super_toy` | 4 / 2048 / 131072 / 128 / 64 / 4 / yes | none | none | 0 |
| `control_mixtral_toy` | 4 / 2048 / 32768 / 128 / 8 / 2 / no | none | none | 0 |
| `deepseek_v41_flash_wrapped` | 40 / 5120 / 129280 / 512 / 384 / 6 / yes | `head_dim=512` (cap `256`); `wide_128_head_slots=256` (cap `128`); `experts=384` (cap `256`); `sliding_window=128` (cap `>=1024`); `rms_n... | `multimodal_wrapper:deepseek_v41`, `quantized_weights:fp8+fp4`, `shared_expert_with_multi_topk(top_k=6,gated_silu)`, `router_scoring:sqrtsoftplus`, `router_selection:noaux_tc_bi... | 4 |
| `deepseek_v41_flash_text_bf16` | 40 / 5120 / 129280 / 512 / 384 / 6 / yes | `head_dim=512` (cap `256`); `wide_128_head_slots=256` (cap `128`); `experts=384` (cap `256`); `sliding_window=128` (cap `>=1024`); `rms_n... | `shared_expert_with_multi_topk(top_k=6,gated_silu)`, `router_scoring:sqrtsoftplus`, `router_selection:noaux_tc_bias_renorm`, `attention:mla_low_rank_qkv_o`, `mlp:swiglu_limit(10... | 2 |
| `deepseek_v3_baseline` | 61 / 7168 / 129280 / 192 / 256 / 8 / yes | `num_hidden_layers=61` (cap `48`); `hidden_size=7168` (cap `5632`); `head_dim=192` (cap `128`); `wide_128_head_slots=256` (cap `128`) | `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `router_selection:noaux_tc_bias_renorm`, `attention:mla_low_rank_qkv_o` | 2 |
| `deepseek_reduced_toy` | 4 / 2048 / 129280 / 128 / 32 / 6 / no | none | none | 0 |
| `glm_53_flash_wrapped` | 45 / 4096 / 154880 / 256 / 288 / 8 / yes | `head_dim=256` (cap `128`); `experts=288` (cap `256`) | `multimodal_wrapper:glm5_next`, `quantized_weights:fp8`, `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `router_selection:noaux_tc_bias_renorm`, `attention:mla_low_rank_qk... | 4 |
| `glm_53_flash_text_bf16` | 45 / 4096 / 154880 / 256 / 288 / 8 / yes | `head_dim=256` (cap `128`); `experts=288` (cap `256`) | `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `router_selection:noaux_tc_bias_renorm`, `attention:mla_low_rank_qkv_o`, `mlp:swiglu_limit(10.0)`, `recurrence:kda_channel_d... | 2 |
| `glm_45_moe_baseline` | 46 / 4096 / 151552 / 128 / 128 / 8 / yes | none | `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `attention:qk_norm_outside_known_types` | 2 |
| `glm_reduced_toy` | 4 / 2048 / 154880 / 128 / 32 / 8 / no | none | none | 0 |
| `qwen4_35b_a3b_wrapped` | 40 / 2048 / 248320 / 256 / 256 / 8 / yes | `head_dim=256` (cap `128`) | `multimodal_wrapper:qwen4_moe`, `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `attention:output_gate(sigmoid)`, `recurrence:gated_deltanet_linear_attention`, `residual:mu... | 3 |
| `qwen4_35b_a3b_text` | 40 / 2048 / 248320 / 256 / 256 / 8 / yes | `head_dim=256` (cap `128`) | `shared_expert_with_multi_topk(top_k=8,gated_silu)`, `attention:output_gate(sigmoid)`, `recurrence:gated_deltanet_linear_attention`, `residual:multi_stream_hc(streams=4)`, `atte... | 2 |
| `qwen38_27b_text` | 64 / 5120 / 248320 / 256 / 0 / 0 / no | `num_hidden_layers=64` (cap `48`); `head_dim=256` (cap `128`) | `attention:output_gate(swish)`, `recurrence:gated_deltanet_linear_attention`, `positional:mrope_partial_rotary` | 1 |
| `qwen4_reduced_toy` | 4 / 2048 / 248320 / 128 / 32 / 8 / no | none | none | 0 |

### Spec Engine Positive Controls

- `examples/bf16.model`: **PASS** (`roads=['exact', 'far']`, `variants=2`)
- `examples/hidden-bf16.model`: **PASS** (`roads=['hybrid']`, `variants=0`)
- `fits:examples/maverick-bf16.model->examples/hidden-bf16.model`: **PASS** (`matched_family=Hidden`)
- `fits:examples/maverick-public.model->examples/hidden.model`: **PASS** (`matched_family=LlamaLike`)

<!-- END MACHINE-CHECKED AUDIT SUMMARY -->

## 3. What Changed Between Legacy v0.16.0 and FlashProve 2 (v0.20.0)

1. **Legacy `block_log` 18-vs-17 conflict is gone:** In legacy `v0.16.0` (`#293`), `Qwen4-35B-A3B` hit an impossible shared `block_log` constraint (`log2_up(248320) = 18` vs `log2_up(512) + log2_up(256) = 17`). FlashProve 2 (`v0.20.0`) decouples vocabulary width (`vocab = 262144`) from tiled weight trees, so `qwen4_reduced_toy` (`V=248320`, `intermediate=512`, `top_k=8`) already passes `statement.members.converted` against `examples/hidden.model` (`General`).
2. **Outer envelope already fits all three Flash/A3B targets:** Unlike DeepSeek-V3 (`61L`, `d=7168`) and Qwen3.8-27B (`64L`), all three target Flash/A3B architectures sit inside `examples/hidden.model`'s outer `(L <= 48, d_model <= 5632, vocab <= 262144)` envelope:
   - DeepSeek v4.1 Flash: `40L`, `d=5120`, `V=129280`
   - GLM 5.3 Flash: `45L`, `d=4096`, `V=154880`
   - Qwen4-35B-A3B: `40L`, `d=2048`, `V=248320`
3. **Existing `int_general` (`wide`) and `int_hybrid` (`super`) cover half the gap already, just in separate families:**
   - `int_general` supports multi-top-k gated SiLU MoE (`top_k <= 8`, `experts <= 256`), `head_dim <= 256` (via paired 128-dim head slots up to 128), `q_norm`/`k_norm`, and `sliding_window >= 1024`, but has no shared expert alongside `top_k > 1`.
   - `int_hybrid` (`super`) and `hidden-bf16` support multi-top-k MoE (`top_k <= 24`, `experts <= 512`) WITH a shared expert, sigmoid router, `selection_bias`, and `normalize = chosen`, plus a bucket-walk recurrent scan (`Mamba2`), but are locked to `nemotron_h` (`relu2` + `latent = 1024`).
   - `functions/gained` (experimental, no spec or Lean coverage yet) already demonstrates `head_dim <= 512`, per-channel residual `keep`/`gain`, post-block output norms, and piecewise `tanh` logit caps for Gemma 4.

## 4. Blocker-by-Blocker Matrix by Model Family

Every blocker below is categorized into three mutually exclusive tiers:
- **[A] Confirmed by FP2 Checker:** directly emitted by FlashProve 2 code paths in Section 2.
- **[B] Architecture-Level Operator Gap:** verified from pinned config keys and upstream FlashProve 2 circuit definitions (`spec/MODELS.md`, `statement/catalog.txt`, `functions/*/FUNCTION.md`).
- **[C] Open Parameter Check (`NEEDS_HF_CONFIG_CHECK`):** requires live HuggingFace checkpoint/tokenizer/shard-header verification before conversion.

### 4.1 DeepSeek v4.1 Flash (and DeepSeek-V3 Baseline)

- **[A] Confirmed by FP2 Checker:**
  - `known.words_of`: refuses multimodal wrapper `deepseek_v41` (`of the types that wrap a language model only gemma4, llama4, mistral3 are read`).
  - `known.TYPES` / `known.config_of`: refuses `deepseek_v41_text` and `deepseek_v3` (not in the 28 listed types; `known.LIBRARY = "4.57"` vs pinned `transformers_version: "5.6.0"`).
  - `known.ONLY["quantization_config"]`: refuses pinned FP8 + FP4 expert quantization (`quant_method: "fp8"`, `expert_dtype: "fp4"`).
  - `statement.source.text`: refuses `deepseek_v41_text` and `deepseek_v3` (`no source text is written for the type ...`).
  - `menu.look.check_kind(exact|hybrid|long|twelve|super)`: refuses all five roads.
  - `menu.look.released(hidden)`: refuses `deepseek_v3_baseline` on depth (`the model needs 61 layers, and the class has 48`); `deepseek_v41_flash_text_bf16` passes the coarse outer envelope (`40L`, `d=5120`, `V=129280`) and falls into `wide` where `head_dim=512` (`> 256`), `64 * 4 = 256` 128-dim head slots (`> 128`), `experts=384` (`> 256`), `sliding_window=128` (`< 1024`), and `rms_norm_eps=1e-20` violate hard caps.
  - Stripped control `deepseek_reduced_toy` (`mixtral`, `top_k=6`, no MLA/shared/mHC/Engram/FP8) passes `known.words_of`, `menu.look.released(hidden)` (`wide`), `statement.source`, and `statement.members` (`General`).
- **[B] Architecture-Level Operator Gaps:**
  - Shared expert (`n_shared_experts: 1`) alongside `top_k=6` routed experts (`n_routed_experts: 384`), `scoring_func: "sqrtsoftplus"`, `topk_method: "noaux_tc"`, `norm_topk_prob: true`, `routed_scaling_factor: 1.5`, and `swiglu_limit: 10.0`.
  - Low-rank MLA / compressed attention (`q_lora_rank: 1280`, `o_lora_rank: 1024`, `o_groups: 8`, `num_key_value_heads: 1`, `head_dim: 512`, `qk_rope_head_dim: 64`, `sliding_window: 128`).
  - Sparse / compressed KV indexing (`compress_ratios`, `kv_source_layer_ids`, `index_source_layer_ids`, `index_topk: 512`, `candidate_topk_blocks: 2048`).
  - 4-stream manifold-constrained Hyper-Connections (`hc_mult: 4`, `hc_sinkhorn_iters: 20`, `hc_eps: 1e-6`).
  - Engram n-gram lexical memory tables (`engram_layer_ids: [1, 14]`, `engram_num_embeddings: ~384M`, `engram_max_ngram_size: 4`).
  - MTP / DSpark speculative heads (`num_nextn_predict_layers: 3`, `dspark_*`; excluded from single-token decoder proof, must be ignored safely like `ASIDE`).
- **[C] `NEEDS_HF_CONFIG_CHECK`:**
  - Availability of an unquantized BF16 text release (pinned config is FP8/FP4).
  - Live `tokenizer.json` and `chat_template.jinja` check under `run/text.py`.
  - `model.safetensors.index.json` exact tensor names and dtypes (not archived in `legacy/v0.16.0`).
  - Explicit shared-expert intermediate size and dense-vs-MoE first-k layer split.

### 4.2 GLM 5.3 Flash (and GLM-4.5 MoE Baseline)

- **[A] Confirmed by FP2 Checker:**
  - `known.words_of`: refuses multimodal wrapper `glm5_next`.
  - `known.TYPES` / `known.config_of`: refuses `glm5_next_text` and `glm4_moe` (pinned `transformers_version: "5.16.0"` vs `4.57`).
  - `known.ONLY["quantization_config"]`: refuses pinned FP8 block-128 quantization.
  - `known.py` `layer_types` check: refuses `linear_attention` and `deepseek_sparse_attention`.
  - `statement.source.text` and `menu.look.check_kind`: refuse both `glm5_next_text` and `glm4_moe`.
  - Outer envelope: `glm_53_flash_text_bf16` (`45L`, `d=4096`, `V=154880`) and `glm_45_moe_baseline` (`46L`, `d=4096`, `V=151552`) both fit `hidden`'s outer `(L <= 48, d <= 5632, V <= 262144)` envelope, while `glm_53_flash` hits `experts=288` (`> 256` in `int_general`) and `qk_head_dim=v_head_dim=256` (`> 128` base head dim; `64 * 2 = 128` sits right at `int_general`'s 128-slot cap).
  - Stripped control `glm_reduced_toy` (`mixtral`, `top_k=8`, no KDA/MLA/shared/mHC/FP8) passes `statement.members` (`General`).
- **[B] Architecture-Level Operator Gaps:**
  - Shared expert (`n_shared_experts: 1`) alongside `top_k=8` routed experts (`n_routed_experts: 288`), sigmoid + `noaux_tc` bias + renorm + `routed_scaling_factor: 2.5`, `first_k_dense_replace: 3`, `swiglu_limit: 10.0`.
  - Kimi Delta Attention (KDA) channel-wise decay linear recurrence on 34/45 layers (`linear_attn_config: 64 heads x 128 dim`, `short_conv_kernel_size: 4`, `gate_lower_bound: -5.0`; micro-slice arithmetic studied in `legacy/v0.16.0:research/operators/glm_kda_fixedpoint`).
  - Sparse MLA attention on 11/45 layers (`q_lora_rank: 1536`, `kv_lora_rank: 512`, `qk_nope_head_dim: 256`, `v_head_dim: 256`, `mla_use_nope: true`) with DeepSeek Sparse Attention indexer (`index_n_heads: 32`, `index_head_dim: 128`, `index_topk: 2048`, `index_kpool: 4`).
  - 4-stream mHC residual mixing (`mhc: true`, `hc_mult: 4`, `hc_sinkhorn_iters: 20`).
- **[C] `NEEDS_HF_CONFIG_CHECK`:**
  - Availability of an unquantized BF16 checkpoint alongside the FP8 release.
  - Live `tokenizer.json` and `chat_template.jinja` check under `run/text.py`.
  - `model.safetensors.index.json` exact tensor names and dtypes (not archived in `legacy/v0.16.0`).
  - Exact shared-expert intermediate size and GLM-4.5-Air live HF config verification.

### 4.3 Qwen4-35B-A3B (and Qwen3.8-27B Dense Hybrid Baseline)

- **[A] Confirmed by FP2 Checker:**
  - `known.words_of`: refuses multimodal wrapper `qwen4_moe`.
  - `known.TYPES` / `known.config_of`: refuses `qwen4_moe_text` and `qwen3_5_text` (pinned `transformers_version: "5.26.0.dev0"` / `"5.8.0.dev0"` vs `4.57`).
  - `known.py` `layer_types` check: refuses `linear_attention`.
  - `statement.source.text` and `menu.look.check_kind`: refuse both `qwen4_moe_text` and `qwen3_5_text`.
  - Outer envelope: `qwen4_35b_a3b_text` (`40L`, `d=2048`, `V=248320`, `E=256`, `top_k=8`, `16 * 2 = 32` 128-dim head slots, **unquantized BF16**) fits ALL outer dimensional caps of `int_general` (`hidden`), whereas `qwen38_27b_text` (`64L`) is refused on layer count (`64 > 48`).
  - Stripped control `qwen4_reduced_toy` (`mixtral`, `V=248320`, `d=2048`, `fe=512`, `top_k=8`) passes `known.words_of`, `menu.look.released(hidden)` (`wide`), `statement.source`, and `statement.members` (`General`).
- **[B] Architecture-Level Operator Gaps (backed by legacy `#293`, `#296`, `#306`):**
  - Multi-top-k MoE (`num_experts: 256`, `num_experts_per_tok: 8`, softmax + renorm) WITH separately sigmoid-gated shared expert (`shared_expert_intermediate_size: 512`, `output_gate_type: "sigmoid"`). Legacy `#306` showed naive Q16 router rounding missed the 0.025 weight gate on unit-Gaussian fixtures due to BF16 logit tie collapse vs Q16 preservation; FlashProve 2's integer/bf16 specs avoid BF16-vs-int mismatch by defining exact spec semantics and checking fidelity on real weights.
  - Attention output gate (`output_gate_type: "sigmoid"` in Qwen4-35B-A3B; `attn_output_gate: true`, `output_gate_type: "swish"` in Qwen3.8-27B) + zero-centered QK-norm + partial interleaved M-RoPE (`partial_rotary_factor: 0.25`, `rope_theta: 1e7`, `head_dim: 256`).
  - Gated DeltaNet linear attention on 30/40 layers (`16` QK heads, `32` V heads, `head_dim: 128`, depthwise causal `conv1d` kernel 4, scalar-per-head exponential decay, L2-normalized Q/K).
  - 4-stream HC residual mixer (`hc_count: 4`, `hc_lowrank: 256`; legacy `#296` validated Q16 arithmetic within 0.0084 relative L2 on synthetic fixtures, 342.4M MACs/token across 81 sites).
  - QSA indexed sparse attention on 10/40 layers (`indexer_budget: 2048`, `indexer_compress_ratio: 4`; legacy `#293` proved exact causal equivalence for all `n <= 1024` under finite scores, meaning 1K-context proofs can skip dynamic sparse eviction when `n <= 1024` and bind the indexer only above 2,048 tokens).
  - Layer-1 PLE n-gram lexical embedding (`ple_layer_ids: [2]` 1-based -> `layers.1`, `ngram_size: 3`, `128` shard-split embedding pieces across files 1..11, `ple_conv_kernel_size: 4`).
- **[C] `NEEDS_HF_CONFIG_CHECK`:**
  - Safetensors binary header dtypes across all 33 shards (legacy `#293` hashed `model.safetensors.index.json` names only; `config.json` declares `bfloat16`).
  - Live `tokenizer.json` and `chat_template.jinja` check under `run/text.py` (legacy `#293` noted compatibility tokenizer adapter vs native control tokens).
  - Any additional Qwen4 checkpoints beyond `Qwen/Qwen4-35B-A3B`.

## 5. File-Level FlashProve 2 Extension Surface Map

Every new operator or model family added to FlashProve 2 must stay aligned across seven layers so that `statement/`, `reference/`, `functions/`, `plan/`, `lean/`, and `functions/versions.py` never drift:

| Missing Primitive | `functions/` (rules, converter, kernels, menu) | `statement/` & `spec/semantics/` | `reference/` & `plan/` | `lean/` & `functions/versions.py` |
| --- | --- | --- | --- | --- |
| **P0: Shared Expert + Multi-Top-K MoE (Gated SiLU, Sigmoid/Softmax + Bias + Renorm + Optional Shared Gate + `E <= 512`)** | `functions/ints/known.py`, `functions/ints/families.py`, `functions/ints/wide.py`, `functions/ints/widen.py`, `functions/ints/wide.cu`, `functions/menu/broad.py`, `functions/menu/broaden.py`, `functions/menu/takes.py`, `functions/menu/look.py`, `functions/menu/classes.py`, `functions/hybrid/experts*.py`, `functions/hybrid/experts.cu` | `statement/catalog.txt` (`TiledMLP` / `MoE` shared + shared_gate fields), `statement/source.py`, `statement/sources.py`, `statement/views.py`, `statement/narrow.py`, `statement/limits.py`, `spec/MODELS.md`, `spec/semantics/int_general.{md,json}`, `spec/semantics/bf16_mixed.{md,json}` | `reference/int_general.py`, `reference/bf16_mixed.py`, `reference/ranges/commit_proof.py`; `plan/unique.py` + `plan/forced.py` + `plan/bounds.py` on new router/shared tables | `lean/Language/{Grammar,Architecture,Codec}.lean`, `lean/KL/{EvalGeneral,EvalRangeGeneral,EvalBoundsGeneral,EvalRunGeneral,EvalBf16Mixed}.lean`; bump `VERSIONS["wide"]` / `VERSIONS["hybrid"]` and `GENERATOR` in `functions/versions.py` |
| **P1: Attention Output Gates, Sinks, Output Norms, and SwiGLU Caps** | `functions/ints/wide.py`, `functions/ints/wide.cu`, `functions/ints/families.py`, `functions/ints/known.py`, `functions/gained/{rules,gadgets,convert,attend.cu,stream.cu}` (promote tested output-norm/cap gadgets into spec-backed `wide` or `gained` family), `functions/menu/{broad,rules,ranges,takes}.py` | `statement/catalog.txt` (`Attention.out_gate`, `Attention.sink`, `MLP.clip`), `statement/views.py`, `statement/schemes.py`, `spec/MODELS.md`, `spec/semantics/int_general.{md,json}` | `reference/int_general.py`, `reference/member.py`, `reference/held.py`; `plan/unique.py`, `plan/forced.py`, `plan/audit/` | `lean/Language/Architecture.lean`, `lean/KL/{EvalGeneral,EvalGeneralFast,EvalRangeGeneral,EvalBoundsGeneral}.lean`; bump `VERSIONS["wide"]` and `GENERATOR` |
| **P2: MLA Low-Rank Q/KV/O Projections + Decoupled RoPE/NoPE + `head_dim <= 512`** | New MLA block or `Attention` mode in `functions/ints/wide.py` / `functions/menu/{broad,rules,ranges,model}.py` + `functions/ints/known.py` + `functions/ints/families.py` + `functions/exact/{families,frame,attend.cu}` (for bf16 MLA path) | `statement/catalog.txt` (`Attention` latent KV/Q/O ranks, `nope_dim`/`rope_dim`), `statement/source.py`, `statement/sources.py`, `statement/views.py`, `statement/floats.py`, `spec/semantics/{int_general,bf16}.{md,json}` | `reference/int_general.py`, `reference/bf16.py`, `reference/ranges/commit_proof.py`; `plan/unique.py`, `plan/forced.py`, `plan/bounds.py` | `lean/Language/{Grammar,Architecture,Codec}.lean`, `lean/KL/{EvalGeneral,EvalBf16,EvalBf16Blocks,EvalBoundsGeneral}.lean`; bump `VERSIONS["wide"]` / `VERSIONS["exact"]` and `GENERATOR` |
| **P3: Linear Attention Recurrence (Gated DeltaNet -> KDA) + 4-Stream HC / mHC Mixer** | New recurrent family or extension of `functions/super/{scan,steps,mamba,rules,ranges,model}.py` and `functions/hybrid/{scan,scan_folds,scan_model,rules}.py` (reusing bucket-walk state compression) + new `hc_mixer` residual table in `functions/menu/rules.py` | `statement/catalog.txt` (`DeltaNet`, `KDA`, `HCMixer` block constructors), `statement/models.py`, `statement/schemes.py`, `statement/derive.py`, `statement/views.py`, `spec/MIXED.md`, `spec/semantics/{int_hybrid,bf16_mixed}.{md,json}` | `reference/int_hybrid.py`, `reference/bf16_mixed.py`, `reference/ranges/commit_proof.py`; `plan/unique.py`, `plan/forced.py` (state transition uniqueness + fixed-point accumulator bounds) | `lean/Language/{Grammar,Architecture,Codec}.lean`, `lean/KL/{EvalHybrid,EvalHybridFast,EvalRangeHybrid,EvalBoundsHybrid,EvalBf16Mixed,Spec}.lean`; bump `VERSIONS["super"]` / `VERSIONS["hybrid"]` and `GENERATOR` |
| **P4: Sparse Indexers (QSA / DSA / CED), Lexical N-Gram Memory (PLE / Engram), Wrappers, and Quant Policy** | `functions/ints/known.py` (`WRAPPERS`, `ASIDE` for MTP/DSpark), `functions/menu/look.py`, new sparse-index selection & authenticated table lookup modules in `functions/menu/` + `prover/` CUDA kernels | `statement/catalog.txt` (`SparseIndex`, `NgramLookup`), `statement/source.py`, `spec/MODELS.md`, `spec/WEIGHTS.md` (explicit BF16-only vs FP8/FP4 dequant commitment contract) | `reference/member.py`, `reference/held.py`, `reference/opening.py`; `plan/unique.py`, `plan/forced.py`, `plan/audit/` | `lean/Language/Architecture.lean`, `lean/KL/{ArchSpec,EvalAdmits,EvalFits}.lean`; bump affected `VERSIONS[...]` and `GENERATOR` |

Note: `tests/formats.py` ties the digest of class constants to `functions/versions.py:GENERATOR`, and `tests/families.py` + `tests/broad_families.py` validate converter-to-prover agreement for every type added to `functions/ints/known.py`.

## 6. Prioritized Single-Operator PR Backlog

Ordered strictly by **cross-model leverage** divided by **formal and prover complexity**. Each PR must ship exactly one orthogonal operator surface and clear all seven acceptance gates below.

### P0: Shared Expert + Multi-Top-K Gated SiLU MoE (with Sigmoid/Softmax + Bias + Renorm + Optional Shared Scalar Gate + `E <= 512`)
- **Cross-model leverage:** 3 / 3 target families (`DeepSeek v4.1 Flash`, `GLM 5.3 Flash`, `Qwen4-35B-A3B`) plus all three predecessor baselines (`DeepSeek-V3`, `GLM-4.5-Air`, `Qwen3-MoE`).
- **Why first:** Immediately unblocks standalone MoE architectures like `GLM-4.5-Air` and `Qwen3-MoE` (and Qwen4/GLM/DeepSeek FFN blocks) without touching attention or recurrence. `int_general` already ranks up to `top_k <= 8` experts (`TiledMLP`), and `int_hybrid` already proves `selection_bias` + `normalize = chosen` + `shared` + `E <= 512`; unifying gated-SiLU `shared` (plus optional scalar sigmoid gate) into `TiledMLP` (and/or `bf16_mixed`) is the smallest high-leverage formal delta in FlashProve 2.
- **Scope guard:** Keep `sqrtsoftplus` (DeepSeek v4.1 Flash only) and `swiglu_limit` as clean follow-on curve/clamp parameters after sigmoid + softmax renorm pass Lean.

### P1: Attention Output Gates (`sigmoid` / `swish`) + Output Norms / Sinks / `qk_norm` in `int_general`
- **Cross-model leverage:** Directly unlocks `Qwen4-35B-A3B` (`output_gate_type: "sigmoid"`, QK-norm, `head_dim=256`), `Qwen3.8-27B` (`attn_output_gate: true`, `swish`), `GLM-4.5-Air` (`use_qk_norm`), and upstream refused families (`gemma3_text`, `olmo2`, `olmo3`, `exaone4`).
- **Why second:** Elementwise post-attention gating (`out * gate_act(g)` before `o_proj`) is local to the attention output table (no cross-token recurrence or KV-cache layout change), and `functions/gained` already implements normed outputs and wide heads as a template.

### P2: Multi-Head Latent Attention (MLA Low-Rank Q/KV/O + Decoupled RoPE/NoPE + `head_dim <= 512`)
- **Cross-model leverage:** 2 / 3 target families (`DeepSeek v4.1 Flash`, `GLM 5.3 Flash`) plus `DeepSeek-V3`.
- **Why third:** Replaces standard GQA projection with low-rank bottleneck projections (`c_KV`, `c_Q`, and for DeepSeek v4.1 Flash `o_lora_rank: 1024`), decoupled RoPE/NoPE head slices, and larger head dimensions (`256` for GLM 5.3 Flash, `512` for DeepSeek v4.1 Flash). Self-contained inside attention, zero recurrent state.

### P3: Linear Attention Recurrence (Gated DeltaNet Scalar Decay -> KDA Channel Decay) + 4-Stream HC / mHC Residual Mixer
- **Cross-model leverage:** 2 / 3 target families for linear attention (`Qwen4-35B-A3B` 30/40 layers, `GLM 5.3 Flash` 34/45 layers, plus `Qwen3.8-27B` 48/64 layers) and **3 / 3 target families** for 4-stream HC / mHC (`DeepSeek v4.1 Flash`, `GLM 5.3 Flash`, `Qwen4-35B-A3B`).
- **Why fourth:** Highest formal and witness-memory complexity (rank-1 state update `S_t = decay_t * S_{t-1} + k_t * beta_t * (v_t - S_{t-1}^T k_t)^T` across `128 x 128` per head). Implement in two strict sub-PRs:
  - **P3a:** 4-stream HC residual mixer (`hc_count=4`, Sinkhorn / low-rank combine + inject, building on legacy `#296` bounds).
  - **P3b:** Chunk-boundary committed Gated DeltaNet (scalar decay per head -> generalizes cleanly to KDA channel-wise decay), reusing `functions/super` / `functions/hybrid` bucket-walk architecture and legacy `glm_kda_fixedpoint` algebra.

### P4: Sparse Attention Indexers (QSA / DSA / CED), Lexical N-Gram Memory (PLE / Engram), and Wrapper / Quantization Policy
- **Cross-model leverage:** Completes full end-to-end admission for `Qwen4-35B-A3B` (QSA above 2K tokens + layer-1 PLE), `GLM 5.3 Flash` (DSA indexer + FP8 vs BF16 policy), and `DeepSeek v4.1 Flash` (CED + Engram + FP8/FP4 vs BF16 policy).
- **Important tactical shortcut (proven in legacy `#293`):** For `Qwen4-35B-A3B` at `context <= 1024`, QSA selects every causal key (`n <= 1024 < 2048` budget), so 1K-context proofs only require proving finite-score causal equivalence and do not need dynamic eviction until moving to `hidden-8K` / `hidden-128K`.

### Mandatory Acceptance Gates for Every Operator PR

No operator PR advances or claims model support until every gate below passes deterministically:

1. **Reference & converter agreement:** `python3 tests/broad_families.py <TYPE>` passes with median relative logit error `< 5%` against float32 eager reference on randomized unusual-config fixtures (`tests/families.py`).
2. **CP-SAT table uniqueness:** `plan/unique.py` (OR-Tools) proves every prescribed table has at most one valid witness and no entry rule can go negative.
3. **Z3 SMT forcedness:** `plan/forced.py` (Z3) verifies all hashed tables are uniquely forced by arithmetic constraints (`tests/forced.py`).
4. **Protocol audit:** `plan/audit` passes with `>= 128`-bit per-round and `>= 120`-bit total soundness, zero mask/salt reuse, and verified field non-wrap bounds (`plan/bounds.py`).
5. **Lean formal schedule check:** `run/lean.py keep` (`klv keep`, `klv count`, and `klq` hiding check) accepts the generated keys with zero `sorry` / `axiom` / `KL.Door` escapes, and `tests/lean_eval.py` matches `reference/` bit-for-bit on toys.
6. **CPU prover + verified Rust client:** `cpu/prove` -> `fv` (native and plain differential parity) accepts honest proofs and rejects 100% of single-bit-flipped / tampered proofs.
7. **1x H100 conversion fidelity bar:** `start.py member CHECKPOINT FOLDER` (`run/convert.py` + `functions.menu.score`) clears the numerical fidelity gate on real BF16 weights (99.5th-percentile max token probability gap `<= 2x` bf16, mean KL `<= 3x` bf16; per-domain `<= 3x` / `8x`; hard upper limits `0.3` / `0.02`; plus `tests/suite/cuts.py` byte-exact GPU/CPU cut-line parity when GPU kernels are touched).
