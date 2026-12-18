-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md).
import KL.EvalTop
set_option autoImplicit false
open KL KL.Dsl KL.Eval.Bf16
namespace Statements

/-! **Building blocks of sample classes in bf16.** These class expressions (`KL.Dsl.Value`) describe a causal attention block with heads of size $128$, a gated multilayer perceptron (MLP, `KL.Eval.Bf16.MLP`), and a single-expert mixture (`KL.Eval.Bf16.MoE`), with the other fields as arguments. Two more describe the rotary position encoding (RoPE) with base $500000$ and an attention temperature with scale $0.1$ and floor $8192$ (`KL.Eval.Bf16.Attention.written`).

A _sample class_ is a parsed class definition (`KL.Dsl.Spec`) with one model block in bf16 and nothing else. It has the vocabulary size $262144$, the context length $8192$ and the softmax rule `exact_scores`. The number of used tokens, the model width, $\epsilon$ and the layers are arguments. -/
def Sample.attention (heads kvHeads pos temperature : Value) : Value :=
  .node "Attention" [("heads", heads), ("kv_heads", kvHeads),
    ("head_dim", .int 128), ("pos", pos), ("temperature", temperature),
    ("scale", .word "standard"), ("mask", .word "causal"),
    ("kv_map", .word "grouped")]
def Sample.mlp (hidden : Value) : Value :=
  .node "MLP" [("hidden", hidden), ("act", .word "silu"),
    ("gated", .word "true")]
def Sample.moe (experts hidden : Value) : Value :=
  .node "MoE" [("experts", experts), ("top_k", .int 1),
    ("router", .word "sigmoid"), ("selection_bias", .word "false"),
    ("normalize", .word "none"), ("weight", .word "on_input"),
    ("latent", .word "none"), ("gain", .word "none"),
    ("shared_gain", .word "none"), ("input_gains", .word "none"),
    ("expert", mlp hidden), ("shared", mlp hidden)]
def Sample.rope : Value := RoPE.written
  { theta := { mantissa := 5, exponent := 5 }
    scaling := none, period := none }
def Sample.temperature : Value := LogPosition.written
  { scale := { mantissa := 1, exponent := -1 }
    floor := 8192, offset := 1, rounding := .joint }
def Sample.spec (usedTokens width eps layers : Value) : Dsl.Spec :=
  let norm := .node "RMSNorm" [("eps", eps), ("dim", .word "width")]
  { families := [{ scheme := .bf16, fields := [("vocab", .int 262144),
      ("used_tokens", usedTokens), ("d_model", width),
      ("context", .int 8192), ("softmax", .word "exact_scores"),
      ("norm", norm), ("layers", layers)] }] }

/-! **The architecture of Llama 4 Maverick in bf16, up to 8192 positions.** This sample class (`Sample.attention`) has only public settings: $202048$ used tokens, model width $5120$, $\epsilon$ near $5120 \cdot 10^{-5}$ in units of $2^{-64}$, and $48$ layers with $40$ heads and $8$ key-value heads. MLPs of size $16384$ alternate with mixtures of $128$ experts of size $8192$, and every fourth layer has an attention temperature in place of RoPE. -/
def Sample.maverick : Dsl.Spec :=
  let turning := attention (.int 40) (.int 8) rope (.word "none")
  let still := attention (.int 40) (.int 8) (.word "none") temperature
  let dense := mlp (.int 16384)
  let routed := moe (.int 128) (.int 8192)
  let group : List Value := [.list [turning, dense], .list [turning, routed],
    .list [turning, dense], .list [still, routed]]
  spec (.int 202048) (.int 5120) (.int 944473272714526720)
    (.list (List.replicate 12 group).flatten)

/-! **Two sample classes with private sizes in bf16.** These sample classes (`Sample.attention`) leave the number of used tokens and $\epsilon$ private. They leave depth, model width, the numbers of heads and experts and the sizes of MLPs private within bounds. In the first, a layer has attention with RoPE, an attention temperature or neither, followed by an MLP or a mixture. In the second, a layer may have a state-space block of public sizes in place of attention, and its second sublayer may also be a latent mixture of latent size $1024$, or absent. -/
def Sample.anyAttention (kvHeads : ℕ) (more : Value → Value) : Value :=
  let block := attention (.size "v3" 1 48 1) (.size "v4" 1 kvHeads 1)
  .choice (block rope (.word "none"))
    (.choice (block (.word "none") (.word "none"))
      (more (block (.word "none") temperature)))
def Sample.llamaLike : Dsl.Spec :=
  spec .secret (.size "v1" 1 6144 1) (.once "v2" .secret) <|
    .times "v7" 1 51 1 <| .list [anyAttention 16 id,
      .choice (mlp (.upTo 1 18432 1))
        (moe (.size "v5" 1 152 1) (.size "v6" 1 9216 1))]
def Sample.mixed : Dsl.Spec :=
  let stateSpace := .node "Mamba2" [("heads", .int 128), ("groups", .int 8),
    ("head_dim", .int 64), ("state", .int 128), ("conv", .int 4),
    ("bc_bits", .int 14), ("dt_clamp", .list [.int (-40), .int 32768]),
    ("decay_cutoff", .int 24), ("gate_grid_bits", .int 29), ("norm",
      .node "RMSNorm" [("eps", .secret), ("dim", .word "width")])]
  let squared (most : ℕ) := .node "MLP" [("hidden", .upTo 1 most 1),
    ("act", .node "relu2"
      [("min_step_bits", .int 20), ("clamp_bits", .int 15)]),
    ("gated", .word "false")]
  let latent := .node "MoE" [("experts", .upTo 1 512 1),
    ("top_k", .upTo 1 22 1), ("router", .word "sigmoid_lut"),
    ("selection_bias", .word "true"), ("normalize", .word "chosen"),
    ("weight", .word "on_output"), ("latent", .int 1024),
    ("gain", .secret), ("shared_gain", .secret),
    ("input_gains", .word "separate"),
    ("expert", squared 2688), ("shared", squared 5376)]
  let mixer := anyAttention 8 (.choice · stateSpace)
  let second := .choice (mlp (.upTo 1 16384 1))
    (.choice (moe (.size "v5" 1 128 1) (.size "v6" 1 8192 1)) latent)
  spec .secret (.size "v1" 1 5120 1) (.once "v2" .secret) <|
    .times "v7" 1 48 1 (.choice (.list [mixer, second]) (.list [mixer]))

end Statements
