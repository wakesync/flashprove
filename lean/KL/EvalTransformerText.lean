-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalTransformerText.lean: the fields of int_transformer's blocks and their written forms. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.EvalIntText

namespace KL.Eval.Int
open Dsl (Value)

/-! **Fields of softmax.** A _blockwise rule_ has a chunk length $N'$, a block length $n$, rescaling factors $w_0, w_1, \dots$, and numbers $b$ of rescaling bits and $b'$ of guard bits. A _softmax_ has an exponential table (`Int.ExpTable`) and, optionally, a blockwise rule. -/
structure Blockwise where
  (chunk block : ℕ) (rescaleFactors : List ℤ) (rescaleBits guardBits : ℕ)
deriving DecidableEq
structure Softmax where
  (curve : ExpTable) (blockwise : Option Blockwise)
deriving DecidableEq

/-! **Spectral bounds.** A _spectral bound_ is the word none, the word implied, or an integer for each head. -/
inductive SpectralBound | none | implied | given (byHead : List ℤ)
deriving DecidableEq

/-! **Fields of Attention.** An _attention block_ has the following fields. Only range rules (`Transformer.InBounds`) read its coded linear map, formats of weights, spectral bounds and least reciprocal.

Numbers $H$ of query heads and $K$ of key heads, each with $128$ entries, a coded linear map (`Int.CodedLinear`), and a format for the first key and value (`Int.Format`).
An optional RoPE (`Int.RoPE`), an optional temperature (`Int.LogPosition`), and a mask, which is causal or has a chunk length.
Scales $\sigma^q_{hp}$ and $\sigma^k_{hp}$ by head $h$ and pair $p$, shifts $s^q$, $s^k$ and $s^v$, spectral bounds for queries and keys (`Int.SpectralBound`), a score scale $\sigma^s$, and a clamped format for values (`Int.Clamped`).
A softmax (`Int.Softmax`), scales $\sigma^{pv}_h$ by head and a shift $s^{pv}$ for the weighted sum of values, and a least reciprocal.
A format for the output map, an output scale $\sigma^o$, and a normalization (`Int.RMSNorm`). -/
structure Attention where
  (heads kvHeads : ℕ) (qkv : CodedLinear) (firstKv : Format)
  (pos : Option RoPE) (temperature : Option LogPosition) (mask : Option ℕ)
  (qScale kScale : List (List ℤ)) (qShift kShift vShift : ℕ)
  (qSpectralBound kSpectralBound : SpectralBound)
  (scoreScale : ℤ) (v : Clamped)
  (softmax : Softmax) (pvScale : List ℤ) (pvShift minReciprocal : ℕ)
  (out : Format) (outScale : ℤ) (norm : RMSNorm)
deriving DecidableEq

/-! **Fields of MLP.** A _multilayer perceptron_ (MLP) has a number $M$ of neurons in _groups_ of $128$, scales $\sigma^g_j$ and $\sigma^d_j$ by group $j$, an activation function (`Int.Activation`) and a shift $s$. Only range rules (`Transformer.InBounds`) read its two other fields, a coded linear map for the gate and up matrices (`Int.CodedLinear`) and a format for the down matrix (`Int.Format`). -/
structure MLP where
  (hidden : ℕ) (gateUp : CodedLinear) (gateScale : List ℤ) (act : Activation)
  (shift : ℕ) (down : Format) (downScale : List ℤ)
deriving DecidableEq

/-! **Fields of MLP and MoE blocks.** _Routed experts_ have a number $E$, a format of the router's weights (`Int.Format`), a sigmoid table (`Int.SigmoidTable`), and one MLP (`Int.MLP`) whose fields all experts share.
The _residual fields_ are a residual scale $\sigma^r$ and a normalization (`Int.RMSNorm`).
A _feed-forward block_ has an MLP, optional routed experts and residual fields. With routed experts it is a _mixture of experts_ (MoE), and its MLP is the shared expert. -/
structure Experts where
  (experts : ℕ) (router : Format) (gate : SigmoidTable) (expert : MLP)
deriving DecidableEq
structure Residual where
  (scale : ℤ) (norm : RMSNorm)
deriving DecidableEq
structure FeedForward where
  (mlp : MLP) (routed : Option Experts) (residual : Residual)
deriving DecidableEq

/-! **Fields of the model.** The fields of the model, apart from its layers, are range_check (keygen or commit_proof), the size of the vocabulary, the used tokens (`Int.Head`), the width $d$, the context length, an embedding and a head. Only range rules (`Transformer.InBounds`) read range_check. -/
structure Ends where
  (keygen : Bool) (vocab : ℕ) (usedTokens : UsedTokens) (dModel context : ℕ)
  (embedding : Embedding) (head : Head)
deriving DecidableEq

/-! **Written attention blocks.** An attention block (`Int.Attention`) is written with all its fields (`Int.RMSNorm.written`, `Int.RoPE.written`) and head_dim = 128. Scales by pair have $64$ entries for each head. The mask is causal, or chunked with its length. A softmax is its table or, with a blockwise rule, blockwise with the table and own_chunk = blocks. -/
def Softmax.written (x : Softmax) : Value :=
  x.blockwise.elim x.curve.written fun y => .node "blockwise"
    [("curve", x.curve.written), ("chunk", nat y.chunk), ("block", nat y.block),
      ("own_chunk", .word "blocks"),
      ("rescale_factors", list₁ y.rescaleFactors),
      ("rescale_bits", nat y.rescaleBits), ("guard_bits", nat y.guardBits)]
def SpectralBound.written (heads : ℕ) : SpectralBound → Value
  | none => .word "none" | implied => .word "implied"
  | given l => vector heads l
def Attention.written (x : Attention) : Value := .node "Attention"
  [("heads", nat x.heads), ("kv_heads", nat x.kvHeads), ("head_dim", nat 128),
    ("qkv", x.qkv.written), ("first_kv", x.firstKv.written),
    ("pos", orNone (·.written) x.pos),
    ("temperature", orNone (·.written) x.temperature),
    ("mask", x.mask.elim (.word "causal")
      fun n => .node "chunked" [("length", nat n)]),
    ("q_scale", matrix x.heads 64 x.qScale),
    ("k_scale", matrix x.kvHeads 64 x.kScale),
    ("q_shift", nat x.qShift), ("k_shift", nat x.kShift),
    ("v_shift", nat x.vShift),
    ("q_spectral_bound", x.qSpectralBound.written x.heads),
    ("k_spectral_bound", x.kSpectralBound.written x.kvHeads),
    ("score_scale", .int x.scoreScale), ("v", x.v.written),
    ("softmax", x.softmax.written), ("pv_scale", vector x.heads x.pvScale),
    ("pv_shift", nat x.pvShift), ("min_reciprocal", nat x.minReciprocal),
    ("out", linear x.out), ("out_scale", .int x.outScale),
    ("norm", x.norm.written)]

/-! **Written feed-forward blocks and model fields.** A feed-forward block (`Int.FeedForward`) is written as a gated MLP or, with routed experts, as MoE with top_k = 1 and weight = on_input. Arrays by group have $\lfloor M / 128 \rfloor$ entries. Inside MoE, an MLP has none as its residual scale and normalization. The fields of the model (`Int.Ends`) are written under their names. -/
def Residual.fields (x : Option Residual) : List (String × Value) :=
  [("residual_scale", orNone (.int ·.scale) x),
    ("norm", orNone (·.norm.written) x)]
def MLP.written (x : MLP) (residual : Option Residual) : Value :=
  let groups := x.hidden / 128
  .node "MLP" ([("hidden", nat x.hidden), ("gated", .word "true"),
    ("gate_up", x.gateUp.written), ("gate_scale", vector groups x.gateScale),
    ("act", x.act.written groups), ("shift", nat x.shift),
    ("down", linear x.down), ("down_scale", vector groups x.downScale)] ++
    Residual.fields residual)
def FeedForward.written (x : FeedForward) : Value :=
  x.routed.elim (x.mlp.written x.residual) fun y => .node "MoE"
    ([("experts", nat y.experts), ("top_k", nat 1),
      ("weight", .word "on_input"), ("router", linear y.router),
      ("gate", y.gate.written), ("expert", y.expert.written none),
      ("shared", x.mlp.written none)] ++ Residual.fields x.residual)
def Ends.fields (x : Ends) : List (String × Value) :=
  [("range_check", .word (if x.keygen then "keygen" else "commit_proof")),
    ("vocab", nat x.vocab), ("used_tokens", x.usedTokens.written),
    ("d_model", nat x.dModel), ("context", nat x.context),
    ("embedding", x.embedding.written), ("head", x.head.written)]

end KL.Eval.Int
