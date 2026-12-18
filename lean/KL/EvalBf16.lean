-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalBf16.lean: the scheme bf16: ends, residual blocks and variants. Parts are from Alessandro Chiesa, Giacomo Fenzi and Guy Weissenberg (CREDITS.md). -/
import KL.EvalBf16Mixed

namespace KL.Eval.Bf16
open Dsl (Value)

/-! **Overview of bf16.** Informally, a network in the scheme `bf16` (`Bf16.scheme`) is a transformer whose weights, if it is in bounds, are bfloat16 numbers or short sums of them (`Bf16.InBounds`). Each block normalizes the stream (`Bf16.RMSNorm`) and applies attention (`Bf16.Attention.apply`), a perceptron (`Bf16.MLP`), a mixture of experts (`Bf16.MoE`, `Bf16.LatentMoE.apply`) or a state-space layer (`Bf16.Mamba2.apply`). It adds the output to the stream and rounds to bfloat16 (`Bf16.roundTo`). All numbers are rational, and nothing is rounded unless a definition says so.

The letter $d$ is the number of channels, and $t$ is a position. A stated size of a vector or matrix says which entries are read, and doesn't constrain its length (`Vec`). Throughout, $a / 0 = 0$ and $a \bmod 0 = a$.

A GPU's output need not match this scheme's. Here ties in rounding to bfloat16 go up, large numbers are clamped while the saturation bit stays $0$, and some functions are approximated (`Bf16.exp2Neg`, `Bf16.silu`). Normalized vectors aren't rounded, and logits are integers in units of $2^{-10}$, rounded up. The number $\text{eps} / 2^{64}$ is added to a sum of squares, not to their mean. -/

/-! **The ends of a network in bf16.** The _ends_ have the sizes $\text{vocab}$, $\text{context}$, $d$ (`d_model`) and $\text{used\_tokens}$, a rule for softmax (`Bf16.Softmax`), and the final normalization (`Bf16.RMSNorm`). Their weights are the embedding and the _output head_, matrices with a row of $d$ entries for each token. -/
structure Ends where
  (vocab context d_model used_tokens : ℕ)
  softmax : Softmax
  (embedding head : Mat ℚ)
  norm : RMSNorm

/-! **Residual blocks in bf16.** A _residual block_ consists of a normalization (`Bf16.RMSNorm`) and a _sublayer_, which is of one of five kinds.
Let each position encoding (`Bf16.Position`) be given two rotary tables. A sublayer maps the inputs at all positions to a vector at each position, by the rule of its kind (`Bf16.Attention.apply`, `Bf16.MLP`, `Bf16.MoE`, `Bf16.Mamba2.apply`, `Bf16.LatentMoE.apply`). The ends give $d$ and the rule for softmax, and attention takes the tables of its position encoding. A perceptron and a single-expert mixture act on the normalized vector of each input, and a latent mixture on each input. -/
inductive Sublayer
  | attention (A : Attention)
  | mlp (M : MLP)
  | moe (E : MoE)
  | mamba2 (M : Mamba2)
  | latentMoE (E : LatentMoE)
structure Block where
  norm : RMSNorm
  sublayer : Sublayer
def Sublayer.apply (tables : Position → RotaryTable × RotaryTable) (E : Ends)
    (X : Vec Input) : Sublayer → Mat ℚ
  | .attention A => A.apply (tables A.pos) E.softmax E.d_model X
  | .mlp M => rows X.size fun t => M.apply E.d_model (X t).normed
  | .moe M => rows X.size fun t => M.apply E.d_model (X t).normed
  | .mamba2 M => M.apply E.d_model X
  | .latentMoE M => rows X.size fun t => M.apply E.d_model (X t)

/-! **Written sublayers.** A sublayer (`Bf16.Sublayer`) is written by the rule of its kind (`Bf16.Attention.written`, `Bf16.RMSNorm.written`, `Bf16.Mamba2.written`). -/
def Sublayer.written : Sublayer → Value
  | .attention A => A.written
  | .mlp M => writtenSiluMLP M.hidden
  | .moe E => E.written
  | .mamba2 M => M.written
  | .latentMoE E => E.written

/-! **The scheme bf16 at given rotary tables.** Let each context and position encoding be given two rotary tables (`Bf16.RotaryTable`). They determine a quantization scheme (`Scheme`) named `bf16`, with these ends, blocks and inputs (`Bf16.Ends`, `Bf16.Sublayer`, `Bf16.RMSNorm`), whose stream at a position is a vector of rational numbers.
A token is embedded as its row of the embedding, and a number from $\text{vocab}$ on as $0$. A block normalizes the stream $x$, and replaces $x_c$ by $\operatorname{bf}(x_c + z_c)$ (`Bf16.roundTo`), where $z$ is the output of its sublayer at the tables of the ends' context. The ends give the final normalization. All saturation bits are $0$.
The activation of an input is its normalized vector $y$. The tokens from $\text{used\_tokens}$ on are unused. With $W^{\text{head}}_v$ the output head's row for token $v$, the logit of $v$ is
$$\big\lceil 2^{10} \big(\langle y, W^{\text{head}}_v \rangle - 2^{272}\, \mathbf{1}_{v \text{ is unused}}\big) \big\rceil.$$
The ends write the fields of the model, with `all` if $\text{used\_tokens} = \text{vocab}$. A block is written as its sublayer (`Bf16.Sublayer.written`). The final normalization and that of each block are written as the field `norm` (`Bf16.RMSNorm.written`), so each picks a private value or a choice in that field anew, unless it is a variable. -/
def schemeWith (tables : ℕ → Position → RotaryTable × RotaryTable) :
    Scheme where
  numerics := .bf16
  Ends := Ends
  Block := Block
  Stream := Vec ℚ
  Input := Input
  vocab := (·.vocab)
  context := (·.context)
  d_model := (·.d_model)
  embed E tokens := vec tokens.size fun t => vec E.d_model fun c =>
    if tokens t < E.vocab then E.embedding (tokens t) c else 0
  norm E b x := rows x.size fun t => b.norm.apply E.d_model (x t)
  apply E b X :=
    let z := b.sublayer.apply (tables E.context) E X
    let saturated := false
    rows X.size fun t =>
      (vec E.d_model fun c => roundBf16 ((X t).x c + z t c), saturated)
  finalNorm E _ x :=
    let saturated := false
    lazy x.size fun t => (E.norm.apply E.d_model (x t), saturated)
  activation X := X.normed
  unused E v := E.used_tokens ≤ v
  logits E X := rows E.vocab fun v =>
    ⌈2 ^ 10 * (dotQ E.d_model X.normed (E.head v) -
      if E.used_tokens ≤ v then 2 ^ 272 else 0)⌉
  endFields E := [("vocab", .int E.vocab), ("context", .int E.context),
    ("used_tokens",
      if E.used_tokens = E.vocab then .word "all" else .int E.used_tokens),
    ("d_model", .int E.d_model),
    ("softmax", .word (if E.softmax = .rounded_scores
      then "rounded_scores" else "exact_scores")),
    ("norm", E.norm.written)]
  written b := b.sublayer.written
  modelFields b := [("norm", b.norm.written)]

/-! **The scheme bf16.** The _scheme bf16_ is the scheme at given rotary tables (`Bf16.schemeWith`), taken at the tables that position encodings give (`Bf16.Position.rotaryTables`). -/
noncomputable def scheme : Scheme := schemeWith Position.rotaryTables

/-! **Variants.** A _variant_ of a network (`Network`) in bf16 (`Bf16.scheme`) has the given context and rule for softmax, and is otherwise equal to it. -/
def variant (N : Network scheme) (context : ℕ) (softmax : Softmax) :
    Network scheme :=
  { N with ends := { (N.ends : Ends) with context, softmax } }

end KL.Eval.Bf16
