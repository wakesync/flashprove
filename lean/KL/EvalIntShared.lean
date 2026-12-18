-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalIntShared.lean: weighted means, masked logits, and written embeddings and heads. -/
import KL.EvalBits
import KL.EvalShared

namespace KL.Eval
open Dsl (Value)

/-! **Scaled weighted means.** Take weights $p_j \in \mathbb{Z}$ with sum $P$ and vectors $v_j \in \mathbb{Z}^{128}$, for $j < n$. The _weighted mean_ with scale $\mu \in \mathbb{Z}$ and shift $s \in \mathbb{N}$ is (`round`)
$$\operatorname{round}_s\big(\lfloor (2 \mu + P) / (2 P) \rfloor \textstyle\sum_{j < n} p_j v_j\big).$$ -/
abbrev weightedMean (μ : ℤ) (s n : ℕ) (p : ℕ → ℤ)
    (v : (position entry : ℕ) → ℤ) : Vec ℤ :=
  let P := total n p
  let factor := (2 * μ + P) / (2 * P)
  vec 128 fun c => round (factor * dot n p (v · c)) s

/-! **Masked logits.** Take $x \in \mathbb{Z}^n$, a matrix $W$, a scale $\lambda \in \mathbb{Z}$ and $b, s \in \mathbb{N}$. The _masked logit_ of a token $u$ of the vocabulary is $\lfloor (\lambda \langle x, W_u \rangle - 2^b) / 2^s \rfloor$ if $u$ is unused, and $\lfloor \lambda \langle x, W_u \rangle / 2^s \rfloor$ otherwise. -/
abbrev maskedLogits (vocab : ℕ) (unused : ℕ → Bool) (n : ℕ) (x : Vec ℤ)
    (W : Mat ℤ) (scale : ℤ) (b s : ℕ) : Vec ℤ :=
  rows vocab fun u =>
    (scale * dot n x (W u) - if unused u then 2 ^ b else 0) / 2 ^ s

/-! **Written embeddings and heads.** In int_hybrid and int_general, the fields `embedding` and `head` are written with these constants, a written normalization, the kind of input and the scale of the logits. -/
abbrev embeddingAndHead (norm : Value) (input : String) (scale : ℤ) :
    List (String × Value) :=
  [("embedding", .node "Embedding" [("weights", .node "range"
      [("low", .int (-4227200)), ("high", .int 4226943)]), ("norm", norm)]),
    ("head", .node "Head" [("input", .word input),
      ("weights", format "int" 15), ("scale", .int scale),
      ("shift", .int 11), ("max_logit", .int 2078277632)])]

end KL.Eval
