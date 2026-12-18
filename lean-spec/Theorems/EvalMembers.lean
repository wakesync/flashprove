-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.BlackBoxes
import Statements.PublicNearness
import Proofs.Further.TablesMembers
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

/-! **Tables and scales of members, and lost softmax weight in int_transformer.** Let the test of the fixed tables pass (`TestingTools`), and take a parsed class definition.
Take a member (`KL.Eval.IsMember`) in int_transformer under the range rules of `commit_proof` (`KL.Eval.Transformer.InBounds`), with context length $c$. Each layer consists of an attention block and a feed-forward block with the following properties.
The table of the softmax is an exponential approximation (`IsNearExp`). If there are routed experts, their table of sigmoids is a $k$-bit sigmoid approximation, where $k$ is its number of output bits (`IsNearSigmoid`).
Call the model chunked if the softmax of the attention block is blockwise. Let $n$ be the number of positions at context length $c$ (`KL.Eval.Int.positions`), $r$ the least reciprocal of the attention block and $T$ the table of its softmax. If $r n \ge 18 \cdot 8192$, then $\sigma^{pv}_h \ge 18 \cdot 8192 \, T(0)$ for each head $h$ (`KL.Eval.Int.Attention`).
Let the bound on $\sigma^{pv}_h$ hold for each head. Then the attention block has bounded lost softmax weight at context length $2^{18}$ if the model is chunked, and $8192$ otherwise (`HasBoundedLostWeight`).
Take an attention block of a member in int_general (`KL.Eval.General.Attention`), with least reciprocal $r$, and let $n$ be the number of positions at its context length, for a model that isn't chunked. If $r n \ge 18 \cdot 8192$, each head's entry of `pv_scale` is at least $18 \cdot 8192 \, \mathtt{exp}(0)$ (`KL.Eval.General.exp`).
The numerator $2^{41}$ of the plain softmax (`KL.Eval.Hybrid.attend`) is at least $18 \cdot 8192 \, \exp^-(0)$ (`KL.Eval.Hybrid.exp`). -/
theorem membersLoseLittle
    (passes : testingTools.fixedTablesPass () = true) (s : Dsl.Spec) :
    (∀ N, IsMember s (.transformer N) → ¬ N.ends.keygen →
      let c := N.ends.context
      ∀ layer ∈ N.layers, ∃ A W B mlp router experts, layer =
        [.attention A W, .feedForward B mlp router experts] ∧
        (IsNearExp A.softmax.curve.at ∧
          ∀ R ∈ B.routed, IsNearSigmoid R.gate.outBits R.gate.at) ∧
        let chunked := A.softmax.blockwise.isSome
        let Large := ∀ h < A.heads,
          18 * 8192 * A.softmax.curve.at 0 ≤ A.pvScale.getD h 0
        (18 * 8192 ≤ A.minReciprocal * Int.positions chunked c → Large) ∧
        (Large → HasBoundedLostWeight A
          (if chunked then 2 ^ 18 else 8192))) ∧
    (∀ N, IsMember s (.general N) →
      ∀ layer ∈ N.layers, ∀ A, .attention A ∈ layer →
        18 * 8192 ≤ A.min_reciprocal *
          Int.positions (chunked := false) N.ends.context →
        ∀ h < A.heads, 18 * 8192 * General.exp 0 ≤ A.pv_scale h) ∧
    18 * 8192 * Hybrid.exp 0 ≤ 2 ^ 41 := by
  with_reducible_and_instances exact @Proved.membersLoseLittle passes s

end Statements
