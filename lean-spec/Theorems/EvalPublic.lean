-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.DescriptionBoxes
import Statements.PublicNearness
import Proofs.Facts.Public
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

/-! **A passed test of public numbers bounds curves and lost softmax weight.** Let a parsed class definition pass the test of public numbers (`CheckerProgram`). Then each member (`KL.Eval.IsMember`) is a network in int_transformer, whose layers consist of an attention block and a feed-forward block with the following properties.
The attention block has bounded lost softmax weight at the context length of the network (`HasBoundedLostWeight`).
Take any output of the normalization at the end of the attention block, at the model width of the network (`KL.Eval.Int.RMSNorm.apply`), with activations $x$. The gate of the MLP is SiLU-faithful on the byte vector of this output (`FollowsSilu`).
Let there be routed experts (`KL.Eval.Int.FeedForward.apply`). Their table of sigmoids is a $k$-bit sigmoid approximation, where $k$ is its number of output bits (`IsNearSigmoid`). For every value $\chi$ of this table, the gate of each expert is SiLU-faithful on the byte vector that it reads for $\chi$ and $x$. -/
theorem publicNumbersAreNear (s : Dsl.Spec)
    (passes : validityChecker.publicNumbersPass s = true)
    (M : Eval.LanguageModel) (member : IsMember s M) :
    ∃ N, M = .transformer N ∧ ∀ layer ∈ N.layers,
      ∃ A W B mlp router experts, layer =
        [.attention A W, .feedForward B mlp router experts] ∧
      HasBoundedLostWeight A N.ends.context ∧
      let d := N.ends.dModel
      ∀ V, let X := A.norm.apply d V
        FollowsSilu B.mlp mlp X.bytes ∧
        ∀ R ∈ B.routed, IsNearSigmoid R.gate.outBits R.gate.at ∧
          ∀ logit, ∀ e < R.experts, FollowsSilu R.expert (experts e) <|
            X.code.bytes d fun c =>
              round (R.gate.at logit * X.x c) (R.gate.outBits + 4) +
                2 ^ (X.code.bits - 1) := by
  with_reducible_and_instances exact @Proved.publicNumbersAreNear s passes M member

end Statements
