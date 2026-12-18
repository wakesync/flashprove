-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.PublicTest
import Statements.PublicNearness
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

def Goal.publicNumbersAreNear : Prop :=
  ∀ (s : Dsl.Spec)
    (passes : testPublicNumbers s = true)
    (M : Eval.LanguageModel) (member : IsMember s M),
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
                2 ^ (X.code.bits - 1)

end Statements
