-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems, for their proofs. -/
import Statements.Code.TableTest
import Statements.PublicNearness
import KL.EvalTop
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

def Goal.membersLoseLittle : Prop :=
  ∀
    (passes : testFixedTables () = true) (s : Dsl.Spec),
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
    18 * 8192 * Hybrid.exp 0 ≤ 2 ^ 41

end Statements
