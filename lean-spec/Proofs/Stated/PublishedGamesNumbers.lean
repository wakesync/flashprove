-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The types of theorems of Theorems/PublishedGamesNumbers.lean as the page states them, for the proofs in Proofs/Family. -/
import Statements.Code.BlackBoxes
import Statements.PublicNearness
import Proofs.Earlier.Attacks
import Proofs.Earlier.Core
import Proofs.Earlier.Judges
import Proofs.Earlier.PickedMasters
import Proofs.Earlier.Sites
set_option autoImplicit false
noncomputable section
open Finset KL KL.Eval
open scoped Classical
namespace Statements

def Stated.publicNumbersBoundLosses : Prop :=
  ∀ (s : Dsl.Spec)
    (passes : testingTools.publicNumbersPass s = true)
    (M : Eval.LanguageModel) (member : IsMember s M),
    ∃ N, M = .transformer N ∧ ∀ layer ∈ N.layers,
      ∃ A W B mlp router experts, layer =
        [.attention A W, .feedForward B mlp router experts] ∧
      HasBoundedLostWeight A N.ends.context ∧
      let d := N.ends.dModel
      ∀ V, let X := A.norm.apply d V
        FollowsSilu B.mlp mlp X.bytes ∧
        ∀ R ∈ B.routed, IsNearSigmoid R.gate.outBits R.gate.at ∧
          ∀ logit, ∀ e < R.experts,
            let scaled c :=
              round (R.gate.at logit * X.x c) (R.gate.outBits + 4) +
                2 ^ (X.code.bits - 1)
            FollowsSilu R.expert (experts e) (X.code.bytes d scaled)

def Stated.scanDecaysExponentially : Prop :=
  ∀
    (passes : testingTools.fixedTablesPass () = true),
    let E (z : ℤ) : ℝ := 2 ^ (z / 2 ^ 22 : ℝ)
    (∀ i < 48, |Hybrid.downscale i / 2 ^ 15 *
      E (Hybrid.downscaleLog i) - 1| ≤ 1 / 128) ∧
    ∀ (extended : Bool) (f : ℤ) (w δ ℓ : ℕ → ℤ) (j t : ℕ), 0 ≤ f → j ≤ t →
      let step (i : ℕ) (old : Hybrid.ScanState) :=
        old.next extended f (w i) (δ i) (ℓ i)
      let M (k : ℕ) : Hybrid.ScanState :=
        walk ⟨-2 ^ 29, 0, 0, 0, 0⟩ step (k + 1)
      let p : ℝ := (M j).coefficient (M t) / if extended then 16 else 1
      let level := (M t).logDecay / 16 + ℓ t
      f * 2 ^ 22 ≤ level ∧ (level < 30 * 2 ^ 22 → ∃ z : ℤ,
        |16 * z - (16 * (w j + ℓ t) - ∑ k ∈ Ioc j t, δ k)| < 16 ∧
        |p * (Hybrid.exp2Gain.value level / 2 ^ 12) - E z| ≤
          E z / 31 + 5 * E level)

def Stated.testingToolsAreCorrect : Prop :=
    ∀ s : Dsl.Spec,
    (∀ S (N : Eval.Network S), let Any (_ : Dsl.Model) := True
      testingTools.allowsIgnoringBounds s N ↔ N.IsMemberWith s Any) ∧
    (∀ M helpers, testingTools.modelTest.accepts s M helpers →
      Eval.IsMember s M) ∧
    (∀ text B, testingTools.allowsConstraints s text B ↔ B.IsMember s text) ∧
    (∀ member, testingTools.allowsMembersOf s member → ∀ M, IsUnpadded M →
      Eval.IsMember member M → Eval.IsMember s M) ∧
    ∀ M, (∀ ahead, (∀ R ∈ testingTools.evaluate s M ahead, R = Eval.eval s M) ∧
      (HasNoComputedTable M → (testingTools.evaluate s M ahead).isSome)) ∧
    ∀ B r,
      let answer := testingTools.completeRequest (Eval.eval s M) B r
      let Valid score := Eval.IsValid s M B { r with score }
      (∀ x ∈ answer, ∃ score,
        x.toRequest = { r with score } ∧ Valid score x.bits) ∧
      ∀ score bits, Valid score bits → answer.isSome

end Statements
