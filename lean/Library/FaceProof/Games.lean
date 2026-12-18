-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/Games.lean: two experiments with the same two adversary stages and deterministic ends.
-/
import HashCoreProof.T2.SoundForAcc

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Proof

theorem prob_two_stages {α β γ δ : Type} (X : RandomizedOracleAlgorithm α) (Y : α → RandomizedOracleAlgorithm β)
    (f : α → β → RandomizedOracleAlgorithm γ) (g : α → β → RandomizedOracleAlgorithm δ) (F : Hash → α → β → γ)
    (G : Hash → α → β → δ) (hf : ∀ h a b, (f a b).run h = PMF.pure (F h a b)) (hg : ∀ h a b, (g a b).run h = PMF.pure (G h a b))
    (A : Set γ) (B : Set δ) (imp : ∀ h a b, F h a b ∈ A → G h a b ∈ B) :
    Prob (X.bind fun a => (Y a).bind (f a)) A ≤ Prob (X.bind fun a => (Y a).bind (g a)) B := by
  unfold Prob
  refine MeasureTheory.lintegral_mono fun h => ?_
  unfold eventProbability
  simp only [HashCore.ZK.run_bindR, PMF.toOuterMeasure_bind_apply, hf, hg, PMF.toOuterMeasure_pure_apply]
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (ENNReal.tsum_le_tsum fun b => mul_le_mul' le_rfl ?_)
  by_cases hA : F h a b ∈ A
  · rw [if_pos hA, if_pos (imp h a b hA)]
  · rw [if_neg hA]; exact bot_le

theorem run_step {α β : Type} (h : Hash) (D : DeterministicOracleAlgorithm α) (k : α → RandomizedOracleAlgorithm β) :
    (D.asExperimentStep.bind k).run h = (k (D.evaluate h)).run h := by
  rw [HashCore.ZK.run_bindR, DeterministicOracleAlgorithm.run_asExperimentStep_acc, PMF.pure_bind]

end FlashProve.Proof
