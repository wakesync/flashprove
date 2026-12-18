-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/CompilerTransfer.lean: the system with another verifier, and a lemma on probabilities.
-/
import Face.Service
import VerifiableInference.ManyProofs

set_option autoImplicit false
open scoped ENNReal

namespace VerifiableInference
open ManyProofsKit

/-- The system with another verifier. -/
abbrev ArgumentSystem.withVerifier (system : ArgumentSystem)
    (verify : Commitment → List Token → List Token → system.Proof → DeterministicOracleAlgorithm Bool) : ArgumentSystem :=
  { system with verify := verify }

theorem prob_mono_two {A B R R' : Type} (a : RandomizedOracleAlgorithm A) (b : A → RandomizedOracleAlgorithm B)
    (k : A → B → RandomizedOracleAlgorithm R) (k' : A → B → RandomizedOracleAlgorithm R') (g : Hash → A → B → R)
    (g' : Hash → A → B → R') (hk : ∀ h x y, (k x y).run h = PMF.pure (g h x y)) (hk' : ∀ h x y, (k' x y).run h = PMF.pure (g' h x y))
    (E : Set R) (E' : Set R') (imp : ∀ h x y, g' h x y ∈ E' → g h x y ∈ E) :
    Prob (a.bind fun x => (b x).bind (k' x)) E' ≤ Prob (a.bind fun x => (b x).bind (k x)) E := by
  classical
  refine MeasureTheory.lintegral_mono fun h => ?_
  simp only [eventProbability, run_bind, hk, hk', PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right (ENNReal.tsum_le_tsum fun y => mul_le_mul_right ?_ _) _
  by_cases e : g' h x y ∈ E'
  · rw [if_pos e, if_pos (imp h x y e)]
  · rw [if_neg e]; exact bot_le

end VerifiableInference
