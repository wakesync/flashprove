-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
FaceProof/UnionBound.lean: measurability of a run (measurable_run).
-/
import VerifiableInference.ManyProofs

set_option autoImplicit false
noncomputable section
open VerifiableInference
open scoped ENNReal Classical

namespace FlashProve.Proof
open MeasureTheory VerifiableInference.ManyProofsKit

theorem measurable_run {α : Type} (E : Set α) :
    ∀ e : RandomizedOracleAlgorithm α, Measurable fun hash => eventProbability (e.run hash) E
  | .done a => by
    simp only [RandomizedOracleAlgorithm.run]
    exact measurable_const
  | .query x next => by
    have ih := fun d => measurable_run E (next d)
    have e : (fun hash : Hash => eventProbability ((RandomizedOracleAlgorithm.query x next).run hash) E) =
        fun hash => ∑ d : Digest, if hash x = d then eventProbability ((next d).run hash) E else 0 := by
      funext hash
      rw [Finset.sum_ite_eq Finset.univ (hash x) fun d => eventProbability ((next d).run hash) E, if_pos (Finset.mem_univ _)]
      rfl
    rw [e]
    refine Finset.measurable_sum _ fun d _ => Measurable.ite ?_ (ih d) measurable_const
    exact measurableSet_eq_fun (measurable_pi_apply x) measurable_const
  | .sample bound next => by
    have ih := fun i => measurable_run E (next i)
    simp only [eventProbability, RandomizedOracleAlgorithm.run, PMF.toOuterMeasure_bind_apply] at ih ⊢
    simp only [tsum_fintype]
    exact Finset.measurable_sum _ fun i _ => (ih i).const_mul _

theorem prob_le_one {α : Type} (e : RandomizedOracleAlgorithm α) (E : Set α) : Prob e E ≤ 1 := by
  haveI : IsProbabilityMeasure uniformRandomOracle := by unfold uniformRandomOracle; infer_instance
  refine (lintegral_mono (g := fun _ => 1) fun hash => ?_).trans (by simp)
  refine (measure_mono (Set.subset_univ E)).trans (le_of_eq ?_)
  exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

end FlashProve.Proof
