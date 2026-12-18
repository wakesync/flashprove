-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.Code.Equality
import Proofs.Core.Sound

/-! Tie, stability and soundness, in one experiment. -/

noncomputable section
open scoped Classical ENNReal
namespace Proofs.Extra.Equal
open Statements

theorem wider {α} (a : RandomizedAlgorithm α) : ∀ {n m}, a.QueryBound n → n ≤ m → a.QueryBound m := by
  induction a with
  | done => exact fun _ _ => trivial
  | query _ _ ih => rintro (_ | n) (_ | m) h le; exacts [h, h.elim, by omega, fun x => ih x (h x) (by omega)]
  | sample _ _ ih => exact fun h le x => ih x (h x) le

theorem measurable {α} (a : RandomizedAlgorithm α) (s) : Measurable fun h => (a.run h).toOuterMeasure s := by
  have := CommitAndProve.measurable_prob_run a.toSrc.toCommitAndProve s
  simpa only [VerifiableInference.RandomizedOracleAlgorithm.run_toCommitAndProve, RandomizedAlgorithm.run_toSrc] using! this

theorem three {α β γ δ ζ} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {k : α → PMF δ} {m : α → PMF ζ} {s t u v}
    (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t + (k a).toOuterMeasure u + (m a).toOuterMeasure v) :
    (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t + (p.bind k).toOuterMeasure u + (p.bind m).toOuterMeasure v := by
  simp only [PMF.toOuterMeasure_bind_apply, ← ENNReal.tsum_add, ← mul_add]
  exact ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (le a)

theorem at_most_one {α} (p : PMF α) (s) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply]; exact (ENNReal.tsum_le_tsum fun a => Set.indicator_le_self _ _ a).trans_eq p.tsum_coe

end Proofs.Extra.Equal
