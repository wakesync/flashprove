-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DrawnArgument.lean: a committer that first draws which of several committers it is, and keeps the number in its key. After KL/Drawn. -/
import KL.Single
noncomputable section
namespace CommitAndProve
open MeasureTheory
open scoped ENNReal
variable {lam n : ℕ} {I X W PP IVK ISK Pf : Type}

variable {R : IndexedRelation I X W PP} {A : Fin (n + 1) → Argument lam I X W IVK ISK Pf} {S : Fin (n + 1) → Simulator lam PP IVK X Pf}
theorem Pr_mean {α : Type} {c : OracleAlgorithm lam α} {d : Fin (n + 1) → OracleAlgorithm lam α} (e : ∀ f, c.run f = (PMF.uniformOfFintype _).bind fun k => (d k).run f) (E) :
    Pr c (fun _ => E) = ∑ k, PMF.uniformOfFintype (Fin (n + 1)) k * Pr (d k) fun _ => E := by
  simp only [Pr, PrCoins, e, ← lintegral_const_mul _ (measurable_prob_run ..)]
  rw [← lintegral_finsetSum _ fun _ _ => (measurable_prob_run ..).const_mul _]
  exact lintegral_congr fun h => by rw [prob, PMF.toOuterMeasure_bind_apply, tsum_fintype]; rfl
end CommitAndProve
