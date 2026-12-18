-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Statements.DecodingRules
import Statements.Repeated
import KL.FewSeeds
import Proofs.Base.Algorithms
import Proofs.Earlier.SoundOnRequests

/-! Soundness with a seed that is drawn after the commitments. -/

set_option exponentiation.threshold 400
noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.FewReplies
open Statements MeasureTheory Finset KL

theorem close_of_meets {D : Eval.Scored} (standard : IsStandard D) {R k} {r : Eval.Request} (well : r.WellFormed R none k) (meets : D.IsMet R r) (warm : r.temperature = 256) {a} (level : a ∈ r.score.sum_level) :
    r.reply ∈ closeReplies R (Eval.noiseNumber r.seed) r.prompt r.reply.length a := by
  have := meets.1 a level
  simp only [standard.1, Eval.vec_get] at this
  refine ⟨rfl, fun u m => well.2.2.1 u (List.mem_append_right _ m), le_of_eq_of_le ?_ (this.trans_eq (by push_cast; rfl))⟩
  simp only [Eval.Run.gap, Eval.vec_get, Eval.noiseAt, warm, Nat.mul_zero, Nat.zero_div, Nat.mul_div_cancel _ (by norm_num : 0 < 256), Nat.cast_zero, add_zero]; rfl

theorem log_map {α β} (f : α → β) (a : RandomizedAlgorithm α) : (a >>= fun x => pure (f x)).withTrace = a.withTrace >>= fun y => pure (f y.1, y.2) := by
  induction a with
  | done => rfl
  | sample b k ih => exact congrArg (RandomizedAlgorithm.sample b) (funext ih)
  | query q k ih =>
    refine congrArg (RandomizedAlgorithm.query q) (funext fun r => ?_)
    simp only [RandomizedAlgorithm.bind_eq, ih, bind_assoc]; rfl

theorem bound_map {α β} (f : α → β) {a : RandomizedAlgorithm α} {n} (u : a.QueryBound n) : (a >>= fun x => pure (f x)).QueryBound n := by
  induction a generalizing n with
  | done => trivial
  | sample b k ih => exact fun x => ih x (u x)
  | query q k ih => cases n; exacts [u.elim, fun x => ih x (u x)]

theorem outer_bind_le {α β γ} (p : PMF α) {f : α → PMF β} {g : α → PMF γ} {s t}
    (le : ∀ a, (f a).toOuterMeasure s ≤ (g a).toOuterMeasure t) : (p.bind f).toOuterMeasure s ≤ (p.bind g).toOuterMeasure t := by
  simp only [PMF.toOuterMeasure_bind_apply]; gcongr with a; exact le a

theorem bind_le {α β γ : Type} {p : PMF α} {f : α → PMF β} {g : α → PMF γ} {E E'} (B : Set α) (h : ∀ x ∉ B, (f x).toOuterMeasure E ≤ (g x).toOuterMeasure E') :
    (p.bind f).toOuterMeasure E ≤ (p.bind g).toOuterMeasure E' + p.toOuterMeasure B := by
  refine (KL.Ends.bind_le (δ := B.indicator 1) fun x => ?_).trans_eq (congrArg _ ?_)
  · by_cases m : x ∈ B
    · rw [Set.indicator_of_mem m]; exact le_add_left ((measure_mono (Set.subset_univ _)).trans ((PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)).le)
    · exact le_add_right (h x m)
  · rw [PMF.toOuterMeasure_apply]
    exact tsum_congr fun x => by by_cases m : x ∈ B <;> simp [m]

theorem drawn (h : Hash) (P : ℕ → Prop) : ((RandomizedAlgorithm.sample (2 ^ 256 - 1) fun d => .done d.val).run h).toOuterMeasure {s | P s} =
    ({seed : Fin (2 ^ 256) | P seed}.ncard : ℝ≥0∞) / 2 ^ 256 :=
  (congrArg (PMF.toOuterMeasure · _) (RandomizedAlgorithm.run_toSrc h (.sample _ fun d => .done d.val)).symm).trans (KL.Ends.share_eq h P)

end Proofs.Extra.FewReplies
