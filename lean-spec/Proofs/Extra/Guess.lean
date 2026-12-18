-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Proofs.Core.Alike
import Proofs.Goals.ExtraScores

/-! A simulator that is told one of few instances has few different runs. -/

noncomputable section
open scoped ENNReal Classical
namespace Proofs.Extra.Guess
open Statements MeasureTheory Proofs.Core.At Proofs.Core.Alike

variable {ι α β : Type} (h : Hash)

def mass (I : Finset ι) (a : ι → RandomizedAlgorithm β) (g : β → Option ι) : ℝ≥0∞ := ∑ i ∈ I, ((a i).run h).toOuterMeasure {y | g y = some i}

variable {h}
theorem mass_pure (I : Finset ι) (y : β) (g) : mass h I (fun _ => pure y) g ≤ 1 := by
  simp only [mass, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
  cases g y with
  | none => simp
  | some j => simp only [Option.some.injEq, Finset.sum_ite_eq]; split <;> simp

theorem mass_bind {I : Finset ι} (a : RandomizedAlgorithm α) {f : ι → α → RandomizedAlgorithm β} {g B} (le : ∀ x, mass h I (f · x) g ≤ B) :
    mass h I (fun i => a >>= f i) g ≤ B := by
  simp only [mass, RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply] at *
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [← Finset.mul_sum]
  refine (ENNReal.tsum_le_tsum fun x => mul_le_mul' le_rfl (le x)).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem mass_steps [Finite ι] {K X Pf State : Type} {W : ι → Type} {answer} {prove : State → X → RandomizedAlgorithm (Pf × State)}
    {Z : ∀ i, InstanceView K X Pf → Option (X × W i)} {m : ℕ} (pos : 1 ≤ m) (few : ∀ v, (Set.range fun i => (Z i v).map (·.1)).ncard ≤ m) (out : InstanceView K X Pf → β) (g)
    (V : InstanceVerifier X Pf) : ∀ (I : Finset ι) k v s,
      mass h I (fun i => V.steps (.sample · .done) answer (fun s x _ => prove s x) (Z i) k v s >>= fun v => pure (out v)) g ≤ m ^ k := by
  have one k : (1 : ℝ≥0∞) ≤ m ^ k := one_le_pow₀ (by exact_mod_cast pos)
  induction V with
  | stop => intro I k v s; simp only [InstanceVerifier.steps, pure_bind]; exact (mass_pure ..).trans (one k)
  | query q next ih => intro I k v s; simp only [InstanceVerifier.steps, bind_assoc]; exact mass_bind _ fun x => ih ..
  | sample b next ih => intro I k v s; simp only [InstanceVerifier.steps, bind_assoc]; exact mass_bind _ fun x => ih ..
  | requestProof next ih =>
    rintro I (_ | k) v s
    · simp only [InstanceVerifier.steps, pure_bind]; exact (mass_pure ..).trans (one 0)
    let c i := (Z i v).map (·.1)
    have card : (I.image c).card ≤ m := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard (by simp only [Finset.coe_image]; exact Set.image_subset_range ..) (Set.finite_range _)).trans (few v)
    rw [mass, ← Finset.sum_fiberwise_of_maps_to (g := c) fun i => Finset.mem_image_of_mem c]
    refine (Finset.sum_le_card_nsmul _ _ ((m : ℝ≥0∞) ^ k) fun o _ => ?_).trans ?_; swap
    · rw [nsmul_eq_mul, pow_succ']; gcongr
    obtain _ | x := o
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i mem => ?_)) ((mass_pure (h := h) _ (out v) g).trans (one k))
      have e : Z i v = none := Option.map_eq_none_iff.1 (Finset.mem_filter.1 mem).2
      simp only [InstanceVerifier.steps, e, pure_bind]
    · refine le_trans (le_of_eq (Finset.sum_congr rfl fun i mem => ?_)) (mass_bind (h := h) (prove s x) fun y => ih x y.1 _ k { v with proofs := v.proofs ++ [(x, y.1)] } y.2)
      obtain ⟨⟨_, u⟩, e, rfl⟩ := Option.map_eq_some_iff.1 (Finset.mem_filter.1 mem).2
      simp only [InstanceVerifier.steps, e, bind_assoc]

theorem sum_lintegral_le {Ω} [MeasurableSpace Ω] (μ : Measure Ω) (I : Finset ι) (f : ι → Ω → ℝ≥0∞) : ∑ i ∈ I, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ I, f i x ∂μ := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I new ih => simp only [Finset.sum_insert new]; exact (add_le_add le_rfl ih).trans (le_lintegral_add ..)

theorem _root_.Proved.instancesTellLittle : delta% Statements.Goal.instancesTellLittle := by
  intro Parameters Keys K X Pf index n Z S N ζ hides n₀ n₁ n₂ k m picker guess
  let g (y : Shown Keys K X Pf) := y.map fun x => guess x.1 x.2.1 x.2.2.1 x.2.2.2
  have near i := tsub_le_iff_left.1 (max_le_iff.1 (iSup_le_iff.1 (half (hides i) picker fun _ x => x.1 i) {y | g y = some i})).1
  refine ENNReal.div_le_of_le_mul ((Finset.sum_le_sum fun i _ => le_of_eq_of_le ?_ (near i)).trans ?_)
  · refine lintegral_congr fun h => ?_
    simp only [RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply]
    refine tsum_congr fun | (none, _) => ?_ | (some ⟨_, _, _⟩, _) => ?_
    · simp [g]
    · simp only [g, Option.elim_some, RandomizedAlgorithm.run_bind, PMF.toOuterMeasure_bind_apply, RandomizedAlgorithm.run_pure, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, Option.map_some, Option.some.injEq]
  rw [Finset.sum_add_distrib, add_mul, ENNReal.div_mul_cancel (by simp) (by simp), Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_comm, Nat.cast_succ]
  refine add_le_add ((sum_lintegral_le ..).trans ((lintegral_mono (g := fun _ => (m : ℝ≥0∞) ^ k) fun h => ?_).trans_eq (by simp))) le_rfl
  refine mass_bind (h := h) (g := g) _ fun | (none, _) => ?_ | (some ⟨pp, keys, x⟩, _) => ?_
  · simp [mass, g]
  simp only [Option.elim_some, ideal, bind_assoc, (x.2.1 _).1, (x.2.1 _).2]
  refine mass_bind _ fun y => ?_
  have pos : 1 ≤ m := le_trans ((Set.ncard_pos (Set.finite_range _)).2 (Set.range_nonempty _)) (x.2.2 { key := y.1 })
  refine (mass_steps pos x.2.2 _ g _ _ _ _ _).trans (pow_le_pow_right₀ (by exact_mod_cast pos) ((x.1 0).few.trans (min_le_left ..)))

end Proofs.Extra.Guess
