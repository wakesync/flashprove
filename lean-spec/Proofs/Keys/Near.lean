-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Face.Final.DerivedSeedsLaw

/-! The implementation's law for derived randomness, with repeated inputs counted once. -/

open scoped ENNReal
open VerifiableInference VerifiableInference.Derived Prob HashCore.ZK
namespace Proofs.Keys
variable {C α : Type} (D : Derivation C)

theorem near_of_ends {ε y : ℝ≥0∞} (t : Tg C α) (ends : (t.comp D []).Ends (fun xs ns => pr (law D ns) {z | ¬ Clean z.2 xs} ≤ ε) [] [])
    (bias : t.Last D (fun n _ => (n.map (·.bias)).sum ≤ y) [] 0) :
    statisticalDistance (Prob ((t.comp D []).real D [])) (Prob t.forget) ≤ ε + y := by
  rw [funext (prob_eq_lrun _), funext (prob_eq_lrun t.forget)]
  refine distance_le fun E => le_trans ?_ ((add_le_add (ideal_le D _ ends E) le_rfl).trans_eq (add_assoc ..))
  rw [← prob_eq_lrun, ← prob_eq_lrun]
  refine (MeasureTheory.lintegral_mono fun h => (add_zero _).symm.trans_le (comp_bias D h E t [] 0 bias)).trans_eq ?_
  rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const, MeasureTheory.measure_univ, mul_one]
  rfl

theorem unclean_le (long : D.rootBits = 256) {ns} {xs : List BitString} {Q R : ℕ} (first : ParentsFirst ns)
    (apart : ((ns.filterMap (·.node)).map fun u => (u.parent, u.label)).Nodup) (r : kept ns ≤ R) (q : xs.toFinset.card ≤ Q) :
    pr (law D ns) {z | ¬ Clean z.2 xs} ≤ ((Q + R) * R : ℕ) / 2 ^ 256 := by
  have := shared_le D (xs := xs.dedup) first ⟨apart, le_rfl, le_rfl⟩ (xs.card_toFinset ▸ q)
  simp only [Clean, List.mem_dedup] at this ⊢
  refine this.trans ?_
  rw [sharedError, long, ← ENNReal.add_div, ← mul_div_assoc, ← Nat.cast_add, ← Nat.cast_mul, add_assoc]
  exact ENNReal.div_le_div_right (Nat.cast_le.2 (Nat.mul_le_mul (Nat.add_le_add_left r _) r)) _

end Proofs.Keys
