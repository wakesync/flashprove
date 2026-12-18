-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardTop.lean: sites that join on the way hide all, with the error in numbers. -/
import KL.YardBelow
import KL.YardGuard
import KL.YardCount
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option exponentiation.threshold 600
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Yard
open VerifiableInference Ride Counted Star Kits Keys KL
variable [Lifetime]
/-- The error, by the copies of the weights and of all safeguards that the masters have room for, and the batches of a copy. -/
def error (model guards serves : ℕ) : ℝ≥0∞ := ((495 * model + 1213 * guards) * (serves + 12) * Lifetime.turns : ℕ) / 2 ^ 179 + (model ^ 2 : ℕ) / 2 ^ 153 + 1 / 2 ^ 230
variable {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {x : Y.Secrets} {o s : ℕ}
theorem hides (good : Y.Good x ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 48, 0⟩ (2 ^ 26) (2 ^ 54))
    (few : s ≤ 2 ^ 15 ∧ Y.firsts none + Y.links none ≤ 2 ^ 16 ∧ Y.masters ≤ Y.copies ∧ Y.copies ≤ 2 ^ 16) {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (p) :
    Below (Y.service x).world ((Y.program Y.blank).world (Y.tells x)) ⟨Y.takes, Lifetime.turns, q, p⟩ (error (Y.firsts none + Y.links none) Y.copies s) := fun run E => by
  have t := Lifetime.least; have room := good.room none
  have most : s ≤ Lifetime.turns := by omega
  have a := at_model good (fun link => (good.modelLone link).some) (by norm_num) most q p
  have b := guards (ε := ((s + 12) * (Lifetime.turns * 11) * 55 : ℕ) / 2 ^ 179 + Lifetime.turns * 17 / 2 ^ 179) (N := Lifetime.turns * (6 * 2 ^ 53) - 2 ^ 18) (p := p) (q := q) (good := good) (by norm_num) most (fun Q u g y L v => ?_) (by simp only [cost]; omega)
  · refine ((a.trans b) run E).trans (add_le_add le_rfl ((add_comm ..).trans_le ?_))
    have n : Y.firsts none - 1 + 1 + Y.links none = Y.firsts none + Y.links none := by omega
    refine (add_le_add (add_le_add (Kits.error_le (K := Lode.toy (fun link => (good.modelLone link).some) (Y.firsts none - 1) (Y.links none)) (c := 9) (s := s) (o := o) few.1 (by norm_num) rfl (by show Y.firsts none - 1 + 1 + Y.links none ≤ _; omega) (fun _ => rfl) (by show 0 < Y.firsts none - 1 + 1 + Y.links none; omega) (by norm_num)
      (show q + (4 * (Y.firsts none - 1 + 1 + Y.links none) + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) ≤ _ by omega)) le_rfl) le_rfl).trans ?_
    simp only [apartError, At.strand, size, error, show (Lode.toy (fun link => (good.modelLone link).some) (Y.firsts none - 1) (Y.links none)).n = Y.firsts none - 1 + 1 + Y.links none from rfl, n]
    grw [few.2.2.1]
    generalize Y.firsts none + Y.links none = m at *
    have c : (Y.copies : ℝ) ≤ 2 ^ 16 := by exact_mod_cast few.2.2.2
    have d : (0 : ℝ) ≤ Y.copies * (Lifetime.turns * s) := by positivity
    have e : (0 : ℝ) ≤ Y.copies * Lifetime.turns := by positivity
    have f : (0 : ℝ) ≤ m * m := by positivity
    in_reals; linarith
  have := good.room (some g)
  refine (add_le_add (Kits.errorAt_le (c := 11) (s := s) (o := o) few.1 (by norm_num) rfl (by show Y.room g ≤ _; omega) (fun _ => rfl) (by show 0 < Y.room g; unfold Yard.room; omega) (by norm_num) (by omega)) le_rfl).trans ?_
  rw [add_right_comm, mul_add]
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  have w : Y.room g * 2 * (Y.room g * 2) * (2 * At.strand (2 ^ 48) At.size) ≤ Y.room g * (Lifetime.turns * (17 * 2 ^ 77)) := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; refine Nat.mul_le_mul_left _ ?_
    have a : 2 * At.strand (2 ^ 48) At.size ≤ Lifetime.turns * (1060 * 2 ^ 53) := by
      have z : At.size ≤ Lifetime.turns * (6 * 2 ^ 53) := by omega
      unfold At.strand; generalize At.size = S at z; clear * - z t; generalize Lifetime.turns = T at *; zify at z t ⊢; linarith
    have c : Y.room g * 2 ≤ 2 ^ 17 := by have := few.2.2.2; clear * - v this; generalize Y.room g = r at *; omega
    refine (Nat.mul_le_mul_left 2 (Nat.mul_le_mul c a)).trans ?_
    generalize Lifetime.turns = t; zify; linarith [Nat.cast_nonneg (α := ℤ) t]
  simp only [meetError]; grw [w]
  in_reals; linarith
end FlashProve.Compiler.Yard
