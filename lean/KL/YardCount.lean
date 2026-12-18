-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardCount.lean: the errors of KL/Kits for a row of copies, in numbers. -/
import KL.AfterTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option exponentiation.threshold 600

noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star KL
macro "in_reals" : tactic => `(tactic| set_option exponentiation.threshold 600 in (
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one, ENNReal.toReal_zero, ENNReal.toReal_natCast]
  try simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]))
theorem unloaded {serves k} (le : k ≤ serves) : overload 1 serves k = 0 := by
  rw [overload, eventProbability, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_right]
  rintro choice ⟨copy, many⟩
  exact absurd (many.trans_le ((Finset.card_le_univ _).trans ((Fintype.card_fin _).le.trans le))) (lt_irrefl _)
variable [Lifetime] {o s c : ℕ} (few : s ≤ 2 ^ 15) (small : c ≤ 64)
include few small
/-- One copy, beside Q queries. -/
theorem copy_le {Q} (le : Q + 2 ^ 70 ≤ Lifetime.turns * c * 2 ^ 53) : hidingErrorWithLinks ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨0, 2 ^ 27 + 4 + 2 * 2 ^ 26 + 8, 2 ^ 25 + 2 ^ 26, 2 ^ 24, 16 * 2 ^ 48 + 64, 2 ^ 54 + 1⟩ 1 ⟨0, s⟩ s Q +
    (4 * 2 ^ 24 * (s * Q + Lifetime.turns * Lifetime.turns * (4 * 2 ^ 24)) : ℕ) * (1 / 2 ^ 256) ≤ ((s + 8) * (Lifetime.turns * c) * 55 : ℕ) / 2 ^ 179 := by
  have one : 1 ≤ c := by rcases c with _ | c; · omega
                         omega
  have all : ((Q : ℝ≥0∞) + (0 + 1) * (2 * (16 * 2 ^ 48 + 64 : ℕ) + (2 ^ 27 + 4 + 2 * 2 ^ 26 + 8 : ℕ) + 1 + 8) + s * ((2 ^ 54 + 1 : ℕ) + 8 * (2 ^ 24 : ℕ) + 4)) ≤ (Lifetime.turns * c * 2 ^ 53 : ℕ) := by
    exact_mod_cast (show Q + (0 + 1) * (2 * (16 * 2 ^ 48 + 64) + (2 ^ 27 + 4 + 2 * 2 ^ 26 + 8) + 1 + 8) + s * ((2 ^ 54 + 1) + 8 * 2 ^ 24 + 4) ≤ _ by omega)
  simp only [hidingErrorWithLinks, min_self, unloaded le_rfl, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero]
  simp only [zero_add, one_mul] at all ⊢
  grw [all, show Q ≤ Lifetime.turns * c * 2 ^ 53 by omega]
  have t := Lifetime.real; have a : (s : ℝ) ≤ 2 ^ 15 := by exact_mod_cast few
  have b : (1 : ℝ) ≤ c := by exact_mod_cast one
  have d : (c : ℝ) ≤ 64 := by exact_mod_cast small
  have e : (0 : ℝ) ≤ s := by positivity
  have u : (Lifetime.turns : ℝ) ≤ Lifetime.turns * c := le_mul_of_one_le_right (by positivity) b
  have v : (0 : ℝ) ≤ s * (Lifetime.turns * c) := by positivity
  have w : s * 2 ^ 22 ≤ s * ((Lifetime.turns : ℝ) * c) := mul_le_mul_of_nonneg_left (t.1.trans u) e
  in_reals
  linarith [t.1, t.2.1, t.2.2.2]
variable {Report Tail : Type} [Fintype Tail] [Nonempty Tail] {K : Kits Report Tail} (two : K.k = 2) (copies : K.n ≤ 2 ^ 16) (each : ∀ e, (K.life e).batches = s) {w v q : ℕ}
include two copies each
/-- **A row under a table.** -/
theorem errorAt_le [Star.At.Given] (some : 0 < K.n) (five : 5 ≤ c) (le : q + Star.At.size ≤ Lifetime.turns * (c - 5) * 2 ^ 53) :
    At.error K (fun _ => ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨w, 2 ^ 27 + 4, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 1⟩ (2 ^ 26) (2 ^ 48) (2 ^ 54) Lifetime.turns q ≤ K.n * (((s + 12) * (Lifetime.turns * c) * 55 : ℕ) / 2 ^ 179) + 2 * Star.At.law Star.At.stuck := by
  have := Lifetime.least
  have le' : q + Star.At.size + Lifetime.turns * 5 * 2 ^ 53 ≤ Lifetime.turns * c * 2 ^ 53 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le five; rw [Nat.add_sub_cancel_left] at le; rw [Nat.mul_add, Nat.add_mul]; omega
  obtain ⟨U, e⟩ : ∃ U, Lifetime.turns * c * 2 ^ 53 = U := ⟨_, rfl⟩
  replace le' := le'.trans_eq e
  have big : U ≤ 2 ^ 89 := e ▸ (Nat.mul_le_mul_right _ (Nat.mul_le_mul Lifetime.most small)).trans (by norm_num)
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 27 + 4, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 1⟩ (2 ^ 48) (2 ^ 54)) Lifetime.turns q + K.n * 2 * 2 ^ 48 + 2 * 2 ^ 48 + Star.At.size ≤ U := by simp only [total, turn, two]; omega
  have two' {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  unfold At.error hopError; generalize total .. = Q at most
  have k : K.k ≤ K.n * 2 := by omega
  have f : 3 * Q + K.k * 3 + 2 * Star.At.size ≤ 4 * U := by omega
  have last {a b c d e f g z : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ z) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + g))) ≤ K.n * z + 2 * g :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u K.n) le_rfl)
  simp only [each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine (add_le_add (add_le_add (mul_le_mul_right (copy_le few small (by simp only [turn, two]; omega)) _) le_rfl) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (U : ℝ≥0∞) / 2 ^ 240) ?_) (mul_le_mul_right (add_le_add
    (cast (c := U * (17 * 2 ^ 26)) ((add_le_add (add_le_add (add_le_add (two' (c := 6) (by omega) f) (two' (c := 2 * (2 * 2 ^ 26 + 1)) (d := 4 * U) (Nat.mul_assoc ..).le (by have := Nat.mul_le_mul_right (2 * 2 ^ 26 + 1) (Nat.mul_le_mul_right 2 copies); omega))) (two' (d := 2 * U) k (by omega)))
      (At.early_le k (show _ ≤ U by omega))).trans (by rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]; refine Nat.mul_le_mul_left _ ?_; have : 2 ^ 75 ≤ U := (by omega); clear * - this; zify at this ⊢; linarith)))
    (add_le_add (cast (c := U * 2 ^ 27) ((add_le_add (At.meets_le k copies (show _ ≤ U by omega)) (add_le_add (add_le_add (two' (d := 2 ^ 17) le_rfl (by omega)) (two' (d := 2 ^ 17) k (by omega)))
      (two' (d := 2 ^ 17) k (by omega)))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))) le_rfl)) 2))).trans (last ?_)
  · simp only [treeError, Compiler.hidingError, unloaded le_rfl, mul_zero, add_zero, two]
    grw [most]
    have a : (2 ^ 75 : ℝ) ≤ U := by exact_mod_cast (show 2 ^ 75 ≤ U by omega)
    in_reals; linarith
  subst e
  have t := Lifetime.real; have b : (5 : ℝ) ≤ c := by exact_mod_cast five
  have u : (Lifetime.turns : ℝ) * 5 ≤ Lifetime.turns * c := mul_le_mul_of_nonneg_left b (by positivity)
  in_reals; linarith [t.1]
/-- **A row from the start.** -/
theorem error_le (some : 0 < K.n) (five : 5 ≤ c) (le : q ≤ Lifetime.turns * (c - 5) * 2 ^ 53) :
    K.error (fun _ => ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨w, 2 ^ 27 + 4, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 1⟩ (2 ^ 26) (2 ^ 48) (2 ^ 54) Lifetime.turns q ≤ K.n * (((s + 12) * (Lifetime.turns * c) * 55 : ℕ) / 2 ^ 179 + K.n / 2 ^ 154) + 1 / 2 ^ 249 := by
  have := Lifetime.least
  have le' : q + Lifetime.turns * 5 * 2 ^ 53 ≤ Lifetime.turns * c * 2 ^ 53 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le five; rw [Nat.add_sub_cancel_left] at le; rw [Nat.mul_add, Nat.add_mul]; omega
  obtain ⟨U, e⟩ : ∃ U, Lifetime.turns * c * 2 ^ 53 = U := ⟨_, rfl⟩
  replace le' := le'.trans_eq e
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 27 + 4, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 1⟩ (2 ^ 48) (2 ^ 54)) Lifetime.turns q + K.n * 2 * 2 ^ 48 + 2 * 2 ^ 48 ≤ U := by simp only [total, turn, two]; omega
  have two' {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  unfold error hopError; generalize total .. = Q at most
  have k : K.k ≤ K.n * 2 := by omega
  have last {a b c d e f z : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ z) (v : 2 * (1 / 2 ^ 250 : ℝ≥0∞) ≤ 1 / 2 ^ 249) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + 1 / 2 ^ 250))) ≤ K.n * z + 1 / 2 ^ 249 :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u K.n) v)
  simp only [each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine (add_le_add (add_le_add (mul_le_mul_right (copy_le few small (by simp only [turn, two]; omega)) _) le_rfl) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (U : ℝ≥0∞) / 2 ^ 240) ?_) (mul_le_mul_right (add_le_add
    (cast (c := U * (17 * 2 ^ 26)) ((add_le_add (add_le_add (two' (c := 6) (d := 4 * U) (by omega) (by omega)) (two' (c := 2 * (2 * 2 ^ 26 + 1)) (d := 4 * U) (Nat.mul_assoc ..).le (by have := Nat.mul_le_mul_right (2 * 2 ^ 26 + 1) (Nat.mul_le_mul_right 2 copies); omega)))
      (two' (d := 2 * U) k (by omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := K.n * (26 * 2 ^ 96) + 2 ^ 20) ((add_le_add (two' (c := 5 * 2 ^ 48 + 2) (d := K.n * (5 * 2 ^ 48 + 2)) (by omega) (by omega)) (add_le_add (add_le_add (two' (d := 2 ^ 17) le_rfl (by omega)) (two' (d := 2 ^ 17) k (by omega)))
      (two' (d := 2 ^ 17) k (by omega)))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))) le_rfl)) 2))).trans (last ?_ (by in_reals; norm_num))
  · simp only [treeError, Compiler.hidingError, unloaded le_rfl, mul_zero, add_zero, two]
    grw [most]
    have a : (2 ^ 75 : ℝ) ≤ U := by exact_mod_cast (show 2 ^ 75 ≤ U by omega)
    in_reals; linarith
  subst e
  have t := Lifetime.real; have b : (5 : ℝ) ≤ c := by exact_mod_cast five
  have u : (Lifetime.turns : ℝ) * 5 ≤ Lifetime.turns * c := mul_le_mul_of_nonneg_left b (by positivity)
  in_reals; linarith [t.1, (Nat.cast_nonneg K.n : (0 : ℝ) ≤ _)]
end FlashProve.Compiler.Kits
