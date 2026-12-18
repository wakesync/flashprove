-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/YardRootsCount.lean: sites that join on the way, with roots and bonds, hide all, with the error in numbers. After KL/YardCount and YardTop. -/
import KL.YardTop
import KL.YardRootsTop
set_option autoImplicit false
set_option linter.ambiguousOpen false
set_option exponentiation.threshold 600
noncomputable section
open scoped ENNReal Classical
namespace FlashProve.Compiler.Kits
open VerifiableInference Ride Counted Star KL
variable [Lifetime] {o s c : ℕ} (few : s ≤ 2 ^ 15) (small : c ≤ 64)
include few small
theorem copy_le' {Q b} (long : b ≤ Lifetime.turns + 2 ^ 18) (le : Q + 2 ^ 70 ≤ Lifetime.turns * c * 2 ^ 53) : hidingErrorWithLinks ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨0, 2 ^ 27 + 5 + 2 * 2 ^ 26 + 8, 2 ^ 25 + 2 ^ 26, 2 ^ 24, 16 * 2 ^ 48 + 64, 2 ^ 54 + 3⟩ 1 ⟨0, s⟩ s Q +
    (4 * 2 ^ 24 * (s * Q + b * b * (4 * 2 ^ 24)) : ℕ) * (1 / 2 ^ 256) ≤ ((s + 8) * (Lifetime.turns * c) * 55 : ℕ) / 2 ^ 179 := by
  have one : 1 ≤ c := by rcases c with _ | c; · omega
                         omega
  have all : ((Q : ℝ≥0∞) + (0 + 1) * (2 * (16 * 2 ^ 48 + 64 : ℕ) + (2 ^ 27 + 5 + 2 * 2 ^ 26 + 8 : ℕ) + 1 + 8) + s * ((2 ^ 54 + 3 : ℕ) + 8 * (2 ^ 24 : ℕ) + 4)) ≤ (Lifetime.turns * c * 2 ^ 53 : ℕ) := by
    exact_mod_cast (show Q + (0 + 1) * (2 * (16 * 2 ^ 48 + 64) + (2 ^ 27 + 5 + 2 * 2 ^ 26 + 8) + 1 + 8) + s * ((2 ^ 54 + 3) + 8 * 2 ^ 24 + 4) ≤ _ by omega)
  simp only [hidingErrorWithLinks, min_self, unloaded le_rfl, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero]
  simp only [zero_add, one_mul] at all ⊢
  grw [all, show b ≤ 2 * Lifetime.turns by have := Lifetime.least; omega, show Q ≤ Lifetime.turns * c * 2 ^ 53 by omega]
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
theorem error_le' {b} (long : b ≤ Lifetime.turns + 2 ^ 18) (some : 0 < K.n) (five : 5 ≤ c) (le : q ≤ Lifetime.turns * (c - 5) * 2 ^ 53) :
    K.error (fun _ => ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩) ⟨w, 2 ^ 27 + 5, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 3⟩ (2 ^ 26) (2 ^ 48) (2 ^ 54) b q ≤ K.n * (((s + 12) * (Lifetime.turns * c) * 55 : ℕ) / 2 ^ 179 + K.n / 2 ^ 154) + 1 / 2 ^ 249 := by
  have := Lifetime.least
  have twice : b ≤ 2 * Lifetime.turns := by omega
  have le' : q + Lifetime.turns * 5 * 2 ^ 53 ≤ Lifetime.turns * c * 2 ^ 53 := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le five; rw [Nat.add_sub_cancel_left] at le; rw [Nat.mul_add, Nat.add_mul]; omega
  obtain ⟨U, e⟩ : ∃ U, Lifetime.turns * c * 2 ^ 53 = U := ⟨_, rfl⟩
  replace le' := le'.trans_eq e
  have most : total K (2 ^ 48) (turn ⟨w, 2 ^ 27 + 5, 2 ^ 25, 2 ^ 24, v, 2 ^ 54 + 3⟩ (2 ^ 48) (2 ^ 54)) b q + K.n * 2 * 2 ^ 48 + 2 * 2 ^ 48 ≤ U := by simp only [total, turn, two]; omega
  have two' {a b c d} (u : a ≤ K.n * c) (v : b ≤ d) : a * b ≤ K.n * (c * d) := (Nat.mul_le_mul u v).trans_eq (Nat.mul_assoc ..)
  have cast {a c : ℕ} (u : a ≤ K.n * c) : (a : ℝ≥0∞) * (1 / 2 ^ 256) ≤ K.n * (c * (1 / 2 ^ 256)) := by rw [← mul_assoc]; exact mul_le_mul_left (by exact_mod_cast u) _
  unfold error hopError; generalize total .. = Q at most
  have k : K.k ≤ K.n * 2 := by omega
  have last {a b c d e f z : ℝ≥0∞} (u : a + f * b + 2 * (c + d + e) ≤ z) (v : 2 * (1 / 2 ^ 250 : ℝ≥0∞) ≤ 1 / 2 ^ 249) : K.n * a + f * (K.n * b) + ((K.n * 2 : ℕ) * c + 2 * (K.n * d + (K.n * e + 1 / 2 ^ 250))) ≤ K.n * z + 1 / 2 ^ 249 :=
    le_of_eq_of_le (by push_cast; ring) (add_le_add (mul_le_mul_right u K.n) v)
  simp only [each, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine (add_le_add (add_le_add (mul_le_mul_right (copy_le' few small long (by simp only [turn, two]; omega)) _) le_rfl) (add_le_add (mul_le_mul' (Nat.cast_le.2 k) (d := (U : ℝ≥0∞) / 2 ^ 240) ?_) (mul_le_mul_right (add_le_add
    (cast (c := U * (17 * 2 ^ 26)) ((add_le_add (add_le_add (two' (c := 6) (d := 4 * U) (by omega) (by omega)) (two' (c := 2 * (2 * 2 ^ 26 + 1)) (d := 4 * U) (Nat.mul_assoc ..).le (by have := Nat.mul_le_mul_right (2 * 2 ^ 26 + 1) (Nat.mul_le_mul_right 2 copies); omega)))
      (two' (d := 2 * U) k (by omega))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega))))
    (add_le_add (cast (c := K.n * (26 * 2 ^ 96) + 2 ^ 20) ((add_le_add (two' (c := 5 * 2 ^ 48 + 2) (d := K.n * (5 * 2 ^ 48 + 2)) (by omega) (by omega)) (add_le_add (add_le_add (two' (d := 2 ^ 17) le_rfl (by omega)) (two' (d := 2 ^ 17) k (by omega)))
      (two' (d := 2 ^ 17) k (by omega)))).trans (by simp only [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)))) le_rfl)) 2))).trans (last ?_ (by in_reals; norm_num))
  · simp only [treeError, Compiler.hidingError, unloaded le_rfl, mul_zero, add_zero, two]
    grw [most]
    have a : (2 ^ 75 : ℝ) ≤ U := by exact_mod_cast (show 2 ^ 75 ≤ U by omega)
    in_reals; linarith
  subst e
  grw [twice]
  have t := Lifetime.real; have b : (5 : ℝ) ≤ c := by exact_mod_cast five
  have u : (Lifetime.turns : ℝ) * 5 ≤ Lifetime.turns * c := mul_le_mul_of_nonneg_left b (by positivity)
  in_reals; linarith [t.1, (Nat.cast_nonneg K.n : (0 : ℝ) ≤ _)]
end FlashProve.Compiler.Kits
namespace FlashProve.Compiler.Yard.Roots
open VerifiableInference Ride Counted Star Kits Keys KL
variable [Lifetime] {V Report Tail : Type} [Fintype Tail] [Nonempty Tail] {Y : Yard V Report Tail} {R : Y.Roots} {x : Y.Secrets} {o s : ℕ}
omit [Lifetime] in
theorem fits {N q F T : ℕ} (a : N ≤ 2 ^ 16) (b : F ≤ 2 ^ 63) (c : q ≤ T * (9 * 2 ^ 50)) (d : 2 ^ 22 ≤ T) : N * (4 * 2 ^ 48 + 7) + (q + F + T * (9 * 2 ^ 48 + 2 * 2 ^ 54 + 2 * 2 ^ 24 + 16)) ≤ T * (6 * 2 ^ 53) - 2 ^ 18 := by omega
/-- **Sites that join, with roots and bonds.** A copy has room for its site's batches and for so many shows. -/
theorem hides (good : Y.Good x ⟨o, s, 0, 1 / 2 ^ 180, 1 / 2 ^ 381⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 2 ^ 24, 2 ^ 48, 2 ^ 54 + 1⟩ ⟨2 * 2 ^ 24 + 1, 4 * 2 ^ 24 + 2, 2 ^ 24, 1, 2 ^ 48, 0⟩ (2 ^ 26) (2 ^ 54))
    (few : s ≤ 2 ^ 15 ∧ Y.firsts none + Y.links none ≤ 2 ^ 16 ∧ Y.masters ≤ Y.copies ∧ Y.copies ≤ 2 ^ 16) {shows places room price} (good' : R.Good places room (1 / 2 ^ 180) (1 / 2 ^ 381) ⟨2 * 2 ^ 25 + 1, 4 * 2 ^ 25 + 2, 2 ^ 25, 1, 2 ^ 53 + 2 ^ 48, 0⟩ (2 ^ 25) (2 ^ 53 + 2 ^ 48) price)
    (small : (R.m ≤ 32 ∧ R.k ≤ 32 ∧ price ≤ 2 ^ 57) ∧ shows ≠ 0 ∧ places ≤ shows * o ∧ (Y.firsts none + Y.links none) * shows ≤ 2 ^ 18 ∧ ∀ i, (Y.budget i).batches + shows ≤ s) {t t' : R.Secrets} (ready : Ready t x.1 (1 / 2 ^ 180)) (ready' : Ready t' Y.model.blank (1 / 2 ^ 180))
    {q} (le : q ≤ Lifetime.turns * (9 * 2 ^ 50)) (p) : Below (service t x).world ((program t' Y.blank).world (Y.tells x)) ⟨Y.takes, Lifetime.turns, q, p⟩
      (Yard.error (Y.firsts none + Y.links none) Y.copies s + ((Y.firsts none + Y.links none + 1) * Lifetime.turns : ℕ) / 2 ^ 158) := fun run E => by
  have t := Lifetime.least; have room := good.room none; obtain ⟨⟨m, k, cheap⟩, some', wide, shown, cap⟩ := small
  have most : s ≤ Lifetime.turns := by omega
  have big : shows ≤ s := let ⟨i⟩ := good.some.1; le_add_self.trans (cap i)
  have n : Y.firsts none - 1 + 1 + Y.links none = Y.firsts none + Y.links none := by omega
  have files : R.m * (2 ^ 53 + 2 ^ 48 + 2) + R.k * (price + 2) ≤ 2 ^ 63 := (add_le_add (Nat.mul_le_mul_right _ m) (Nat.mul_le_mul k (Nat.add_le_add_right cheap 2))).trans (by norm_num)
  have more : R.m * (2 ^ 53 + 2 ^ 48 + 2) + R.k * (2 ^ 53 + 2 ^ 48 + (2 ^ 25 * 2 ^ 41 + 5)) ≤ 2 ^ 72 := (add_le_add (Nat.mul_le_mul_right _ m) (Nat.mul_le_mul_right _ k)).trans (by norm_num)
  let g link := (good.modelLone link).some
  have b := guardsEarly (ε := ((s + 12) * (Lifetime.turns * 11) * 55 : ℕ) / 2 ^ 179 + Lifetime.turns * 17 / 2 ^ 179) (N := Lifetime.turns * (6 * 2 ^ 53) - 2 ^ 18) (p := p) (q := q + (R.m * (2 ^ 53 + 2 ^ 48 + 2) + R.k * (price + 2))) (good := good) (by norm_num) most (fun Q u g y L v => ?_)
    (fits (n.trans_le few.2.1) files le t) good.anyOne.some.1 Y.takes
  · have a := below good' good g (most := s - shows) (shows := shows) ready ready' (by norm_num) (by norm_num) (fun i => Nat.le_sub_of_add_le (cap i)) some' wide (Nat.sub_add_cancel big).le (by omega) _ b
    refine (a run E).trans (add_le_add le_rfl ?_)
    have one := Kits.error_le' (K := Joint.wide (Lode.thin g (Y.firsts none - 1) (Y.links none) (s - shows)) (fun _ => shows) fun _ _ _ => []) (c := 9) (s := s) (o := o) (b := Lifetime.turns + ∑ _ : Fin Y.size, shows) (w := 2 * 2 ^ 24 + 1 + (2 * 2 ^ 24 + 1) + (0 + 2)) (v := 2 * 2 ^ 48 + 9)
      (q := q + (4 * Y.size + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) + (R.m * (2 ^ 53 + 2 ^ 48 + 2) + R.k * (2 ^ 53 + 2 ^ 48 + (2 ^ 25 * 2 ^ 41 + 5))) + Y.size * (2 ^ 48 + 4)) few.1 (by norm_num) rfl (by show Y.size ≤ _; simp only [size]; omega) (fun _ => Nat.sub_add_cancel big)
      (by simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, size, n]; omega) (by show 0 < Y.size; simp only [size]; omega) (by norm_num) (by simp only [size, n]; omega)
    have two := Joint.bondError_le (S := Lode.star g (Y.firsts none - 1) (Y.links none) (s - shows) (R.onRow g (s - shows)) place) (n := Y.size) (start := Y.size * (9 * 2 ^ 48 + 18)) (turn := 2 ^ 55)
      (q := q + (4 * Y.size + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) + Lifetime.turns * (16 * 2 ^ 48 + 64 * 2 ^ 24 + 64)) m k (by simp only [size]; omega) (Nat.mul_le_mul_left _ (by norm_num)) le_rfl (by simp only [size, n]; omega)
    refine (add_le_add (add_le_add (add_le_add one (mul_le_mul_right (le_of_eq_of_le ?_ two) 2)) le_rfl) le_rfl).trans ?_
    · have e : q + (4 * Y.size + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) + Lifetime.turns * (16 * 2 ^ 48 + 2 * 2 ^ 54 + 64 * 2 ^ 24 + 64) = q + (4 * Y.size + Lifetime.turns * (5 * 2 ^ 48 + 2 ^ 54 + 12)) + Lifetime.turns * (16 * 2 ^ 48 + 64 * 2 ^ 24 + 64) + Lifetime.turns * 2 ^ 55 := by omega
      simp only [Joint.bondError, Kits.turn, turnCost, e]
    simp only [apartError, At.strand, size, Yard.error, n]
    grw [few.2.2.1]
    generalize Y.firsts none + Y.links none = m at *
    have c : (Y.copies : ℝ) ≤ 2 ^ 16 := by exact_mod_cast few.2.2.2
    have d : (0 : ℝ) ≤ Y.copies * (Lifetime.turns * s) := by positivity
    have e : (0 : ℝ) ≤ Y.copies * Lifetime.turns := by positivity
    have f : (0 : ℝ) ≤ m * m := by positivity
    have u : (0 : ℝ) ≤ Lifetime.turns := by positivity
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
end FlashProve.Compiler.Yard.Roots
