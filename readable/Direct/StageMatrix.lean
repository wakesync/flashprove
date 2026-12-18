-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The checks of a listed matrix: distance, and room for the syndromes of bits. -/
import Direct.StageLayout
import Direct.IndexMeaning
noncomputable section
open scoped Classical NNRat
namespace Readable.Matrix
open Finset KL KL.Run KL.Dist Direct
variable {F : Type} [Field F] (A : Matrix) (string : Raw)
/-- Queries that take one place from each group of g miss so many places and one more with chance at most 2 ^ -113. -/
def errorsOf (g : ℕ) : ℕ := if g = 16 then 1213 else if g = 32 then 2467 else 4973
theorem misses {g} (h : g ∈ [16, 32, 64]) : (((g - 1 : ℕ) : ℚ≥0) / g) ^ (errorsOf g + 1) ≤ 1 / 2 ^ 113 := by
  have key : ∀ g ∈ [16, 32, 64], (g - 1) ^ (errorsOf g + 1) * 2 ^ 113 ≤ 1 * g ^ (errorsOf g + 1) := by decide +kernel
  have pos : 0 < g := by revert g; decide
  have := key g h
  generalize errorsOf g + 1 = n at *
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; exact_mod_cast this
theorem listed_sizes : ∀ A ∈ matrices, A.g ∈ [16, 32, 64] ∧ A.syndromes = A.kind.shape.sums ∧ A.bound = A.kind.shape.bound ∧
    0 < A.committed ∧ A.committed < 16 ∧ A.width ≤ 64 := by decide +kernel
/-- The stacked matrix, by row and column. -/
def stack (l : List ℕ) : F := A.entry string (l.headD 0 / A.places) (l.headD 0 % A.places) (l.getD 1 0)
/-- **The distances** that a good string gives. -/
def Far (F : Type) [Field F] : Prop := partF (F := F) (A.stack string) (2 * A.places) A.syndromes A.committed (2 * errorsOf A.g) ∧
  partF (F := F) (A.stack string) (2 * A.places) A.syndromes 16 (3 * errorsOf A.g)
def checks (cards : ℕ) (σ : List ℕ → F) (sides : ℕ) : Checks F := ⟨A.syndromes, A.committed, A.signed string cards σ, fun o =>
  2 ^ (A.width - 1) - 2⁻¹ * ∑ s ∈ .range sides, ∑ x ∈ .range A.places, A.signed string cards σ s x o⟩
variable {A string} {L : Layout} {σ : List ℕ → F}
theorem sign_sq {c} (hc : c ∣ 64) (sq : SquareToOne c σ) (x) : signAt c σ x ^ 2 = 1 :=
  sq _ (Nat.div_lt_of_lt_mul (by rw [Nat.div_mul_cancel (hc.trans (by decide))]; exact Nat.mod_lt _ (by decide))) _ (Nat.mod_lt _ (by decide))
theorem sum_stack (n : ℕ) (f : ℕ → F) : ∑ i ∈ .range (2 * n), f i = ∑ s ∈ .range 2, ∑ x ∈ .range n, f (n * s + x) := by
  simp [two_mul, sum_range_add, sum_range_succ]
theorem far_of {v d} (ok : L.Ok) (room : L.numbers ≤ A.places) (sq : SquareToOne L.cards σ)
    (far : partF (F := F) (A.stack string) (2 * A.places) A.syndromes v d) : (A.checks string L.cards σ L.sides).Far L v d := by
  rintro u ⟨B, few, off⟩ zero
  have two : L.sides ≤ 2 := by have := ok.sides; omega
  let z (i : ℕ) := if i / A.places < L.sides ∧ i % A.places < L.numbers then u (i / A.places) (i % A.places) * signAt L.cards σ (i % A.places) else 0
  have := far z (B.image fun q => A.places * q.1 + q.2) (card_image_le.trans few) (fun o ho hv => ?_) fun i _ out => ?_
  · refine ⟨∅, by simp, fun s hs x hx _ => ?_⟩
    have := this _ (digits_lt (hs.trans_le two) (hx.trans_le room))
    simp only [z, two_digits (hx.trans_le room), hs, hx, and_self, if_true, mul_eq_zero] at this
    exact this.resolve_right fun e => by simpa [e] using sign_sq ok.cards sq x
  · rw [← zero o ho hv, sum_stack]
    simp only [Checks.of, checks, zero_smul, add_zero, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (sum_subset_zero_on_sdiff (range_mono two) (fun s hs => sum_eq_zero fun x hx => ?_) fun s hs =>
      sum_subset_zero_on_sdiff (range_mono room) (fun x hx => ?_) fun x hx => ?_).symm <;> simp only [mem_sdiff, mem_range] at hs hx
    · simp [z, two_digits hx, hs.2]
    · simp [z, two_digits hx.1, hx.2]
    · simp [z, two_digits (hx.trans_le room), hs, hx, stack, signed, mul_assoc]
  · refine ite_eq_right_iff.2 fun h => ?_
    rw [off _ h.1 _ h.2 fun m => out (mem_image.2 ⟨_, m, Nat.div_add_mod ..⟩), zero_mul]
theorem Far.checks (far : A.Far string F) (ok : L.Ok) (room : L.numbers ≤ A.places) (sq : SquareToOne L.cards σ) :
    let C := A.checks string L.cards σ L.sides; C.Far L C.committed (2 * errorsOf A.g) ∧ C.Far L 16 (3 * errorsOf A.g) :=
  ⟨far_of ok room sq far.1, far_of ok room sq far.2⟩

theorem column (listed : A ∈ matrices) {s o} (hs : s < 2) (ho : o < A.syndromes) :
    2 * ∑ x ∈ .range A.places, (A.entry string s x o).natAbs ≤ A.bound ∧ 2 ∣ ∑ x ∈ .range A.places, A.entry string s x o := by
  have ok := (listed_fit A listed).1
  obtain ⟨-, sums, bound, -⟩ := listed_sizes A listed
  have H := draw_holds ok (string (matrices.idxOf A)) ⟨s, hs⟩
  generalize (A.kind.shape.mat ok).drawn _ = z at H
  let t : Fin (A.kind.shape.mat ok).sums := ⟨o, ho.trans_eq (sums.trans (mat_sums ok).symm)⟩
  have e (x : Fin A.places) : A.entry string s x o = (A.kind.shape.mat ok).K z x t := entryK_eq H.a H.b H.c x x.2 t
  have r {q} (f : fair A.kind.shape.S q) : 0 < (dl f).r := Nat.sub_pos_of_lt (lt_of_lt_of_le (by omega) f.1)
  simp only [sum_range, e]
  refine ⟨bound ▸ Nat.mul_le_mul_left 2 ((A.kind.shape.mat ok).K_le (Nat.lt_of_succ_lt ok.2.2.1) z t), ?_⟩
  refine Fin.addCases (fun t => ?_) (fun t => Fin.addCases (fun t => ?_) (fun t => ?_) t) t <;>
    simp only [Mat.K, Fin.addCases_left, Fin.addCases_right] <;> refine dvd_neg.1 ⟨_, (Mat.off_eq (A.kind.shape.mat ok) (r ?_) _ _).symm⟩
  exacts [ok.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.1, ok.2.2.2.2.2.2.2.2.2]
/-- **The syndromes of bits fit their width.** -/
theorem fits (listed : A ∈ matrices) (odd : (2 : F) ≠ 0) (ok : L.Ok) (room : L.numbers ≤ A.places) (sq : SquareToOne L.cards σ) {u : Row F}
    (bits : ∀ s < L.sides, ∀ x < L.numbers, Bit (u s x)) {o} (ho : o < A.syndromes) :
    ∃ n : ℕ, n < 2 ^ A.width ∧ (A.checks string L.cards σ L.sides).of L u 1 o = n := by
  have two : L.sides ≤ 2 := by have := ok.sides; omega
  have sign s (hs : s < L.sides) x : ∃ c : ℤ, (c = A.entry string s x o ∨ c = -A.entry string s x o) ∧
      (2 * (if x < L.numbers then u s x else 0) - 1) * A.signed string L.cards σ s x o = c := by
    have a : Bit (if x < L.numbers then u s x else 0) := by split; exacts [bits s hs x ‹_›, .inl rfl]
    rcases a with a | a <;> rcases sq_eq_one_iff.1 (sign_sq ok.cards sq x) with b | b <;> rw [a, signed, b]
    exacts [⟨_, .inr rfl, by push_cast; ring⟩, ⟨_, .inl rfl, by ring⟩, ⟨_, .inl rfl, by ring⟩, ⟨_, .inr rfl, by push_cast; ring⟩]
  choose! c hc hc' using sign
  have side s (hs : s ∈ Finset.range L.sides) : ∃ w : ℤ, 4 * |w| ≤ A.bound ∧ ∑ x ∈ .range A.places, c s x = 2 * w := by
    obtain ⟨a, b⟩ := column (string := string) listed ((mem_range.1 hs).trans_le two) ho
    have even : 2 ∣ ∑ x ∈ .range A.places, c s x - ∑ x ∈ .range A.places, A.entry string s x o := by
      rw [← sum_sub_distrib]; exact dvd_sum fun x _ => by have := hc s (mem_range.1 hs) x; omega
    have small : |∑ x ∈ .range A.places, c s x| ≤ (∑ x ∈ .range A.places, (A.entry string s x o).natAbs : ℕ) :=
      (abs_sum_le_sum_abs ..).trans (by rw [Nat.cast_sum]; exact sum_le_sum fun x _ => abs_le.2 (by have := hc s (mem_range.1 hs) x; omega))
    obtain ⟨w, e⟩ : 2 ∣ ∑ x ∈ .range A.places, c s x := by omega
    exact ⟨w, by rw [e, abs_mul] at small; simp only [Nat.abs_ofNat] at small; omega, e⟩
  choose! w hw hw' using side
  have small : 2 * |∑ s ∈ Finset.range L.sides, w s| ≤ A.bound := by
    rcases ok.sides with e | e <;> rw [e] at hw ⊢
    · have := hw 0 (by simp); have := abs_nonneg (w 0); rw [sum_range_one]; omega
    · have := hw 0 (by simp); have := hw 1 (by simp); have := abs_add_le (w 0) (w 1); rw [sum_range_succ, sum_range_one]; omega
  have wide : A.bound / 2 + 2 < 2 ^ (A.width - 1) := Nat.lt_size_self _
  have pow : 2 ^ A.width = 2 * 2 ^ (A.width - 1) := pow_succ' ..
  have value : (A.checks string L.cards σ L.sides).of L u 1 o = (((2 ^ (A.width - 1) : ℕ) + ∑ s ∈ Finset.range L.sides, w s : ℤ) : F) := by
    refine mul_left_cancel₀ odd ?_
    have : (2 : F) * (∑ s ∈ Finset.range L.sides, w s : ℤ) = ∑ s ∈ Finset.range L.sides, (2 * ∑ x ∈ Finset.range L.numbers, u s x * A.signed string L.cards σ s x o -
        ∑ x ∈ Finset.range A.places, A.signed string L.cards σ s x o) := by
      rw [Int.cast_sum, mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [← Int.cast_ofNat, ← Int.cast_mul, ← hw' s hs, Int.cast_sum, ← sum_congr rfl fun x _ => hc' s (mem_range.1 hs) x]
      simp only [sub_mul, one_mul, sum_sub_distrib, mul_assoc, ← mul_sum, Int.cast_ofNat]
      rw [sum_subset_zero_on_sdiff (range_mono room) (fun x hx => ?_) fun x hx => ?_] <;> simp only [mem_sdiff, mem_range] at hx <;> simp [hx]
    simp only [Checks.of, checks, one_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, mul_add, this,
      sum_sub_distrib, ← mul_sum, mul_sub, mul_inv_cancel_left₀ odd]
    push_cast; ring
  generalize 2 ^ (A.width - 1) = T at *
  rw [← Int.natCast_natAbs] at small
  obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ T + ∑ s ∈ Finset.range L.sides, w s by omega)
  exact ⟨n, by omega, by rw [value, e, Int.cast_natCast]⟩
end Readable.Matrix
