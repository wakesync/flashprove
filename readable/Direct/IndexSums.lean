-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- The weights on syndromes and places, on plain values. -/
import Direct.IndexMeaning
import Direct.IndexBits
namespace Readable.Matrix
open Finset hiding range
variable {R : Type} [CommRing R] {A : Matrix} {c : ℕ} (fits : A.Fits c)
/-- The first block of a dealing, and the blocks in a half. -/
def firstBlock (A : Matrix) (j : ℕ) : ℕ := (A.sums.take j).sum / 16
def inHalf (A : Matrix) (j : ℕ) : ℕ := A.sums[j]! / 32
/-- The committed syndromes of a side. -/
def count (A : Matrix) (v sides : ℕ) : ℕ := A.syndromes / 16 * v / sides
include fits
theorem three : ∃ a b d, A.sums = [32 * a, 32 * b, 32 * d] := by
  obtain ⟨x, y, z, e⟩ := List.length_eq_three.1 (show A.sums.length = 3 by simp [sums, fits.2.1])
  have := fits.2.2.2.2.2.2; simp only [e, List.forall_mem_cons] at this
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨d, rfl⟩, -⟩ := this; exact ⟨a, b, d, e⟩
theorem halves_sum (f : ℕ × ℕ × ℕ → R) : (A.halfBlocks.map f).sum = ∑ j ∈ .range 3, f (j, A.firstBlock j, A.inHalf j) := by
  obtain ⟨a, b, d, e⟩ := three fits
  simp [halfBlocks, firstBlock, inHalf, e, sum_range_succ, add_assoc]
theorem blocks_ok {j} (h : j < 3) : (A.sums.take j).sum = 16 * A.firstBlock j ∧ A.firstBlock (j + 1) = A.firstBlock j +
    2 * A.inHalf j ∧
    2 ∣ A.firstBlock j ∧ A.inHalf j ≤ A.blocks ∧ A.firstBlock (j + 1) ≤ A.firstBlock 3 ∧ A.syndromes = 16 * A.firstBlock 3 ∧
    A.sums[j]! = 32 * A.inHalf j := by
  obtain ⟨a, b, d, e⟩ := three fits
  interval_cases j <;> simp [firstBlock, inHalf, blocks, syndromes, e] <;> omega
variable {v sides : ℕ} (two : sides = 1 ∨ sides = 2)
/-- The number on its side of a committed syndrome. -/
def numberOf (A : Matrix) (v sides j h b l : ℕ) : ℕ := v * (A.firstBlock j / sides + A.inHalf j * h + b) + l
include two
theorem count_eq (j) (h : j ≤ 3) : A.firstBlock j * v / sides = v * (A.firstBlock j / sides) := by
  have : 2 ∣ A.firstBlock j := by
    obtain rfl | h := h.eq_or_lt; swap; exact (blocks_ok fits h).2.2.1
    have := blocks_ok fits (j := 2) (by omega); simp only [Nat.reduceAdd] at this; omega
  rw [mul_comm, Nat.mul_div_assoc _ (by rcases two with rfl | rfl <;> simp [this])]
theorem count_eq' : A.count v sides = v * (A.firstBlock 3 / sides) := by
  rw [count, (blocks_ok fits (j := 0) (by omega)).2.2.2.2.2.1, Nat.mul_div_cancel_left _ (by omega), count_eq fits two 3 le_rfl]
theorem first_succ {j} (h : j < 3) : A.firstBlock (j + 1) / sides = A.firstBlock j / sides + 2 / sides * A.inHalf j := by
  have := blocks_ok fits h; rcases two with rfl | rfl <;> omega
/-- The committed syndromes of a side, dealing by dealing. -/
theorem sum_count {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ q ∈ .range (A.count v sides), f q =
    ∑ j ∈ .range 3, ∑ h ∈ .range (2 / sides), ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range v, f (A.numberOf v sides j h b l) := by
  rw [count_eq' fits two, mul_comm, KL.sum_range_mul, first_succ fits two (j := 2) (by omega),
    first_succ fits two (j := 1) (by omega),
    sum_range_add, sum_range_add, first_succ fits two (j := 0) (by omega)]
  simp [KL.sum_range_mul, sum_range_succ, numberOf, first_succ fits two, show A.firstBlock 0 = 0 by simp [firstBlock], add_assoc]
theorem numberOf_lt {j h b l} (hj : j < 3) (hh : h < 2 / sides) (hb : b < A.inHalf j) (hl : l < v) :
    v * (A.firstBlock j / sides) ≤ A.numberOf v sides j h b l ∧ A.numberOf v sides j h b l < v * (A.firstBlock (j + 1) / sides) ∧
    A.numberOf v sides j h b l < A.count v sides := by
  have a : A.numberOf v sides j h b l < v * (A.firstBlock (j + 1) / sides) := by
    rw [first_succ fits two hj, mul_comm v]; exact KL.Run.below (by have := KL.Run.below hh hb; omega) hl
  exact ⟨(Nat.mul_le_mul_left _ (by omega)).trans (Nat.le_add_right ..), a,
    a.trans_le (count_eq' fits two ▸ Nat.mul_le_mul_left _ (Nat.div_le_div_right (blocks_ok fits hj).2.2.2.2.1))⟩
theorem exists_number {q} (lt : q < A.count v sides) : ∃ j < 3, ∃ h < 2 / sides, ∃ b < A.inHalf j, ∃ l < v,
    A.numberOf v sides j h b l = q := by
  by_contra! no
  have := sum_count (v := v) fits two fun x => if x = q then 1 else 0
  rw [sum_ite_eq', if_pos (mem_range.2 lt), sum_eq_zero] at this; · cases this
  exact fun j a => sum_eq_zero fun h b => sum_eq_zero fun _ d => sum_eq_zero fun l e =>
    if_neg (no _ (mem_range.1 a) _ (mem_range.1 b) _ (mem_range.1 d) _ (mem_range.1 e))
theorem committedAt_number {j h b l} (s) (hj : j < 3) (hh : h < 2 / sides) (hb : b < A.inHalf j) (hl : l < v) :
    A.committedAt v sides s (A.numberOf v sides j h b l) = A.syndrome j (2 / sides * s + h) b l := by
  obtain ⟨lo, hi, -⟩ := numberOf_lt fits two hj hh hb hl
  have e i (u : i ≤ 3) : (A.sums.take i).sum / 16 * v / sides = v * (A.firstBlock i / sides) := count_eq fits two i u
  have mono i (u : i < 3) : v * (A.firstBlock i / sides) ≤ v * (A.firstBlock (i + 1) / sides) :=
    Nat.mul_le_mul_left _ (by rw [first_succ fits two u]; omega)
  have : ((List.range 3).filter fun i => (A.sums.take (i + 1)).sum / 16 * v / sides ≤ A.numberOf v sides j h b l).length = j := by
    have := mono 1 (by omega); have := mono 2 (by omega)
    simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.filter_cons, e 1, e 2, e 3, zero_add,
      Nat.reduceAdd,
      Nat.reduceLeDiff, decide_eq_true_eq, le_refl] at *
    interval_cases j <;> simp only [zero_add, Nat.reduceAdd] at hi <;> split_ifs <;> first | rfl | omega
  simp only [committedAt, this, e j hj.le, syndrome, (blocks_ok fits hj).2.2.2.2.2.2, Nat.mul_div_cancel_left _ (show 0 < 32 by
    omega)]
  have : 32 * A.inHalf j / 16 * v / sides * s + (A.numberOf v sides j h b l - v * (A.firstBlock j / sides)) =
      v * (A.inHalf j * (2 / sides * s + h) + b) + l := by
    rw [numberOf, add_assoc (_ / _), mul_add, add_assoc, Nat.add_sub_cancel_left, show 32 * A.inHalf j / 16 = 2 * A.inHalf j by
      omega]
    rcases two with rfl | rfl
    · simp; ring
    · rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]; simp; ring
  rw [this, (KL.Run.split_at hl).1, (KL.Run.split_at hl).2]
/-- **ζ against a vector.** -/
theorem zeta_dot {room n : ℕ} (le : A.count v sides ≤ n) (le' : n ≤ room) {ζ : ℕ → R} {f : ℕ → ℕ → ℕ → ℕ → R}
    (hζ : ∀ q < room, ζ q = ∑ j ∈ .range 3, ∑ h ∈ .range (2 / sides), ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range v,
      (if q = A.numberOf v sides j h b l then 1 else 0) * f h j b l) (E : ℕ → R) : ∑ q ∈ .range n, ζ q * E q =
    ∑ j ∈ .range 3, ∑ h ∈ .range (2 / sides), ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range v,
      f h j b l * E (A.numberOf v sides j h b l) := by
  rw [sum_congr rfl fun q m => by rw [hζ q ((mem_range.1 m).trans_le le')]]
  simp only [sum_mul, sum_comm (s := .range n), mul_assoc]
  refine sum_congr rfl fun j a => sum_congr rfl fun h b => sum_congr rfl fun _ d => sum_congr rfl fun l e => sum_same ?_ _
  exact (numberOf_lt fits two (mem_range.1 a) (mem_range.1 b) (mem_range.1 d) (mem_range.1 e)).2.2.trans_le le
/-- **W against a vector**: the committed syndromes under onSide x ζ, and the held ones. -/
theorem dot_eq (v16 : v ≤ 16) {room n : ℕ} (le : A.count v sides ≤ n) (le' : n ≤ room) {ζ onSide : ℕ → R} {f held : ℕ → ℕ → ℕ →
    ℕ → R} {W}
    (hζ : ∀ q < room, ζ q = ∑ j ∈ .range 3, ∑ h ∈ .range (2 / sides), ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range v,
      (if q = A.numberOf v sides j h b l then 1 else 0) * f h j b l)
    (one : sides = 1 → onSide 1 = onSide 0) (both : sides = 2 → f 1 = f 0)
    (hW : ∀ h < 2, ∀ j < 3, ∀ b < A.blocks, ∀ e < 16, W [h, j, b, e] = ∑ l ∈ .range v,
      (if e = l then 1 else 0) * onSide h * f h j b l +
      ∑ l ∈ .range (16 - v), (if e = v + l then 1 else 0) * held h j b l) (y : ℕ → R) :
    A.dot W y = ∑ s ∈ .range sides, ∑ q ∈ .range n, onSide s * ζ q * y (A.committedAt v sides s q) +
      ∑ j ∈ .range 3, ∑ h ∈ .range 2, ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range (16 - v),
        held h j b l * y (A.syndrome j h b (v + l)) := by
  have left : ∑ s ∈ .range sides, ∑ q ∈ .range n, onSide s * ζ q * y (A.committedAt v sides s q) =
      ∑ j ∈ .range 3, ∑ h ∈ .range 2, ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range v,
        onSide h * f h j b l * y (A.syndrome j h b l) := by
    simp only [mul_assoc, ← mul_sum, zeta_dot fits two le le' hζ]
    rw [sum_congr rfl fun s _ => congrArg _ (sum_congr rfl fun j a => sum_congr rfl fun h b => sum_congr rfl fun _ d =>
      sum_congr rfl fun l e => by
      rw [committedAt_number fits two s (mem_range.1 a) (mem_range.1 b) (mem_range.1 d) (mem_range.1 e)])]
    rcases two with rfl | rfl
    · simp [sum_range_succ (n := 1), one rfl, mul_sum, mul_add]
    · simp [sum_range_succ (n := 1), both rfl, mul_sum, sum_add_distrib]
  simp only [left, dot, ← sum_add_distrib]
  refine sum_congr rfl fun j a => sum_congr rfl fun h b => sum_congr rfl fun x d => ?_
  rw [sum_congr rfl fun e m => by
    rw [hW h (mem_range.1 b) j (mem_range.1 a) x ((mem_range.1 d).trans_le (blocks_ok fits (mem_range.1 a)).2.2.2.1) e
      (mem_range.1 m)]]
  simp only [add_mul, sum_add_distrib, sum_mul, sum_comm (s := .range 16), mul_assoc]
  congr 1 <;> exact sum_congr rfl fun l m => sum_same (by have := mem_range.1 m; omega) _
/-- The total of the weights on all syndromes. -/
theorem total_eq (v16 : v ≤ 16) {ζ onSide some all : ℕ → R} {held : ℕ → ℕ → ℕ → ℕ → R}
    (h1 : ∀ o < A.syndromes / 16 * v, some o = ∑ j ∈ .range 3, ∑ s ∈ .range sides, ∑ i ∈ .range (2 * A.inHalf j * v / sides),
      (if o = A.firstBlock j * v + 2 * A.inHalf j * v / sides * s + i then 1 else 0) * onSide s * ζ (A.firstBlock j * v / sides
        + i))
    (h2 : ∀ o < A.syndromes, all o = ∑ b ∈ .range (A.syndromes / 16), ∑ l ∈ .range v,
      (if o = 16 * b + l then 1 else 0) * some (v * b + l) +
      ∑ j ∈ .range 3, ∑ h ∈ .range 2, ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range (16 - v),
        (if o = 16 * (A.firstBlock j + A.inHalf j * h + b) + v + l then 1 else 0) * held h j b l) :
    ∑ o ∈ .range A.syndromes, all o = ∑ s ∈ .range sides, ∑ q ∈ .range (A.count v sides), onSide s * ζ q +
      ∑ j ∈ .range 3, ∑ h ∈ .range 2, ∑ b ∈ .range (A.inHalf j), ∑ l ∈ .range (16 - v), held h j b l := by
  rw [sum_congr rfl fun o m => h2 o (mem_range.1 m)]
  simp only [sum_add_distrib, sum_comm (s := .range A.syndromes)]
  have m j : 2 * A.inHalf j * v / sides = 2 / sides * A.inHalf j * v := by
    rcases two with rfl | rfl; · simp
    rw [mul_assoc, Nat.mul_div_cancel_left _ two_pos]; simp
  congr 1
  · rw [sum_congr rfl fun b a => sum_congr rfl fun l d => sum_same (by have := mem_range.1 a; have := mem_range.1 d; omega) fun
      _ => some (v * b + l),
      ← KL.sum_range_mul, sum_congr rfl fun o m => h1 o (mem_range.1 m)]
    simp only [sum_comm (s := .range (A.syndromes / 16 * v)), sum_count fits two, mul_assoc (ite ..)]
    rw [sum_comm]
    refine sum_congr rfl fun s a => sum_congr rfl fun j b => ?_
    have k := blocks_ok fits (mem_range.1 b)
    rw [sum_congr rfl fun i d => sum_same ?_ fun _ => onSide s * ζ (A.firstBlock j * v / sides + i), m, KL.sum_range_mul,
      KL.sum_range_mul,
      count_eq fits two j (mem_range.1 b).le]
    · simp only [numberOf, mul_add, add_assoc]
    · have := KL.Run.below (mem_range.1 a) (mem_range.1 d)
      have := Nat.mul_div_le (2 * A.inHalf j * v) sides
      have : (A.firstBlock j + 2 * A.inHalf j) * v ≤ A.syndromes / 16 * v := Nat.mul_le_mul_right _ (by omega)
      rw [add_mul] at this; omega
  · refine sum_congr rfl fun j a => sum_congr rfl fun h b => sum_congr rfl fun x d => sum_congr rfl fun l e =>
      sum_same ?_ fun _ => held h j x l
    have := blocks_ok fits (mem_range.1 a); have := KL.Run.below (mem_range.1 b) (mem_range.1 d); have := mem_range.1 e; omega
omit two
theorem columns_eq : 0 < block / c ∧ c * (block / c) = block ∧ A.places / c = A.places / block * (block / c) := by
  obtain ⟨-, -, ⟨r, e⟩, ⟨n, e'⟩, -⟩ := fits
  have : 0 < c * r := e ▸ (by decide : 0 < block)
  have c0 := Nat.pos_of_mul_pos_right this
  rw [e', period, e, Nat.mul_div_cancel_left _ c0, mul_assoc c, Nat.mul_div_cancel_left _ c0,
    show c * (2 * (c * r) * n) = c * r * (2 * c * n) by ring, Nat.mul_div_cancel_left _ this]
  exact ⟨Nat.pos_of_mul_pos_left this, rfl, by ring⟩
omit fits in
theorem _root_.Readable.placeAt_eq {i} (card b) (h : i < block / c) : placeAt c card (block / c * b + i) = block * b +
    block / c * card + i := by
  simp only [placeAt, KL.Run.split_at h]
/-- Cards and columns run through all places. -/
theorem sum_places (y : ℕ → R) : ∑ card ∈ .range c, ∑ i ∈ .range (A.places / c), y (placeAt c card i) = ∑ x ∈ .range A.places,
    y x := by
  obtain ⟨-, e, e'⟩ := columns_eq fits
  have : A.places / block * (c * (block / c)) = A.places := by
    rw [e]; exact Nat.div_mul_cancel (((dvd_mul_left ..).trans (dvd_mul_left _ c)).trans fits.2.2.2.1)
  conv_rhs => rw [← this]
  simp only [e', KL.sum_range_mul]; rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => sum_congr rfl fun i m => by
    rw [placeAt_eq _ _ (mem_range.1 m), e, add_assoc]
/-- **A deferred term**: the point's weights on the signed rows times W, and the offsets' part. -/
theorem term_eq (string σ) {sides blocks} (le : blocks * block ≤ A.places) {a W high low : List ℕ → R} {t : R}
    (ha : ∀ s < sides, ∀ card < c, ∀ i < A.places / c, a [s, card, i] = t + ∑ b ∈ .range blocks, ∑ l ∈ .range (block / c),
      (if i = block / c * b + l then 1 else 0) * high [s, b] * low [block / c * card + l]) :
    A.term string c σ sides a W = ∑ s ∈ .range sides, ∑ b ∈ .range blocks, ∑ card ∈ .range c, ∑ l ∈ .range (block / c),
      high [s, b] * low [block / c * card + l] * A.dot W (A.signed string c σ s (block * b + block / c * card + l)) +
      t * ∑ s ∈ .range sides, ∑ x ∈ .range A.places, A.dot W (A.signed string c σ s x) := by
  simp only [term, ← sum_places fits, mul_sum, ← sum_add_distrib, sum_comm (s := .range blocks) (t := .range c)]
  refine sum_congr rfl fun s hs => sum_congr rfl fun k hk => ?_
  rw [sum_congr rfl fun i m => by rw [ha s (mem_range.1 hs) k (mem_range.1 hk) i (mem_range.1 m)], add_comm]
  simp only [add_mul, sum_add_distrib, sum_mul, sum_comm (s := .range (A.places / c)), mul_assoc (ite ..)]
  refine congrArg _ (sum_congr rfl fun b hb => sum_congr rfl fun l hl => ?_)
  rw [sum_same, placeAt_eq _ _ (mem_range.1 hl)]
  rw [(columns_eq fits).2.2]
  exact KL.Run.below ((mem_range.1 hb).trans_le ((Nat.le_div_iff_mul_le (by decide)).2 le)) (mem_range.1 hl)
end Readable.Matrix
