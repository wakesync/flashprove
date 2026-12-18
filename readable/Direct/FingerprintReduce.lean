-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- Polynomials in y and x with whole coefficients, and their reduction. -/
import Protocol.Fingerprint
import KL.BinLaw
noncomputable section
namespace Readable.Direct
open KL Finset Polynomial Bin

/-! ## The reduction -/
section
variable {R : Type} [CommSemiring R]
/-- The weights before a step, from those after it. -/
def pull (s : ReductionStep) (w : ℕ → ℕ → R) (h i : ℕ) : R := if h ≤ s.1.1 - 1 ∧ i ≤ s.1.2 - 1 then (s.2.map fun q =>
  if (q.1.1 ≤ h ∧ h < q.1.1 + q.2.2.1) ∧ q.1.2 ≤ i ∧ i < q.1.2 + q.2.2.2 then w (q.2.1.1 + (h - q.1.1)) (q.2.1.2 + (i - q.1.2)) else 0).sum else 0
/-- Weights on the coefficients, from weights on the numbers of the reduction. -/
def back (steps : List ReductionStep) (w : ℕ → R) : ℕ → ℕ → R := steps.foldr pull fun h i => if h < 2 ∧ i < 64 then w (64 * h + i) else 0
/-- How often a coefficient is added to number j. -/
def share (steps : List ReductionStep) (j : ℕ) : ℕ → ℕ → ℕ := back steps fun k => if k = j then 1 else 0
/-- Number j of the reduction of N. -/
def reduced (y x : ℕ) (N : ℕ → ℕ → R) (j : ℕ) : R := ∑ h ∈ range y, ∑ i ∈ range x, share (reduction y x) j h i * N h i
theorem back_eq (steps) (w : ℕ → R) (h i) : back steps w h i = ∑ j ∈ range 128, share steps j h i * w j := by
  unfold share back
  induction steps generalizing h i with
  | nil =>
    simp only [List.foldr_nil]; split
    · simp [show 64 * h + i < 128 by omega]
    · simp
  | cons s l ih =>
    simp only [List.foldr_cons, pull]; split; swap; · simp
    induction s.2 with
    | nil => simp
    | cons q qs ih' =>
      simp only [List.map_cons, List.sum_cons, ih', Nat.cast_add, add_mul, sum_add_distrib]
      congr 1; split
      · exact ih ..
      · simp
/-- **The transposed weights.** -/
theorem back_sum (y x) (w : ℕ → R) (N) : ∑ h ∈ range y, ∑ i ∈ range x, back (reduction y x) w h i * N h i = ∑ j ∈ range 128, w j * reduced y x N j := by
  simp only [back_eq, reduced, sum_mul, mul_sum]
  rw [sum_comm (s := range 128)]; refine sum_congr rfl fun _ _ => ?_
  rw [sum_comm (s := range 128)]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
theorem reduced_cast (y x) (N : ℕ → ℕ → ℕ) (j) : (reduced y x N j : ℕ) = reduced y x (fun h i => (N h i : R)) j := by simp [reduced]
theorem reduced_congr {y x} {N N' : ℕ → ℕ → R} (e : ∀ h < y, ∀ i < x, N h i = N' h i) (j) : reduced y x N j = reduced y x N' j :=
  sum_congr rfl fun h hh => sum_congr rfl fun i hi => by rw [e h (mem_range.1 hh) i (mem_range.1 hi)]
theorem part_sum (w : ℕ → ℕ → R) (h i a a' b b' m n : ℕ) :
    ∑ g ∈ range m, ∑ t ∈ range n, (if h = a + g then 1 else 0) * (if i = a' + t then 1 else 0) * w (b + g) (b' + t) =
    if (a ≤ h ∧ h < a + m) ∧ a' ≤ i ∧ i < a' + n then w (b + (h - a)) (b' + (i - a')) else 0 := by
  split
  · rw [sum_eq_single (h - a), sum_eq_single (i - a'), if_pos (by omega), if_pos (by omega), one_mul, one_mul]
    · intro t _ _; rw [if_neg (c := i = _) (by omega)]; simp
    · simp; omega
    · intro g _ _; rw [if_neg (by omega)]; simp
    · simp; omega
  · refine sum_eq_zero fun g hg => sum_eq_zero fun t ht => ?_
    rw [mem_range] at hg ht; split_ifs <;> first | omega | simp
end
theorem share_le (steps j h i) : share steps j h i ≤ (steps.map (·.2.length)).prod := by
  unfold share back
  induction steps generalizing h i with
  | nil => simp only [List.foldr_nil]; split_ifs <;> simp
  | cons s l ih =>
    simp only [List.foldr_cons, pull, List.map_cons, List.prod_cons]; split; swap; · simp
    refine (List.sum_le_card_nsmul _ _ (List.forall_mem_map.2 fun q _ => ?_)).trans_eq (by rw [List.length_map]; rfl)
    split; exacts [ih .., Nat.zero_le _]
theorem reduced_lt {y x largest} {N : ℕ → ℕ → ℕ} (le : ∑ h ∈ range y, ∑ i ∈ range x, N h i ≤ largest) (j) :
    reduced y x N j < 2 ^ reducedWidth y x largest := by
  refine lt_of_le_of_lt (le_trans ?_ (Nat.mul_le_mul_left _ le)) (Nat.lt_size_self _)
  simp only [reduced, mul_sum]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (share_le ..)

/-- The basis of E over the bits. -/
def unitE (j : ℕ) : E := y ^ (j / 64) * x ^ (j % 64)
theorem y_sq : y ^ 2 = y + x ^ 61 := by
  have a : (⟨2305843009213693952⟩ : HashCore.Bf) = ⟨2⟩ ^ 61 := by simp only [pow_succ, pow_zero]; decide +kernel
  exact (sq _).trans ((Ef.Y_sq rfl).trans (congrArg _ ((congrArg _ a).trans (map_pow Ef.ofBHom ..))))
theorem x_pow (n : ℕ) : x ^ (64 * 2 ^ n) = x ^ (4 * 2 ^ n) + x ^ (3 * 2 ^ n) + x ^ (1 * 2 ^ n) + 1 := by
  have a : (⟨2⟩ : HashCore.Bf) ^ 64 = ⟨2⟩ ^ 4 + ⟨2⟩ ^ 3 + ⟨2⟩ ^ 1 + 1 := by simp only [pow_succ, pow_zero]; decide +kernel
  have b : x ^ 64 = x ^ 4 + x ^ 3 + x ^ 1 + 1 := by simpa only [map_add, map_pow, map_one] using! congrArg Ef.ofBHom a
  simp only [pow_mul, b, add_pow_char_pow, one_pow]
theorem back_unit : ∀ fuel Y X, (reduction Y X fuel).length < fuel → ∀ h < Y, ∀ i < X, back (reduction Y X fuel) unitE h i = y ^ h * x ^ i
  | 0, _, _, short => absurd short (Nat.not_lt_zero _)
  | fuel + 1, Y, X, short => fun h hh i hi => by
    rw [reduction] at short ⊢
    split_ifs at short ⊢ with a b
    · have ih := back_unit fuel _ _ (Nat.lt_of_succ_lt_succ short)
      unfold back at ih ⊢
      simp only [List.foldr_cons, pull, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hh, hi, Nat.le_sub_one_of_lt hh, Nat.le_sub_one_of_lt hi, zero_add, add_zero, Nat.sub_zero, zero_le, and_true, true_and, if_true]
      by_cases top : h < Y - 1
      · rw [if_pos top, if_neg (by omega), if_neg (by omega), ih h top i (by omega)]; simp
      · obtain ⟨n, rfl⟩ : ∃ n, Y = n + 3 := ⟨Y - 3, by omega⟩
        obtain rfl : h = n + 2 := by omega
        rw [if_neg top, if_pos (by omega), if_pos (by omega), ih _ (by omega) _ (by omega), ih _ (by omega) _ (by omega), pow_add y n 2, y_sq]
        simp; ring
    · dsimp only at short ⊢
      have ih := back_unit fuel _ _ (Nat.lt_of_succ_lt_succ short)
      unfold back at ih ⊢
      have rel := x_pow (log2 X - 7)
      generalize 2 ^ (log2 X - 7) = k at *
      have c1 := le_max_left (64 * k) (X - 60 * k); have c2 := le_max_right (64 * k) (X - 60 * k)
      generalize max (64 * k) (X - 60 * k) = cut at *
      simp only [List.foldr_cons, pull, List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, hh, hi, Nat.le_sub_one_of_lt hh, Nat.le_sub_one_of_lt hi, zero_add, add_zero, Nat.sub_zero, zero_le, and_true, true_and, if_true]
      by_cases low : i < cut
      · simp only [if_pos low, if_neg (show ¬ (cut ≤ i ∧ i < cut + (X - cut)) by omega), ih h hh i low, add_zero]
      · simp only [if_neg low, if_pos (show cut ≤ i ∧ i < cut + (X - cut) by omega)]
        rw [ih _ hh _ (by omega), ih _ hh _ (by omega), ih _ hh _ (by omega), ih _ hh _ (by omega)]
        obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le c1
        obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt low)
        simp only [Nat.add_sub_cancel_left, pow_add, rel]; ring
    · simp only [back, List.foldr_nil, unitE]
      rw [if_pos (by omega), show (64 * h + i) / 64 = h by omega, show (64 * h + i) % 64 = i by omega]
/-- The sizes at which the reduction reaches 2 x 64. -/
def Reduces (y x : ℕ) : Prop := (reduction y x).length < 16
theorem reduces_N : Reduces 6 384 := by unfold Reduces; decide +kernel
theorem reduces_T : Reduces 3 128 := by unfold Reduces; decide +kernel
/-- **The reduction keeps the value in E.** -/
theorem reduced_value {Y X} (ok : Reduces Y X) (N : ℕ → ℕ → E) :
    ∑ j ∈ range 128, unitE j * reduced Y X N j = ∑ h ∈ range Y, ∑ i ∈ range X, y ^ h * x ^ i * N h i := by
  rw [← back_sum]; exact sum_congr rfl fun h hh => sum_congr rfl fun i hi => by rw [back_unit _ _ _ ok h (mem_range.1 hh) i (mem_range.1 hi)]

/-! ## Polynomials -/
abbrev Bivariate := ℕ[X][X]
def Bivariate.co (P : Bivariate) (h i : ℕ) : ℕ := (P.coeff h).coeff i
/-- The value at (y, x). -/
def valueAt {R : Type} [CommSemiring R] (a b : R) : Bivariate →+* R := eval₂RingHom (eval₂RingHom (Nat.castRingHom R) b) a
/-- Degrees up to these. -/
def Bivariate.Fits (P : Bivariate) (a b : ℕ) : Prop := P.natDegree ≤ a ∧ ∀ h, (P.coeff h).natDegree ≤ b
theorem Bivariate.Fits.mul {P Q : Bivariate} {a b a' b'} (h : P.Fits a b) (g : Q.Fits a' b') : (P * Q).Fits (a + a') (b + b') :=
  ⟨natDegree_mul_le.trans (add_le_add h.1 g.1), fun n => by
    rw [coeff_mul]; exact natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_mul_le.trans (add_le_add (h.2 _) (g.2 _))⟩
theorem Bivariate.Fits.sum {ι : Type} {s : Finset ι} {P : ι → Bivariate} {a b} (h : ∀ u ∈ s, (P u).Fits a b) : Bivariate.Fits (∑ u ∈ s, P u) a b :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun u m => (h u m).1, fun n => by
    rw [finsetSum_coeff]; exact natDegree_sum_le_of_forall_le _ _ fun u m => (h u m).2 _⟩
theorem Bivariate.Fits.add {P Q : Bivariate} {a b} (h : P.Fits a b) (g : Q.Fits a b) : (P + Q).Fits a b :=
  ⟨natDegree_add_le_of_degree_le h.1 g.1, fun n => by rw [coeff_add]; exact natDegree_add_le_of_degree_le (h.2 _) (g.2 _)⟩
theorem Bivariate.Fits.list {ι : Type} {l : List ι} {P : ι → Bivariate} {a b} (h : ∀ u ∈ l, (P u).Fits a b) : Bivariate.Fits (l.map P).sum a b := by
  induction l with
  | nil => exact ⟨by simp, by simp⟩
  | cons u l ih => rw [List.forall_mem_cons] at h; exact h.1.add (ih h.2)
theorem Bivariate.Fits.value {R : Type} [CommSemiring R] {P : Bivariate} {a b Y X} (h : P.Fits a b) (ha : a < Y) (hb : b < X) (u v : R) :
    valueAt u v P = ∑ h ∈ range Y, ∑ i ∈ range X, u ^ h * v ^ i * P.co h i := by
  rw [valueAt, coe_eval₂RingHom, eval₂_eq_sum_range' _ (h.1.trans_lt ha)]
  refine sum_congr rfl fun n _ => ?_
  rw [coe_eval₂RingHom, eval₂_eq_sum_range' _ ((h.2 n).trans_lt hb), sum_mul]
  exact sum_congr rfl fun _ _ => by simp [Bivariate.co]; ring

variable {p : ℕ} [Big p]
/-- A bit as a number. -/
def bitOf (a : ZMod p) : ℕ := if a = 1 then 1 else 0
def IsBit (a : ZMod p) : Prop := a = 0 ∨ a = 1
theorem IsBit.cast {a : ZMod p} (h : IsBit a) : (bitOf a : ZMod p) = a := by rcases h with rfl | rfl <;> simp [bitOf]
theorem IsBit.least {a : ZMod p} (h : IsBit a) : a.valMinAbs = bitOf a := by rcases h with rfl | rfl <;> simp [bitOf, least_one]
theorem isBit_of_sq {a : ZMod p} (h : a ^ 2 - a = 0) : IsBit a := by
  have : a * (a - 1) = 0 := by rw [← h]; ring
  exact (mul_eq_zero.1 this).imp_right sub_eq_zero.1
theorem IsBit.sq {a : ZMod p} (h : IsBit a) : a ^ 2 - a = 0 := by rcases h with rfl | rfl <;> simp
/-- The polynomial with n of these bits as the coefficients of y^h x^i, at 64 h + i. -/
def ofBitsW (n : ℕ) (b : ℕ → ZMod p) : Bivariate := ∑ j ∈ range n, monomial (j / 64) (monomial (j % 64) (bitOf (b j)))
theorem ofBitsW_fits (n) (b : ℕ → ZMod p) : (ofBitsW n b).Fits ((n - 1) / 64) 63 := .sum fun j hj =>
  ⟨(natDegree_monomial_le _).trans (by have := mem_range.1 hj; omega), fun h => by
    rw [coeff_monomial]; split; exacts [(natDegree_monomial_le _).trans (by omega), by simp]⟩
theorem ofBitsW_value {R : Type} [CommSemiring R] (u v : R) (n) (b : ℕ → ZMod p) :
    valueAt u v (ofBitsW n b) = ∑ j ∈ range n, bitOf (b j) * (u ^ (j / 64) * v ^ (j % 64)) := by
  simp only [ofBitsW, map_sum, valueAt, coe_eval₂RingHom, eval₂_monomial]; exact sum_congr rfl fun _ _ => by simp; ring
theorem ofBitsW_count (n) (b : ℕ → ZMod p) : valueAt 1 1 (ofBitsW n b) ≤ n := by
  rw [ofBitsW_value]; refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans_eq (by simp)
  simp only [bitOf]; split <;> simp
/-- The element of E that n bits spell, as KL.Bin.view reads a column. -/
def spell (n : ℕ) (b : ℕ → ZMod p) : E := ∑ j ∈ range n, (b j).valMinAbs * unitE j
theorem ofBitsW_spell {n} {b : ℕ → ZMod p} (h : ∀ j < n, IsBit (b j)) : valueAt y x (ofBitsW n b) = spell n b := by
  rw [ofBitsW_value]; exact sum_congr rfl fun j hj => by rw [(h j (mem_range.1 hj)).least]; simp [unitE]
theorem ofBitsW_at {n} {b : ℕ → ZMod p} (h : ∀ j < n, IsBit (b j)) (u v : ZMod p) :
    valueAt u v (ofBitsW n b) = ∑ j ∈ range n, b j * (u ^ (j / 64) * v ^ (j % 64)) := by
  rw [ofBitsW_value]; exact sum_congr rfl fun j hj => by rw [(h j (mem_range.1 hj)).cast]

/-- **From p to E.** If the numbers of the reduction are low + 2 x small numbers mod p, then low spells the value in E. -/
theorem spell_of_split {P : Bivariate} {a b Y X largest} (fits : P.Fits a b) (ha : a < Y) (hb : b < X) (ok : Reduces Y X)
    (count : valueAt 1 1 P ≤ largest) (narrow : reducedWidth Y X largest ≤ 126) {N : ℕ → ℕ → ZMod p} (isP : ∀ h < Y, ∀ i < X, N h i = P.co h i)
    {low : ℕ → ZMod p} (bits : ∀ j < 128, IsBit (low j)) (split : ∀ j < 128, ∃ n : ℤ, |n| ≤ 2 ^ 125 ∧ reduced Y X N j = low j + 2 * n) :
    spell 128 low = valueAt y x P := by
  rw [fits.value ha hb, ← reduced_value ok]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨n, small, e⟩ := split j (mem_range.1 hj)
  have bit := bits j (mem_range.1 hj)
  have lt := (reduced_lt (N := P.co) (le_trans (by simp [fits.value ha hb]) count) j).trans_le (Nat.pow_le_pow_right two_pos narrow)
  rw [reduced_congr isP, ← reduced_cast, ← bit.cast] at e
  rw [← reduced_cast, bit.least, mul_comm]
  have one : bitOf (low j) ≤ 1 := by unfold bitOf; split <;> simp
  generalize reduced Y X P.co j = r at *
  generalize bitOf (low j) = c at *
  have dvd : (p : ℤ) ∣ r - c - 2 * n := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (by push_cast; rw [e]; ring)
  have big := Big.low (p := p)
  have zero : (r : ℤ) - c - 2 * n = 0 := Int.eq_zero_of_abs_lt_dvd dvd (by rw [abs_le] at small; rw [abs_lt]; omega)
  have : (r : E) = ((c + 2 * n : ℤ) : E) := by rw [← Int.cast_natCast, show (r : ℤ) = c + 2 * n by omega]
  rw [this]; push_cast; rw [Ef.two_eq_zero]; simp
end Readable.Direct
