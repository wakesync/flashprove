-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/ThirdClmul.lean: the carry-less product of words, read in any ring of characteristic 2. The proof is that of QuickProof/Clmul.lean. -/
import KL.BinWord
namespace KL.Clmul
open HashCore HashCore.BinWord Quick Quick.Clmul Polynomial Finset
variable {R : Type} [CommRing R] [CharP R 2] (t : R)

/-- The bits of a number as a polynomial in t. -/
def pv (n : ℕ) : R := Nat.ofDigits t (Nat.digits 2 n)
omit [CharP R 2] in
theorem pv_zero : pv t 0 = 0 := by rw [pv, Nat.digits_zero]; rfl
omit [CharP R 2] in
theorem pv_step (n : ℕ) : pv t n = ((n % 2 : ℕ) : R) + t * pv t (n / 2) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [pv_zero]
  · rw [pv, Nat.digits_def' (by norm_num) h, Nat.ofDigits]; rfl
omit [CharP R 2] in
theorem pv_bit {d : ℕ} (h : d ≤ 1) : pv t d = (d : R) := by
  rw [pv_step, show d / 2 = 0 by omega, show d % 2 = d by omega, pv_zero]; simp
omit [CharP R 2] in
theorem pv_split (k a b : ℕ) (hb : b < 2 ^ k) : pv t (2 ^ k * a + b) = t ^ k * pv t a + pv t b := by
  induction k generalizing b with
  | zero => rw [show b = 0 by omega, pv_zero]; simp
  | succ k ih =>
    have e : 2 ^ (k + 1) * a = 2 * (2 ^ k * a) := by ring
    rw [pow_succ] at hb
    rw [pv_step, pv_step t b, e, show (2 * (2 ^ k * a) + b) % 2 = b % 2 by omega, show (2 * (2 ^ k * a) + b) / 2 = 2 ^ k * a + b / 2 by omega, ih _ (by omega)]
    ring
omit [CharP R 2] in
theorem pv_shift (k a : ℕ) : pv t (2 ^ k * a) = t ^ k * pv t a := by
  have := pv_split t k a 0 (by positivity)
  rwa [pv_zero, add_zero, add_zero] at this
omit [CharP R 2] in
theorem pv_bits : ∀ (n a : ℕ), pv t (a % 2 ^ n) = ∑ i ∈ range n, if a.testBit i then t ^ i else 0
  | 0, a => by simp [Nat.mod_one, pv_zero]
  | n + 1, a => by
    rw [sum_range_succ, ← pv_bits n a, Nat.mod_pow_succ, add_comm (a % _), pv_split _ _ _ _ (Nat.mod_lt _ (by positivity)), pv_bit _ (by omega), add_comm, Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with h | h <;> simp [h]
theorem pv_xor (a b : ℕ) : pv t (a ^^^ b) = pv t a + pv t b := by
  have lt (x : ℕ) : x < 2 ^ x := Nat.lt_two_pow_self
  have ha : a < 2 ^ (a + b) := (lt a).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have hb : b < 2 ^ (a + b) := (lt b).trans_le (Nat.pow_le_pow_right two_pos (by omega))
  have e (x : ℕ) (h : x < 2 ^ (a + b)) := (congrArg (pv t) (Nat.mod_eq_of_lt h)).symm.trans (pv_bits t (a + b) x)
  rw [e _ (Nat.xor_lt_two_pow ha hb), e _ ha, e _ hb, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]
theorem cast_two (c : ℕ) : ((c % 2 : ℕ) : R) = c := (CharP.natCast_eq_natCast_mod R 2 c).symm
omit [CharP R 2] in
theorem pv_E (c : ℕ → ℕ) (hc : ∀ k, c k < 16) (n : ℕ) : pv t (E c n) = ∑ k ∈ range n, pv t (c k) * (t ^ 4) ^ k := by
  induction n generalizing c with
  | zero => simp [E, pv_zero]
  | succ n ih =>
    rw [E_succ, pv_split _ _ _ _ (hc 0), ih _ fun k => hc _, sum_range_succ', mul_sum]
    simp only [pow_zero, mul_one]
    congr 1
    exact sum_congr rfl fun k _ => by ring
noncomputable def ev : ℕ[X] →+* R := eval₂RingHom (Nat.castRingHom R) (t ^ 4)
omit [CharP R 2] in
theorem ev_pq (a : ℕ → ℕ) (ha : ∀ k, a k ≤ 1) : ev t (pq a) = pv t (E a 16) := by
  rw [pv_E t a fun k => by have := ha k; omega]
  simp [ev, pq, pv_bit t (ha _)]
theorem hole (x y r s u : ℕ) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hr : r < 4) (hs : s < 4) (hu : u < 4) (he : (r + s) % 4 = u) (h0 : x.testBit r = false) :
    pv t (((x &&& N r) * (y &&& N s)) &&& (2 ^ 64 * N u + N u)) = pv t (x &&& N r) * pv t (y &&& N s) := by
  have hb : (x &&& N r) * (y &&& N s) < 2 ^ 128 := lt_of_lt_of_eq (Nat.mul_lt_mul'' (and_lt _ hx) (and_lt _ hy)) (by norm_num)
  have hc := Quick.Clmul.coeff_lt (dg x r) (dg y s) (dg_le x r) (by simp [dg, h0]) (dg_le y s)
  have hP : (x &&& N r) * (y &&& N s) = 2 ^ (r + s) * E (pq (dg x r) * pq (dg y s)).coeff ((pq (dg x r) * pq (dg y s)).natDegree + 1) := by
    rw [Quick.Clmul.class_eq x r hx hr, Quick.Clmul.class_eq y s hy hs, E.eq_1 (Polynomial.coeff _), ← eval_eq_sum_range, eval_mul, eval_pq, eval_pq]; ring
  have hv : ev t (pq (dg x r) * pq (dg y s)) = ∑ k ∈ range ((pq (dg x r) * pq (dg y s)).natDegree + 1), pv t ((pq (dg x r) * pq (dg y s)).coeff k % 2) * (t ^ 4) ^ k := by
    generalize pq (dg x r) * pq (dg y s) = q
    show eval₂ (Nat.castRingHom R) (t ^ 4) q = _
    rw [eval₂_eq_sum_range]
    refine sum_congr rfl fun k _ => ?_
    rw [pv_bit t (by omega), cast_two]; rfl
  rw [hP, and_NN _ hc _ _ u hu he (hP ▸ hb), pv_shift, pv_E _ _ fun k => by omega, ← hv, map_mul, ev_pq _ _ (dg_le x r), ev_pq _ _ (dg_le y s),
    Quick.Clmul.class_eq x r hx hr, Quick.Clmul.class_eq y s hy hs, pv_shift, pv_shift]
  ring
omit [CharP R 2] in
theorem small (e y s : ℕ) (he : e < 16) (hy : y < 2 ^ 64) (hs : s < 4) : pv t (e * (y &&& N s)) = pv t e * pv t (y &&& N s) := by
  have hd := dg_le y s
  have e1 : e * (y &&& N s) = 2 ^ s * E (fun k => e * dg y s k) 16 := by
    rw [Quick.Clmul.class_eq y s hy hs, mul_left_comm, E, E, mul_sum]
    simp only [mul_assoc]
  rw [e1, Quick.Clmul.class_eq y s hy hs, pv_shift, pv_shift, pv_E _ _ fun k => lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left e (hd k)) he,
    pv_E _ _ fun k => by have := hd k; omega, mul_left_comm, mul_sum (a := pv t e)]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  have : dg y s k = 0 ∨ dg y s k = 1 := by have := hd k; omega
  rcases this with h | h <;> simp [h, pv_bit]
theorem classes (x : ℕ) (hx : x < 2 ^ 64) : pv t x = pv t (x &&& N 0) + pv t (x &&& N 1) + pv t (x &&& N 2) + pv t (x &&& N 3) := by
  have e : x = (((x &&& N 0) ^^^ (x &&& N 1)) ^^^ (x &&& N 2)) ^^^ (x &&& N 3) := by
    rw [← Nat.and_xor_distrib_left, ← Nat.and_xor_distrib_left, ← Nat.and_xor_distrib_left]
    have : ((N 0 ^^^ N 1) ^^^ N 2) ^^^ N 3 = 2 ^ 64 - 1 := by decide +kernel
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  conv_lhs => rw [e]
  rw [pv_xor, pv_xor, pv_xor]
/-- A word, and two. -/
def uv (a : UInt64) : R := pv t a.toNat
def wv (w : Bf.Wd) : R := uv t w.lo + t ^ 64 * uv t w.hi
theorem uv_xor (a b : UInt64) : uv t (a ^^^ b) = uv t a + uv t b := by rw [uv, UInt64.toNat_xor, pv_xor]; rfl
theorem wv_add (a b : Bf.Wd) : wv t (a.add b) = wv t a + wv t b := by simp only [wv, Bf.Wd.add, uv_xor]; ring
omit [CharP R 2] in
theorem wv_pv (w : Bf.Wd) : wv t w = pv t (2 ^ 64 * w.hi.toNat + w.lo.toNat) := by rw [pv_split _ _ _ _ w.lo.toNat_lt, wv, add_comm]; rfl
omit [CharP R 2] in
theorem wv_clM (x y : UInt64) : wv t (clM x y) = pv t (x.toNat * y.toNat) := by rw [wv_pv, clM_n]
def mv (w : Bf.Wd) (k : UInt64) : R := wv t ⟨w.lo &&& k, w.hi &&& k⟩
theorem wv_clAdd (s w : Bf.Wd) (k : UInt64) : wv t (clAdd s w k) = wv t s + mv t w k := wv_add t s ⟨w.lo &&& k, w.hi &&& k⟩
theorem mv_add (a b : Bf.Wd) (k : UInt64) : mv t (a.add b) k = mv t a k + mv t b k := by
  simp only [mv, wv, uv, Bf.Wd.add, UInt64.toNat_xor, UInt64.toNat_and, Nat.and_xor_distrib_right, pv_xor]
  ring
omit [CharP R 2] in
theorem mv_clM (x y k : UInt64) : mv t (clM x y) k = pv t ((x.toNat * y.toNat) &&& (2 ^ 64 * k.toNat + k.toNat)) := by
  rw [mv, wv_pv, ← clM_n]
  congr 1
  generalize clM x y = w
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [UInt64.toNat_and]
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (and_lt _ w.lo.toNat_lt), Nat.testBit_two_pow_mul_add _ w.lo.toNat_lt, Nat.testBit_two_pow_mul_add _ k.toNat_lt]
  split <;> rw [Nat.testBit_and]
theorem wv_cl (a b : UInt64) : wv t (Late.cl a b) = uv t a * uv t b := by
  have n0 : kB0.toNat = N 0 := by decide +kernel
  have n1 : kB1.toNat = N 1 := by decide +kernel
  have n2 : kB2.toNat = N 2 := by decide +kernel
  have n3 : kB3.toNat = N 3 := by decide +kernel
  have ne : kBe.toNat = 2 ^ 4 - 1 := by decide +kernel
  have hb := b.toNat_lt
  have hc := (a ^^^ (a &&& kBe)).toNat_lt
  have he : (a &&& kBe).toNat < 16 := by
    rw [UInt64.toNat_and, ne, Nat.and_two_pow_sub_one_eq_mod]; omega
  have ha : uv t a = pv t (a ^^^ (a &&& kBe)).toNat + pv t (a &&& kBe).toNat := by
    rw [← pv_xor, UInt64.toNat_xor, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, uv]
  have h0 : ∀ r < 4, (a ^^^ (a &&& kBe)).toNat.testBit r = false := fun r hr => by
    rw [UInt64.toNat_xor, UInt64.toNat_and, ne, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
    simp [hr]
  rw [show Late.cl a b = clWide a b from rfl]
  simp only [clWide]
  rw [ha, uv]
  generalize a ^^^ (a &&& kBe) = c at *
  generalize a &&& kBe = e at *
  have H (r s u : ℕ) (h : r < 4 ∧ s < 4 ∧ u < 4 ∧ (r + s) % 4 = u) := hole t c.toNat b.toNat r s u hc hb h.1 h.2.1 h.2.2.1 h.2.2.2 (h0 r h.1)
  have S (s : ℕ) (h : s < 4) := small t e.toNat b.toNat s he hb h
  simp only [wv_clAdd, clM4, wv_add, mv_add, mv_clM, wv_clM, UInt64.toNat_and, n0, n1, n2, n3]
  rw [S 0 (by decide), S 1 (by decide), S 2 (by decide), S 3 (by decide),
    H 0 0 0 (by decide), H 1 3 0 (by decide), H 2 2 0 (by decide), H 3 1 0 (by decide), H 0 1 1 (by decide), H 1 0 1 (by decide), H 2 3 1 (by decide), H 3 2 1 (by decide),
    H 0 2 2 (by decide), H 1 1 2 (by decide), H 2 0 2 (by decide), H 3 3 2 (by decide), H 0 3 3 (by decide), H 1 2 3 (by decide), H 2 1 3 (by decide), H 3 0 3 (by decide),
    classes t c.toNat hc, classes t b.toNat hb]
  ring
omit [CharP R 2] in
/-- A shift to the left, and what it drops. -/
theorem uv_shift (a k j : UInt64) (n : ℕ) (hk : k.toNat = n) (hj : j.toNat = 64 - n) (h : 0 < n ∧ n < 64) : t ^ n * uv t a = uv t (a <<< k) + t ^ 64 * uv t (a >>> j) := by
  have := a.toNat_lt
  have e : 2 ^ 64 = 2 ^ n * 2 ^ (64 - n) := by rw [← pow_add]; congr 1; omega
  rw [uv, uv, uv, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, hk, hj, Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt (show 64 - n < 64 by omega), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, mul_comm a.toNat,
    ← pv_shift, add_comm, ← pv_split _ _ _ _ (Nat.mod_lt _ (by positivity))]
  congr 1
  conv_lhs => rw [← Nat.div_add_mod (2 ^ n * a.toNat) (2 ^ 64)]
  congr 2
  rw [e, Nat.mul_div_mul_left _ _ (by positivity)]
/-- The high word of a product of words under 2 ^ 63. -/
theorem cl_hi {a b : UInt64} (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) : (Late.cl a b).hi.toNat < 2 ^ 62 := by
  have m (x y : UInt64) (hx : x.toNat < 2 ^ 63) (hy : y.toNat < 2 ^ 63) : (mulHi x y).toNat < 2 ^ 62 := by
    rw [mulHi_n, Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_eq (Nat.mul_lt_mul'' hx hy) (by norm_num)
  have n (x k : UInt64) (i) (hx : x.toNat < 2 ^ i) : (x &&& k).toNat < 2 ^ i := by rw [UInt64.toNat_and]; exact lt_of_le_of_lt Nat.and_le_left hx
  have o (x y : UInt64) (i) (hx : x.toNat < 2 ^ i) (hy : y.toNat < 2 ^ i) : (x ^^^ y).toNat < 2 ^ i := by rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow hx hy
  simp only [Late.cl, clAdd, clM4, clM, Bf.Wd.add]
  repeat' first | assumption | apply m | apply o | apply n
end KL.Clmul
