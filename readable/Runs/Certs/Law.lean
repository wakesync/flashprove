-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL.Dist.rhos on arrays that are packed into one number, 128 bits an entry. -/
import KL.DistLaw
namespace Certs
open Finset KL.Dist Cube2.Ck Cube2.Ck.V
noncomputable section
def pack (n : ℕ) (d : ℕ → ℕ) : ℕ := ∑ v ∈ range n, d v * (2 ^ 128) ^ v
def onesK (n : ℕ) : ℕ := ((♮1 <<. ♮128 *. n) -. ♮1) /. ♮340282366920938463463374607431768211455
def roundK (X one : ℕ) : ℕ := Nat.land (X >>. ♮16) (one *. ♮5192296858534827628530496329220095) +. one
/-- X is the law, Y the same backwards, and the middle entry of their product the sum of squares. -/
def rhosK (A C D : ℕ) (l : List ℕ) : ℕ → ℕ → ℕ → Bool := List.rec (fun _ _ _ => true) (fun r _ ih n X Y =>
  fy (n +. A -. ♮1) fun n => fy (onesK n) fun one => fy (roundK (X *. C) one) fun X => fy (roundK (Y *. D) one) fun Y =>
  cond (Nat.beq ((X *. Y >>. ♮128 *. (n -. ♮1)) %. ♮340282366920938463463374607431768211456 <<. ♮108) r) (ih n X Y) false) l
def rhoK (A : ℕ) (l : List ℕ) : Bool := decide (0 < A ∧ A ≤ 256 ∧ l.length = 129 ∧ l.headD 0 = (65536 / A + 1) * 2 ^ 184) &&
  fy (65536 / A * onesK A + onesK (65536 % A)) fun C => fy ((65536 / A + 1) * onesK A - onesK (A - 65536 % A)) fun D =>
  rhosK A C D l.tail ♮1 ♮70368744177664 ♮70368744177664

theorem pack_congr {n d e} (h : ∀ v < n, d v = e v) : pack n d = pack n e := sum_congr rfl fun v m => by rw [h v (mem_range.1 m)]
theorem pack_bit (n) : ∀ d : ℕ → ℕ, (∀ v < n, d v < 2 ^ 128) → ∀ j, (pack n d).testBit j = (j / 128 < n && (d (j / 128)).testBit (j % 128)) := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    intro d h j
    have : pack (n + 1) d = 2 ^ 128 * pack n (fun v => d (v + 1)) + d 0 := by
      rw [pack, sum_range_succ', pack, mul_sum, pow_zero, mul_one]; generalize 2 ^ 128 = B
      exact congrArg (· + _) (sum_congr rfl fun _ _ => by ring)
    rw [this, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    split
    · rw [Nat.div_eq_of_lt ‹_›, Nat.mod_eq_of_lt ‹_›]; simp
    · rw [ih _ fun v m => h _ (by omega), show j / 128 = (j - 128) / 128 + 1 by omega, show (j - 128) % 128 = j % 128 by omega]; simp
theorem ones_eq (n) : onesK n = pack n fun _ => 1 := by
  simp only [pack, one_mul]; rw [Nat.geomSum_eq (by norm_num), ← pow_mul, onesK, shl_eq]; rw [show 2 ^ 128 - 1 = ♮340282366920938463463374607431768211455 by norm_num]; exact congrArg (fun x => (x - 1) / _) (one_mul _)
theorem pack_add (n d e) : pack n d + pack n e = pack n fun v => d v + e v := by simp only [pack, ← sum_add_distrib, add_mul]
theorem pack_scale (n c d) : c * pack n d = pack n fun v => c * d v := by simp only [pack, mul_sum, mul_assoc]
theorem pack_less {m n} (h : m ≤ n) : pack m (fun _ => 1) = pack n fun v => if v < m then 1 else 0 := by
  simp only [pack, ite_mul, zero_mul, ← sum_filter]; congr 1; ext; simp; omega
theorem round_eq {n d} (h : ∀ v < n, d v < 2 ^ 128) : roundK (pack n d) (onesK n) = pack n fun v => d v / 65536 + 1 := by
  rw [← pack_add, ones_eq]
  refine congrArg (· + _) (Nat.eq_of_testBit_eq fun j => ?_)
  rw [mu, mul_comm, pack_scale, show (♮5192296858534827628530496329220095 : ℕ) = 2 ^ 112 - 1 by norm_num]
  refine (Nat.testBit_and ..).trans ?_
  rw [shr_eq, Nat.testBit_div_two_pow, pack_bit _ _ h, pack_bit _ _ fun _ _ => by norm_num, pack_bit _ _ fun v m => (Nat.div_le_self ..).trans_lt (h v m),
    mul_one, Nat.testBit_two_pow_sub_one, show 65536 = 2 ^ 16 from rfl, Nat.testBit_div_two_pow]
  by_cases a : j % 128 < 112
  · rw [show (j + ♮16) / 128 = j / 128 by show (j + 16) / 128 = _; omega, show (j + ♮16) % 128 = j % 128 + 16 by show (j + 16) % 128 = _; omega]; simp [a]; tauto
  · by_cases b : j / 128 < n
    · rw [Nat.testBit_lt_two_pow ((h _ b).trans_le (Nat.pow_le_pow_right two_pos (show 128 ≤ j % 128 + 16 by omega)))]; simp [a]
    · simp [b]
theorem digit_eq {n d k} (h : ∀ v < n, d v < 2 ^ 128) (hk : k < n) : pack n d / 2 ^ (128 * k) % 2 ^ 128 = d k := Nat.eq_of_testBit_eq fun j => by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, pack_bit _ _ h]
  by_cases a : j < 128
  · rw [show (j + 128 * k) / 128 = k by omega, show (j + 128 * k) % 128 = j by omega]; simp [a, hk]
  · rw [Nat.testBit_lt_two_pow (x := d k) ((h _ hk).trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; simp [a]
def cv (n m : ℕ) (p c : ℕ → ℕ) (v : ℕ) : ℕ := ∑ a ∈ range m, ∑ i ∈ range n, if i + a = v then p i * c a else 0
theorem pack_mul (n m p c) : pack n p * pack m c = pack (n + m - 1) (cv n m p c) := by
  simp only [pack, cv, sum_mul]; rw [sum_comm (s := range (n + m - 1))]; simp only [mul_sum]; rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq]
  rw [if_pos (by simp only [mem_range] at *; omega), pow_add]; ring
theorem cv_le {n m p c v M} (h : ∀ i < n, p i ≤ M) : cv n m p c v ≤ M * ∑ a ∈ range m, c a := by
  rw [mul_sum]
  refine sum_le_sum fun a _ => (sum_le_sum (g := fun i => if v - a = i then M * c a else 0) fun i hi => ?_).trans (by rw [sum_ite_eq]; split <;> simp)
  split
  · rw [if_pos (by omega)]; exact Nat.mul_le_mul_right _ (h i (mem_range.1 hi))
  · exact Nat.zero_le _
theorem cv_back {n m p c v} (h : v < n + m - 1) : cv n m (fun i => p (n - 1 - i)) (fun a => c (m - 1 - a)) v = cv n m p c (n + m - 1 - 1 - v) := by
  rw [cv, cv, ← sum_range_reflect (fun a => ∑ i ∈ range n, if i + a = n + m - 1 - 1 - v then p i * c a else 0)]
  refine sum_congr rfl fun a ha => ?_
  rw [← sum_range_reflect (fun i => if i + (m - 1 - a) = n + m - 1 - 1 - v then p i * c (m - 1 - a) else 0)]
  exact sum_congr rfl fun i hi => if_congr (by simp only [mem_range] at *; omega) rfl rfl
def cnt (A a : ℕ) : ℕ := 65536 / A * 1 + if a < 65536 % A then 1 else 0
theorem cnt_sum {A} (hA : 0 < A) (g : ℕ → ℕ) : ∑ a ∈ range A, g a * cnt A a = 65536 / A * ∑ a ∈ range A, g a + ∑ a ∈ range (65536 % A), g a := by
  have := Nat.mod_lt 65536 hA
  simp only [cnt, mul_add, sum_add_distrib, mul_one, mul_ite, mul_zero, ← sum_filter, ← sum_mul]
  rw [mul_comm]; congr 2; ext; simp; omega
theorem step_eq {A P v} (hA : 0 < A) (h : v < P.size + A - 1) : (lawStep A P).getD v 0 = cv P.size A (P.getD · 0) (cnt A) v / 65536 + 1 := by
  simp only [lawStep, Array.getD_eq_getD_getElem? (xs := Array.ofFn _), Array.getElem?_ofFn, window, dif_pos h, Option.getD_some, ← cnt_sum hA]
  refine congrArg (· / 65536 + 1) (sum_congr rfl fun a _ => ?_)
  split
  · rw [sum_congr rfl (g := fun i => if v - a = i then P.getD i 0 * cnt A a else 0) fun i _ => if_congr (by omega) rfl rfl, sum_ite_eq]
    split; rfl; rename_i g; simp [show P.size ≤ v - a by simpa using g]
  · rw [zero_mul, sum_eq_zero fun i _ => if_neg (by omega)]
attribute [local irreducible] pack roundK onesK lawStep squares cv
theorem rhosK_cons {A C D r l n X Y N X' Y'} (h : rhosK A C D (r :: l) n X Y = true) (hN : n + A - 1 = N) (hX : roundK (X * C) (onesK N) = X') (hY : roundK (Y * D) (onesK N) = Y') :
    X' * Y' / 2 ^ (128 * (N - 1)) % 2 ^ 128 * 2 ^ 108 = r ∧ rhosK A C D l N X' Y' = true := by
  subst hN hX hY
  rw [rhosK] at h
  simp only [fy_eq', shr_eq, shl_eq, Bool.cond_false_right, Bool.and_eq_true, Nat.beq_eq] at h
  rw [show 2 ^ 128 = ♮340282366920938463463374607431768211456 by norm_num]
  refine ⟨h.1, ?_⟩
  rw [rhosK]; simp only [fy_eq', shr_eq, shl_eq, Bool.cond_false_right]; exact h.2
theorem rhosK_ok {A} (hA : 0 < A) (a2 : A ≤ 256) (l : List ℕ) : ∀ P : Array ℕ, 0 < P.size → P.size + 255 * l.length ≤ 2 ^ 16 → (∀ v < P.size, P.getD v 0 + l.length ≤ 2 ^ 47) →
    rhosK A (pack A (cnt A)) (pack A fun a => cnt A (A - 1 - a)) l P.size (pack P.size (P.getD · 0)) (pack P.size fun i => P.getD (P.size - 1 - i) 0) = true →
    rhos A l.length P = l := by
  induction l with
  | nil => intros; rfl
  | cons r l ih =>
    intro P p0 p1 p2 h
    rw [List.length_cons] at *
    have size : (lawStep A P).size = P.size + A - 1 := by unfold lawStep; exact Array.size_ofFn
    have low (v) : cv P.size A (P.getD · 0) (cnt A) v ≤ (2 ^ 47 - (l.length + 1)) * 65536 := by
      have := cnt_sum hA fun _ => 1
      simp only [one_mul, sum_const, card_range, smul_eq_mul, mul_one, Nat.div_add_mod'] at this
      exact this ▸ cv_le fun i m => by have := p2 i m; omega
    have next (v) (m : v < (lawStep A P).size) : (lawStep A P).getD v 0 + l.length ≤ 2 ^ 47 := by
      have := low v; rw [step_eq hA (size ▸ m)]; omega
    replace h := rhosK_cons h size.symm (X' := pack (lawStep A P).size ((lawStep A P).getD · 0)) (Y' := pack (lawStep A P).size fun v => (lawStep A P).getD ((lawStep A P).size - 1 - v) 0)
      (by rw [size, pack_mul, round_eq fun v _ => by have := low v; omega]; exact pack_congr fun v m => (step_eq hA m).symm)
      (by rw [size, pack_mul, round_eq fun v m => by have := low (P.size + A - 1 - 1 - v); rw [cv_back (p := (P.getD · 0)) m]; omega]
          exact pack_congr fun v m => by rw [cv_back (p := (P.getD · 0)) m, step_eq hA (by omega)])
    have big : 0 < (lawStep A P).size ∧ (lawStep A P).size + 255 * l.length ≤ 2 ^ 16 := by omega
    rw [rhos]
    generalize lawStep A P = Q at *
    rw [ih Q big.1 big.2 next h.2, ← h.1, pack_mul]
    refine congrArg (· * _ :: l) (Eq.trans ?_ (digit_eq (fun v _ => (cv_le (M := 2 ^ 47) fun i m => by have := next i m; omega).trans_lt ?_) (by omega)).symm)
    · have e : squares Q = ∑ v ∈ range Q.size, Q.getD v 0 * Q.getD v 0 := by
        unfold squares; generalize Q.size = n; induction n with | zero => rfl | succ n ih => rw [Nat.fold_succ, ih, sum_range_succ]
      unfold cv
      rw [e, ← sum_range_reflect]
      refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      rw [sum_congr rfl (g := fun i => if Q.size - 1 - a = i then Q.getD i 0 * Q.getD (Q.size - 1 - a) 0 else 0) fun i _ => if_congr (by omega) rfl rfl, sum_ite_eq, if_pos (mem_range.2 (by omega))]
    · have := sum_le_card_nsmul (range Q.size) (fun a => Q.getD (Q.size - 1 - a) 0) (2 ^ 47) fun a _ => by have := next (Q.size - 1 - a) (by omega); omega
      rw [card_range, smul_eq_mul] at this; omega
theorem rho_ok {A l} (h : rhoK A l = true) : rhoOf A = l := by
  simp only [rhoK, fy_eq', Bool.and_eq_true, decide_eq_true_eq, ones_eq] at h
  obtain ⟨⟨a1, a2, len, head⟩, h⟩ := h
  obtain _ | ⟨x, l⟩ := l; · cases len
  have r := Nat.mod_lt 65536 a1
  have e (d) : pack 1 d = d 0 := by unfold pack; simp
  rw [rhoOf, ← head, show 128 = l.length by simp at len; omega, rhosK_ok a1 a2 l _ (by simp) (by simp at len ⊢; omega) (by simp at len ⊢; omega)]; rfl
  rw [pack_less r.le, pack_less (Nat.sub_le A _), pack_scale, pack_add, Nat.sub_eq_of_eq_add (c := pack A fun a => cnt A (A - 1 - a))] at h
  · rw [show #[2 ^ 46].size = 1 from rfl, e, e]; exact h
  · rw [pack_scale, pack_add]; exact pack_congr fun v m => by unfold cnt; split_ifs <;> omega
end
end Certs
