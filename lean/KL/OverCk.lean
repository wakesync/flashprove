-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/OverCk.lean: a checker for the numbers on overflow, and its soundness. -/
import KL.OverTop
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option synthInstance.maxSize 2000
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
@[specialize] def sumN (f : ℕ → ℕ) : ℕ → ℕ | 0 => 0 | a + 1 => sumN f a + f a
@[specialize] def prodN (f : ℕ → ℕ) : ℕ → ℕ | 0 => 1 | a + 1 => prodN f a * f a
@[specialize] def allN (f : ℕ → Bool) : ℕ → Bool | 0 => true | a + 1 => cond (f a) (allN f a) false
theorem sumN_eq (f n) : sumN f n = ∑ a ∈ range n, f a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem prodN_eq (f n) : prodN f n = ∏ a ∈ range n, f a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prod_range_succ, ← ih]; rfl
theorem allN_lt {f n} (h : allN f n = true) : ∀ a < n, f a = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' : cond (f n) (allN f n) false = true := h
    intro a ha
    cases e : f n <;> simp [e] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with g | rfl
    exacts [ih h' a g, e]
/-- Entry i of a table, in units of 2^-64. -/
@[inline] def cell (T : Array ℕ) (i : ℕ) : ℕ := T.getD i 0
def gap (a b : ℕ) : ℕ := Nat.add (Nat.sub a b) (Nat.sub b a)
/-- θ = T / 2^20, ξ = X / 2^32, tables W and F, P ≤ p / 2^64, θ L ≥ n. -/
structure OvNum where
  (T X : ℕ) (W : Array ℕ) (F : List (Array ℕ)) (p V n : ℕ)
@[inline] def opN (A X : ℕ) (f : ℕ → ℕ) : ℕ := f (A / 2) * 2 ^ 48 + X * sumN (fun a => ((65535 - a) / A + 1) * f a) A
namespace OvNum
variable (k : OvNum) (A : ℕ) (P : Dl)
def okW : Bool := decide (k.T ^ 2 * 2 ^ (P.r + 1) < 2 ^ 45) && Nat.ble (2 ^ 64) (cell k.W 0) &&
  allN (fun n => Nat.ble (cell k.W n * (2 ^ 45) ^ (2 * n + 1)) (cell k.W (n + 1) * (2 ^ 45 - k.T ^ 2 * 2 ^ (P.r + 1)) ^ (2 * n + 1))) ((P.r + 2) * (A / 2))
def ok0 : Bool := allN (fun i => Nat.ble (cell k.W (gap i ((P.r + 2) * (A / 2)))) (cell (k.F.getD 0 #[]) i)) (2 * ((P.r + 2) * (A / 2)) + 1)
def okF (n : ℕ) : Bool := allN (fun j => Nat.ble (opN A k.X fun a => Nat.mul (cell k.W (gap a (A / 2))) (cell (k.F.getD n #[]) (Nat.add (Nat.add (n * (A / 2)) j) a)))
  (cell (k.F.getD (n + 1) #[]) ((n + 1) * (A / 2) + j) * 2 ^ 112)) (2 * ((P.r + 1 - n) * (A / 2)) + 1)
def okP : Bool := Nat.ble (opN A k.X fun b => opN A k.X fun a => Nat.mul (cell k.W (gap a b)) (cell (k.F.getD P.r #[]) (Nat.add (Nat.add (P.r * (A / 2)) b) a))) (k.p * 2 ^ 160)
def okV : Bool := Nat.ble 1 k.X && Nat.ble 1 P.r && Nat.ble 1 P.B && Nat.ble ((2 ^ 32 + k.X) ^ (P.B * P.c - P.M * (P.r + 2)) * k.p ^ P.M * (2 ^ 32) ^ P.c * prodN (· + 1) P.c)
  (k.V * k.X ^ P.c * prodN (P.B * P.c - ·) P.c * (2 ^ 32) ^ (P.B * P.c - P.M * (P.r + 2)) * (2 ^ 64) ^ P.M)
def okE (s L e : ℕ) : Bool := Nat.ble (k.n * 2 ^ 20) (k.T * L) && Nat.ble (2 * (1005 * k.V) ^ s * (10 ^ 10) ^ k.n * 2 ^ e) (1000 ^ s * 27182818283 ^ k.n)
/-- **The check of a dealing.** -/
def ok (s L e : ℕ) : Bool := k.okW A P && k.ok0 A P && allN (k.okF A P) P.r && k.okP A P && k.okV P && k.okE s L e
/-- Untrusted: the least tables for θ and ξ. -/
def fill (L T X : ℕ) : OvNum := let h := A / 2; let R := (P.r + 2) * h; let N := 2 ^ 45 - T ^ 2 * 2 ^ (P.r + 1); let up (a b : ℕ) := (a + b - 1) / b
  let W := R.fold (fun n _ W => W.push (up (cell W n * (2 ^ 45) ^ (2 * n + 1)) (N ^ (2 * n + 1)))) #[2 ^ 64]
  let F := P.r.fold (fun n _ F => let f := F.getLastD #[]; F ++ [.ofFn (n := 2 * R + 1 - (n + 1) * h) fun i =>
    if i < (n + 1) * h then 0 else up (opN A X fun a => cell W (gap a h) * cell f (i - h + a)) (2 ^ 112)]) [.ofFn (n := 2 * R + 1) fun i => cell W (gap i R)]
  let p := up (opN A X fun b => opN A X fun a => cell W (gap a b) * cell (F.getLastD #[]) (P.r * h + b + a)) (2 ^ 160); let e := P.B * P.c - P.M * (P.r + 2)
  ⟨T, X, W, F, p, up ((2 ^ 32 + X) ^ e * p ^ P.M * (2 ^ 32) ^ P.c * prodN (· + 1) P.c) (X ^ P.c * prodN (P.B * P.c - ·) P.c * (2 ^ 32) ^ e * (2 ^ 64) ^ P.M), T * L / 2 ^ 20⟩
variable {k A P}
theorem w_le (h : k.okW A P = true) (s : ℤ) {n : ℕ} (hs : s.natAbs = n) (hn : n ≤ (P.r + 2) * (A / 2)) : Mat.wgt (k.T / 2 ^ 20) P.r s ≤ cell k.W n / 2 ^ 64 := by
  simp only [okW, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  generalize hN : k.T ^ 2 * 2 ^ (P.r + 1) = N at h1 h3
  have e : Mat.wgt (k.T / 2 ^ 20) P.r s = Real.exp (N / 2 ^ 45) ^ (n ^ 2) := by
    rw [← Real.exp_nat_mul, Mat.wgt, ← hN, ← hs]
    push_cast
    rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]
    congr 1; ring
  have p1 : (0 : ℝ) < (2 ^ 45 - N : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h1
  have b : Real.exp (N / 2 ^ 45) * (2 ^ 45 - N : ℕ) ≤ 2 ^ 45 := by
    have h4 := Real.add_one_le_exp (-(N / 2 ^ 45 : ℝ))
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.exp_pos (N / 2 ^ 45)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h5
    rw [Nat.cast_sub h1.le]; push_cast; linarith
  rw [e, le_div_iff₀ (by positivity)]
  clear e hs
  induction n with
  | zero => rw [pow_two, mul_zero, pow_zero, one_mul]; exact_mod_cast h2
  | succ n ih =>
    have h4 := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true (allN_lt h3 n hn))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow (2 ^ 45 - N), Nat.cast_pow, Nat.cast_ofNat] at h4
    refine le_of_mul_le_mul_right (le_trans ?_ h4) (pow_pos p1 _)
    have h5 := pow_le_pow_left₀ (by positivity) b (2 * n + 1)
    refine le_trans (le_of_eq ?_) (mul_le_mul (ih (by omega)) h5 (by positivity) (by positivity))
    rw [show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add, mul_pow]; ring
end OvNum
theorem opN_le (m : Mat) (hA : 0 < m.A) (X : ℕ) (l) (g : ℤ → ℝ) (hg : ∀ s, 0 ≤ g s) (f : ℕ → ℕ) {S : ℝ} (hS : 0 < S) (h : ∀ a < m.A, g (a - (m.A / 2 : ℕ)) ≤ f a / S) :
    ∑ x, Mat.om (X / 2 ^ 32) x * g (m.vl l x) ≤ opN m.A X f / (2 ^ 48 * S) := by
  refine (m.op_le hA (by positivity) l g hg).trans ?_
  have h0 := h (m.A / 2) (by omega)
  rw [sub_self] at h0
  refine (add_le_add h0 (mul_le_mul_of_nonneg_left (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a (mem_range.1 ha)) (by positivity)) (by positivity))).trans_eq ?_
  simp only [opN, sumN_eq, ← mul_div_assoc, ← sum_div, ← Nat.cast_mul, ← Nat.cast_sum]
  generalize ∑ a ∈ range m.A, ((65535 - a) / m.A + 1) * f a = q
  push_cast; field_simp; ring
theorem gap_eq (a b : ℕ) : ((a : ℤ) - b).natAbs = gap a b := by simp only [gap, Nat.add_eq, Nat.sub_eq]; omega
theorem OvNum.sound (m : Mat) (hA : 0 < m.A) {P : Dl} {k : OvNum} {T L e : ℕ} (h : k.ok m.A P T L e = true) : m.Over T P L e := by
  simp only [OvNum.ok, Bool.and_eq_true, OvNum.okV, OvNum.okE, OvNum.okP, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hW, h0⟩, hF⟩, hp⟩, ⟨⟨hX, hr⟩, hB⟩, hV⟩, hn, hE⟩ := h
  have w0 : ∀ s, 0 ≤ Mat.wgt (k.T / 2 ^ 20) P.r s := fun _ => (Real.exp_pos _).le
  refine ⟨k.T / 2 ^ 20, k.V, by positivity, ⟨hr, k.X / 2 ^ 32, k.p / 2 ^ 64, by positivity, fun l => ?_, ?_⟩, ?_⟩
  · generalize hh : m.A / 2 = h at *
    let F (n : ℕ) (s : ℤ) : ℝ := cell (k.F.getD n #[]) (s + ((P.r + 2) * h : ℕ)).toNat / 2 ^ 64
    have F0 : ∀ n s, 0 ≤ F n s := fun _ _ => by positivity
    have key : ∀ (n i : ℕ) (s s' : ℤ) (j : ℕ), s.natAbs = j → j ≤ (P.r + 2) * h → s' + ((P.r + 2) * h : ℕ) = i →
        Mat.wgt (k.T / 2 ^ 20) P.r s * F n s' ≤ (Nat.mul (cell k.W j) (cell (k.F.getD n #[]) i) : ℕ) / 2 ^ 128 := fun n i s s' j a b c => by
      refine (mul_le_mul_of_nonneg_right (OvNum.w_le hW s a (hh ▸ b)) (F0 _ _)).trans_eq ?_
      simp only [F, c, Int.toNat_natCast, Nat.mul_eq]; push_cast; ring
    refine (cubeP_le (h := h) (F := F) (fun x => div_nonneg (by unfold wt; split_ifs <;> positivity) (by positivity)) w0 (fun x => ?_) (fun s hs => ?_) fun n hn s hs => ?_).trans ?_
    · have := Nat.mod_lt (x.2 l) hA
      unfold Mat.vl Mat.letter
      split_ifs <;> omega
    · have := Nat.le_of_ble_eq_true (allN_lt h0 (s + ((P.r + 2) * h : ℕ)).toNat (by rw [hh]; omega))
      rw [hh] at this
      refine (OvNum.w_le hW s (n := gap (s + ((P.r + 2) * h : ℕ)).toNat ((P.r + 2) * h)) (by rw [← gap_eq]; omega) (by rw [hh, ← gap_eq]; omega)).trans (div_le_div_of_nonneg_right (by exact_mod_cast this) (by positivity))
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, s + ((P.r + 1 - n) * h : ℕ) = j := ⟨(s + ((P.r + 1 - n) * h : ℕ)).toNat, by omega⟩
      have e1 : (P.r + 2) * h = (P.r + 1 - n) * h + n * h + h := by rw [← add_mul, ← add_one_mul]; congr 1; omega
      have := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_ble_eq_true (allN_lt (allN_lt hF n hn) j (by rw [hh]; omega)))
      refine (opN_le m hA k.X l (fun a => Mat.wgt (k.T / 2 ^ 20) P.r a * F n (s + a)) (fun _ => mul_nonneg (w0 _) (F0 _ _)) _ (S := 2 ^ 128) (by positivity) fun a ha =>
        key n (Nat.add (Nat.add (n * (m.A / 2)) j) a) _ _ (gap a (m.A / 2)) (gap_eq _ _) (by rw [← gap_eq]; omega) (by simp only [Nat.add_eq, hh]; omega)).trans
        ((div_le_div_of_nonneg_right this (by positivity)).trans_eq ?_)
      have e2 : (s + ((P.r + 2) * h : ℕ)).toNat = (n + 1) * h + j := by rw [add_one_mul]; omega
      simp only [F, e2, hh]; push_cast; ring
    · have e1 : (P.r + 2) * h = P.r * h + 2 * h := add_mul _ _ _
      refine (opN_le m hA k.X l (fun s => ∑ x', Mat.om (k.X / 2 ^ 32) x' * (Mat.wgt (k.T / 2 ^ 20) P.r (m.vl l x' - s) * F P.r (s + m.vl l x')))
        (fun _ => sum_nonneg fun _ _ => mul_nonneg (div_nonneg (by unfold wt; split_ifs <;> positivity) (by positivity)) (mul_nonneg (w0 _) (F0 _ _))) _ (S := 2 ^ 48 * 2 ^ 128) (by positivity) fun b hb =>
        opN_le m hA k.X l (fun a => Mat.wgt (k.T / 2 ^ 20) P.r (a - (b - (m.A / 2 : ℕ))) * F P.r (b - (m.A / 2 : ℕ) + a)) (fun _ => mul_nonneg (w0 _) (F0 _ _)) _ (by positivity) fun a ha =>
          key P.r (Nat.add (Nat.add (P.r * h) b) a) _ _ (gap a b) (by rw [← gap_eq]; congr 1; ring) (by rw [← gap_eq]; omega) (by simp only [Nat.add_eq, hh]; omega)).trans
        ((div_le_div_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hp) (by positivity)).trans_eq ?_)
      push_cast; ring
  · have e1 : prodN (P.B * P.c - ·) P.c = P.c.factorial * (P.B * P.c).choose P.c := by
      rw [prodN_eq, ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
    rw [e1, prodN_eq, prod_range_add_one_eq_factorial] at hV
    have hV := (Nat.cast_le (α := ℝ)).2 hV
    have f0 : (0 : ℝ) < P.c.factorial := by exact_mod_cast P.c.factorial_pos
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hV
    rw [show (1 + k.X / 2 ^ 32 : ℝ) = (2 ^ 32 + k.X) / 2 ^ 32 by field_simp, div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_eq_mul_div, ← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity)]
    refine le_of_mul_le_mul_right (hV.trans_eq ?_) f0
    generalize (2 ^ 32 : ℝ) = a; generalize (2 ^ 64 : ℝ) = b
    ring
  · have hn := (Nat.cast_le (α := ℝ)).2 hn
    have hE := (Nat.cast_le (α := ℝ)).2 hE
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hn hE
    have h1 : (27182818283 / 10 ^ 10 : ℝ) ^ k.n ≤ Real.exp (k.T / 2 ^ 20 * L) :=
      (pow_le_pow_left₀ (by positivity) (le_trans (by norm_num) Real.exp_one_gt_d9.le) _).trans (by
        rw [← Real.exp_nat_mul, mul_one]; exact Real.exp_le_exp.2 (by rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; exact hn))
    rw [Real.exp_neg, ← div_eq_mul_inv]
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) h1).trans ?_
    rw [div_mul_eq_mul_div, div_pow, div_pow, div_div_eq_mul_div, ← mul_div_assoc, div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hE
end KL.Dist
