-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistFast.lean: twins for the compiler of the library's checker on numbers, which is written for the kernel, and a few of our own. -/
import Theory.Cube2.CkVBox
import Counting.Dist.Cube
import Counting.Dist.Block
namespace KL.Dist
open Finset HZ Cube Cube2 Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
namespace Fast
@[inline] def fy' {α : Type} (x : ℕ) (k : ℕ → α) : α := k x
@[csimp] theorem fy_twin : @fy = @fy' := rfl
@[inline] def tab' {α : Type} (f : ℕ → ℕ) (n : ℕ) (k : List ℕ → α) : α := k ((List.range n).map f)
@[csimp] theorem tab_twin : @tab = @tab' := by funext _ f n k; exact tab_eq ..
@[inline] def mx' (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
@[csimp] theorem mx_twin : @mx = @mx' := rfl
@[inline] def mn' (a b : ℕ) : ℕ := cond (Nat.ble a b) a b
@[csimp] theorem mn_twin : @mn = @mn' := rfl
@[csimp] theorem fac_twin : @fac = @Nat.factorial := funext fac_eq
def cho' (n : ℕ) : ℕ → ℕ | 0 => 1 | j + 1 => cho' n j * (n - j) / (j + 1)
@[csimp] theorem cho_twin : @cho = @cho' := by funext n k; induction k with | zero => rfl | succ k ih => rw [cho', ← ih]; rfl
def nth' (l : List ℕ) (i : ℕ) : ℕ := l.getD i 0
@[csimp] theorem nth_twin : @nth = @nth' := by funext l i; exact nth_eq ..
def hor' (Z : ℕ) : List ℕ → ℕ | [] => 0 | b :: l => ((b + hor' Z l) * Z) >>> 40 + 1
@[csimp] theorem hor_twin : @hor = @hor' := by funext Z l; induction l with | nil => rfl | cons b l ih => rw [hor', ← ih]; rfl
def lgBy (bits : ℕ) : List ℕ → ℕ → ℕ | [], acc => acc | s :: l, acc => if bits ≤ acc + s then lgBy bits l acc else lgBy bits l (acc + s)
def lg' (l : List ℕ) (x acc : ℕ) : ℕ := lgBy (if x = 0 then 0 else x.log2 + 1) l acc
@[csimp] theorem lg_twin : @lg = @lg' := by
  funext l x acc
  induction l generalizing acc with
  | nil => rfl
  | cons s l ih =>
    have e : Nat.beq (x >>. (acc + s)) 0 = decide ((if x = 0 then 0 else x.log2 + 1) ≤ acc + s) := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, shr_eq, Nat.div_eq_zero_iff_lt (by positivity), decide_eq_true_eq]
      split
      · simp [*]
      · exact (Nat.log2_lt ‹_›).symm
    rw [lg', lgBy, ← lg', ← lg', ← ih, ← ih, ← Bool.cond_decide, ← e]; rfl
def allV' {α : Type} (p : α → Bool) (l : List α) : Bool := l.all p
@[csimp] theorem allV_twin : @allV = @allV' := by
  funext _ p l; induction l with | nil => rfl | cons a l ih => rw [allV', List.all_cons, ← allV', ← ih]; show cond (p a) _ false = _; cases p a <;> rfl
def dotV' : List ℕ → List ℕ → ℕ → ℕ | y :: b, x :: a, j => j * x * y + dotV' b a (j + 1) | _, _, _ => 0
@[csimp] theorem dotV_twin : @dotV = @dotV' := by
  funext b a j; induction b generalizing a j with | nil => cases a <;> rfl | cons y b ih => cases a; rfl; rw [dotV', ← ih]; rfl
def iter {α : Type} (z : α) (f : ℕ → α → α) : ℕ → α | 0 => z | n + 1 => f n (iter z f n)
theorem iter_eq {α : Type} (z : α) (f : ℕ → α → α) (n : ℕ) : Nat.rec (motive := fun _ => α) z f n = iter z f n := by induction n with | zero => rfl | succ n ih => rw [iter, ← ih]
def fL' (M : ℕ) (vl : List ℕ) : ℕ → List ℕ := iter [♮1 <<. ♮320] fun t ih => fy (M *. dotV ih vl ♮1 /. (t +. ♮1 <<. ♮320) +. ♮1) fun x => x :: ih
@[csimp] theorem fL_twin : @fL = @fL' := by funext M vl s; unfold fL fL'; exact iter_eq ..
open Lean Elab Command in
/-- The same body under a new name. -/
elab "again " cs:ident* : command => do
  for c in cs do
    let n ← liftCoreM (realizeGlobalConstNoOverload c); let x := mkIdent (n.componentsRev.head!.appendAfter "'")
    elabCommand (← `(def $x := delta% @$c))
    elabCommand (← `(@[csimp] theorem $(mkIdent (x.getId.appendAfter "_twin")) : @$c = @$x := rfl))
again BB L11 man V.mk nrm upk V.mul pw1 pw V.big leN ent V.inv smallV tailG rhG hG bG qV
end Fast

/-- At least n / 2^k. -/
def nrm (n k : ℕ) : ℕ := let s := n.log2; V.mk (n <<. ♮64) s (BB +. s -. (k +. ♮64))
theorem nrm_ge (n k : ℕ) : (n : ℝ) / 2 ^ k ≤ V.val (nrm n k) := by
  refine le_trans (le_of_eq ?_) (mk_ge' (Nat.shiftLeft n 64) _ (BB + n.log2 - (k + 64)) (t := -((k + 64 : ℕ) : ℤ)) (by omega))
  rw [shl_eq, zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp
theorem nrm_zero (n : ℕ) : (n : ℝ) ≤ V.val (nrm n ♮0) := by simpa using! nrm_ge n 0
def upk (n d k : ℕ) : ℕ := nrm ((n <<. k) /. d +. ♮1) k
theorem upk_ge (n k : ℕ) {d : ℕ} (hd : 0 < d) : (n : ℝ) / d ≤ V.val (upk n d k) := by
  refine le_trans ?_ (nrm_ge _ k)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (div_succ_ge (Nat.shiftLeft n k) hd)
  rw [shl_eq]; push_cast; ring
attribute [local irreducible] V.mul nrm V.val tailG hor
def pw (a n : ℕ) : ℕ := if n = 0 then nrm 1 0 else if n = 1 then a else let h := pw (V.mul a a) (n / 2); if n % 2 = 1 then V.mul h a else h
theorem pw_le {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : x ≤ V.val a) (n : ℕ) : x ^ n ≤ V.val (pw a n) := by
  induction n using Nat.strong_induction_on generalizing x a with | _ n ih =>
  rw [pw]
  split_ifs with h0 h1 h2
  · simpa [h0] using! nrm_ge 1 0
  · rwa [h1, pow_one]
  all_goals have := ih (n / 2) (by omega) (mul_self_nonneg x) (mul_le hx ha ha); rw [← sq, ← pow_mul] at this
  · exact le_trans (by rw [← pow_succ, show 2 * (n / 2) + 1 = n by omega]) (mul_le hx this ha)
  · rwa [show 2 * (n / 2) = n by omega] at this
def ent (n k : ℕ) : ℕ := fy (n -. k) fun m => V.mul (pw (upk k n ♮128) k) (pw (upk m n ♮128) m)

/-- The tail of exp (Y / D) from term L on, over that term, in units of 2^-32. -/
def rest (Y D : ℕ) : (J L : ℕ) → ℕ
  | 0, _ => 2 ^ 33
  | J + 1, L => 2 ^ 32 + (Y * rest Y D J (L + 1) / (D * (L + 1)) + 1)
theorem rest_ge {Y D : ℕ} (hD : 0 < D) (n) : ∀ J L : ℕ, 2 * (Y / D : ℝ) ≤ (L + J : ℕ) + 1 → ∑ k ∈ Ico L n, (Y / D : ℝ) ^ k / k.factorial ≤ (Y / D : ℝ) ^ L / L.factorial * (rest Y D J L / 2 ^ 32)
  | 0, L, h => (Cube.Ck.exp_tail (by positivity) h n).trans_eq (by simp only [rest]; push_cast; ring)
  | J + 1, L, h => by
    rcases le_or_gt n L with g | g
    · rw [Ico_eq_empty_of_le g, sum_empty]; positivity
    rw [sum_eq_sum_Ico_succ_bot g, rest, Nat.cast_add, add_div, mul_add]
    refine add_le_add (by norm_num) ((rest_ge hD n J (L + 1) (by rwa [add_assoc L, add_comm 1])).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (div_succ_ge _ (by positivity)) (by positivity)) (by positivity))))
    rw [Nat.factorial_succ, pow_succ (Y / D : ℝ)]; generalize (Y / D : ℝ) ^ L = a; push_cast; field_simp
/-- The series of a cube over 2^320. -/
def serH (r K1 base Y tmn : ℕ) (vl : List ℕ) : ℕ := 2 ^ 320 + hor Y vl + (tailG r K1 base Y tmn * rest Y (tmn * 2 ^ 24) (2 * Y / (tmn * 2 ^ 24) - K1) K1 / 2 ^ 33 + 1)
theorem coef_le_serH {r M s K base Y tmn : ℕ} {v : ℕ → ℕ} (hY : 0 < Y) (htmn : 0 < tmn) :
    coef M s (wV K (((base : ℝ) / 2 ^ 48) ^ (r + 1)) ((tmn : ℝ) / 2 ^ 16)⁻¹ v) ≤ ((serH r (K + 1) base Y tmn ((List.range K).map v) : ℝ) / 2 ^ 320) ^ M / ((Y : ℝ) / 2 ^ 40) ^ s := by
  have w0 := wV_nonneg (K := K) (B := ((base : ℝ) / 2 ^ 48) ^ (r + 1)) (ti := ((tmn : ℝ) / 2 ^ 16)⁻¹) v (by positivity) (by positivity)
  refine coef_le_series w0 (by positivity) ((sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left _ (K + 1))) fun k _ _ => by have := w0 k; positivity).trans ?_)
  have S0 : (0 : ℝ) < 2 ^ 320 := by positivity
  rw [← sum_range_add_sum_Ico _ (le_max_right _ _), sum_range_succ', serH, Nat.cast_add, Nat.cast_add, add_div, add_div, Nat.cast_pow, Nat.cast_ofNat, div_self S0.ne', add_comm 1]
  refine add_le_add (add_le_add (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (hor_ge Y K v) S0.le)) (by simp [wV])) ?_
  · rw [sum_div]
    refine sum_congr rfl fun i hi => ?_
    rw [wV, if_neg (by omega), if_pos (Nat.succ_le_of_lt (mem_range.1 hi)), Nat.add_sub_cancel]
    generalize (2 : ℝ) ^ 320 = S; field_simp
  rw [sum_congr rfl (g := fun k => ((base : ℝ) / 2 ^ 48) ^ (r + 1) * ((Y / (tmn * 2 ^ 24 : ℕ) : ℝ) ^ k / k.factorial)) fun k hk => ?_, ← mul_sum]
  swap
  · have := (mem_Ico.1 hk).1
    rw [wV, if_neg (by omega), if_neg (by omega), mul_assoc, ← mul_pow, mul_div_assoc]
    congr 3; push_cast; field_simp; norm_num
  generalize K + 1 = L
  have D0 : 0 < tmn * 2 ^ 24 := by positivity
  refine (mul_le_mul_of_nonneg_left (rest_ge D0 _ (2 * Y / (tmn * 2 ^ 24) - L) L ?_) (by positivity)).trans ?_
  · rw [← mul_div_assoc]
    refine le_trans (by rw [Nat.cast_mul 2, Nat.cast_ofNat]) ((div_succ_ge (2 * Y) D0).trans ?_)
    exact_mod_cast Nat.succ_le_succ le_add_tsub
  generalize rest _ _ _ _ = R
  rw [le_div_iff₀ S0]
  refine le_trans ?_ (div_succ_ge _ (by positivity))
  rw [Nat.cast_mul _ R, mul_div_assoc _ (R : ℝ), tailG_eq]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (div_succ_ge _ (by positivity)) (by positivity))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, div_pow, mul_pow, pow_add (2 : ℝ) (48 * _), pow_mul, pow_succ (2 : ℝ) 320]
  generalize (2 : ℝ) ^ 320 = S, ((2 : ℝ) ^ 48) ^ (r + 1) = A, ((2 : ℝ) ^ 24) ^ L = A'
  ring
end KL.Dist
