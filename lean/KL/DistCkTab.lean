-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/DistCkTab.lean: the checker's tables of cubes' weights, over 2^320. -/
import KL.DistCube
import KL.DistFast
set_option linter.unusedSectionVars false
set_option autoImplicit false
namespace KL.Dist
open Finset Function HZ Cube Cube2
open scoped Classical NNRat
open Cube2.Ck Cube2.Ck.V Counting.Cert.Dk
noncomputable section

def lin (k T U kk an x a x0 : ℕ) : ℕ := (((an *. x <<. ♮48) +. ((♮1 <<. k) -. an) *. U *. a +. ((♮1 <<. k) -. an -. kk) *. T *. x0) >>. (k +. ♮48)) +. ♮1
def st (k T U kk a0 a1 x a x0 : ℕ) : ℕ := fy (lin k T U kk a0 x a x0) fun y => fy (lin k T U kk a1 x a x0) fun z => mx y z
def om (U x : ℕ) : ℕ := ((♮281474976710656 -. U) *. x >>. ♮48) +. ♮1
def ln (k c m : ℕ) : ℕ := mn (♮1 <<. (k -. m)) c
@[specialize] def zl (f : ℕ → ℕ → ℕ → ℕ) : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: l, m, x0 => f m x x0 :: zl f l (m + 1) x
@[inline] def zp (f : ℕ → ℕ → ℕ → ℕ) (X : List ℕ) (m x0 : ℕ) (c : List ℕ → Bool) : Bool := c (zl f X m x0)
def fZ (k c T U : ℕ) (A : List ℕ) (m x x0 : ℕ) : ℕ := fy (ln k c m) fun a => st k T U k ♮1 a x (nth (♮0 :: A) m) x0
def fA (k c T U m x x0 : ℕ) : ℕ := fy (ln k c m) fun a => st k T U k ♮1 a x x x0
def fD (k c T U m x x0 : ℕ) : ℕ := fy (ln k c m) fun a => fy (om U x) fun y => st k T U k ♮1 a y ♮0 x0
def fT (k c T U m x x0 : ℕ) : ℕ := fy (cond (Nat.blt m k) (ln k c m) ♮0) fun a => fy (om U x) fun y => st k T U ♮0 ♮0 a y ♮0 x0
def it (k c T U : ℕ) (g : Bool) : ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool
  | 0, A, Z, e => e A Z
  | n + 1, A, Z, e => zp (fA k c T U) A ♮1 ♮0 fun A' => cond g (it k c T U g n A' A' e) (zp (fZ k c T U A) Z ♮1 ♮0 fun Z' => it k c T U g n A' Z' e)
/-- The same with the coefficients made once. -/
@[specialize] def itBy (f : ℕ → ℕ → ℕ → ℕ) (k c T U : ℕ) (g : Bool) : ℕ → List ℕ → List ℕ → (List ℕ → List ℕ → Bool) → Bool
  | 0, A, Z, e => e A Z
  | n + 1, A, Z, e => zp f A ♮1 ♮0 fun A' => cond g (itBy f k c T U g n A' A' e) (zp (fZ k c T U A) Z ♮1 ♮0 fun Z' => itBy f k c T U g n A' Z' e)
def both' (k T U a : ℕ) : ℕ × ℕ := (a * 2 ^ 48 + (2 ^ k - a) * U, (2 ^ k - a - k) * T)
def it' (k c T U : ℕ) (g : Bool) (n : ℕ) (A Z : List ℕ) (e : List ℕ → List ℕ → Bool) : Bool := let p := both' k T U 1; let qs := Array.ofFn (n := k + 1) fun m => both' k T U (ln k c m); let s := k + 48
  itBy (fun m x x0 => if h : m < qs.size then let q := qs[m]; max (p.1 * x + p.2 * x0) (q.1 * x + q.2 * x0) >>> s + 1 else fA k c T U m x x0) k c T U g n A Z e
@[csimp] theorem it_twin : @it = @it' := by
  funext k c T U g n A Z e
  have l (a x x0) : lin k T U k a x x x0 = ((both' k T U a).1 * x + (both' k T U a).2 * x0) / 2 ^ (k + 48) + 1 := by
    simp only [lin, both', shl_eq, shr_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; rw [show (♮1 : ℕ) * 2 ^ k = 2 ^ k from one_mul _, add_mul, mul_right_comm]
  simp only [it']
  rw [show (fun m x x0 => dite _ _ _) = fA k c T U from funext₃ fun m x x0 => ?_]
  · induction n generalizing A Z with
    | zero => rfl
    | succ n ih => simp only [it, itBy, ih]
  · split; swap; rfl
    rw [fA, fy_eq', st, fy_eq', fy_eq', mx_eq, l, l, Nat.add_max_add_right, Nat.shiftRight_eq_div_pow, Array.getElem_ofFn]
    exact congrArg (· + 1) (Monotone.map_max (f := (· / _)) fun _ _ => Nat.div_le_div_right)
@[specialize] def alln (p : ℕ → Bool) : ℕ → Bool | 0 => true | i + 1 => cond (p i) (alln p i) false
def pN (r T tmn k i : ℕ) : ℕ := if k = 4 then 3 * 3 ^ (r + 1) * T ^ i * 2 ^ 16 * 2 ^ 320 / (8 ^ (r + 1) * 2 ^ (3 - i) * (2 ^ 48) ^ i * tmn) + 1 else 0
/-- v k! / 2^320 pays a cube with k places. -/
def cubeOK (r T U tmn : ℕ) (first : Bool) (k v : ℕ) : Bool :=
  fy (cho k (k /. ♮2)) fun c => fy (v *. fac k <<. ♮96) fun w => tab (fun i => (♮65536 ^. (i +. ♮1) <<. ♮320) /. tmn ^. (i +. ♮1) +. ♮1 +. ♮3 ^. (♮120 +. i)) k fun A0 => tab (fun _ => ♮0) k fun Z0 =>
  it k c T U (Nat.ble ♮5 k) r A0 (cond (Nat.ble ♮5 k) A0 Z0) fun A Z => zp (fD k c T U) A ♮1 ♮0 fun D => zp (fT k c T U) Z ♮1 ♮0 fun Y => zp (fT k c T U) Y ♮1 ♮0 fun Y' =>
    alln (fun i => (first && Nat.blt (i +. ♮1) k) || Nat.ble (U *. U *. nth A i +. (U *. nth D i <<. ♮49) +. (nth Y' i +. pN r T tmn k i <<. ♮96)) w) k
def dec (x : ℕ) : ℕ := (x >>. ♮12) <<. (x %. ♮4096)
structure Tab where
  (r T U tmn base : ℕ) (first : Bool) (vl : List ℕ)
/-- base^(r+2) pays the cubes with more than K places. -/
def Tab.tail (t : Tab) (K : ℕ) : Bool := decide (2 ^ 48 ≤ t.base ∧ t.U + t.T ≤ t.base ∨ t.tmn ≤ 2 ^ 16 ∧ t.r + 13 ≤ K ∧ (t.U + 2 ^ 36) * 2 ^ 16 + t.T * t.tmn ≤ t.base * 2 ^ 16 ∧ (t.first = false →
  ((t.U * 2 ^ 16 + t.T * t.tmn) * 2 ^ K + cho K (K / 2) * 2 ^ 64) ^ (t.r + 2) * t.tmn ^ (K - 13 - t.r) ≤ (t.base * 2 ^ 16 * 2 ^ K) ^ (t.r + 2) * (2 ^ 16) ^ (K - 13 - t.r)))
def Tab.ok (t : Tab) : Bool := t.tail t.vl.length && Nat.ble ♮1 t.tmn && Nat.ble t.U ♮281474976710656 && fy t.vl.length fun K => Nat.ble K ♮64 &&
  alln (fun i => fy (i +. ♮1) fun k => fy (dec (nth t.vl i)) fun v => cubeOK t.r t.T t.U t.tmn t.first k v) K
def Tab.w (t : Tab) : ℕ → ℝ := wV t.vl.length (((t.base : ℝ) / 2 ^ 48) ^ (t.r + 2)) ((t.tmn : ℝ) / 2 ^ 16)⁻¹ fun i => dec (nth t.vl i)

theorem ad (a b : ℕ) : a +. b = a + b := (rfl)
theorem mu (a b : ℕ) : a *. b = a * b := (rfl)
theorem di (a b : ℕ) : a /. b = a / b := (rfl)
theorem po (a b : ℕ) : a ^. b = a ^ b := (rfl)
theorem alln_iff {p : ℕ → Bool} {n : ℕ} (h : alln p n = true) : ∀ i < n, p i = true := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : cond (p n) (alln p n) false = true := h
    intro i hi
    cases hp : p n <;> rw [hp] at h
    · cases h
    · exact (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (ih h i) fun e => e ▸ hp
theorem zp_eq (f) (X : List ℕ) : ∀ m x0 c, zp f X m x0 c = c (zl f X m x0) := fun _ _ _ => (rfl)
theorem zl_get (f) (l : List ℕ) : ∀ m x0, (zl f l m x0).length = l.length ∧ ∀ i < l.length, (zl f l m x0).getD i 0 = f (m + i) (l.getD i 0) ((x0 :: l).getD i 0) := by
  induction l with
  | nil => simp [zl]
  | cons x l ih =>
    refine fun m x0 => ⟨congrArg (· + 1) (ih _ _).1, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => exact ((ih (m + 1) x).2 i (by simpa using hi)).trans (by rw [add_assoc, add_comm 1]; rfl)
def Up (k : ℕ) (X : ℕ → ℝ) (l : List ℕ) : Prop := l.length = k ∧ ∀ m ≤ k, X m * 2 ^ 320 ≤ ((0 :: l).getD m 0 : ℕ)
theorem Up.zl {k : ℕ} {X X' : ℕ → ℝ} {l : List ℕ} (h : Up k X l) (f) (h0 : X' 0 ≤ 0)
    (hf : ∀ m < k, ∀ x x0 : ℕ, X (m + 1) * 2 ^ 320 ≤ x → X m * 2 ^ 320 ≤ x0 → X' (m + 1) * 2 ^ 320 ≤ (f (m + 1) x x0 : ℕ)) : Up k X' (zl f l 1 0) := by
  refine ⟨(zl_get f l 1 0).1.trans h.1, fun m hm => ?_⟩
  cases m with
  | zero => simpa using mul_nonpos_of_nonpos_of_nonneg h0 (by positivity : (0 : ℝ) ≤ 2 ^ 320)
  | succ m =>
    rw [List.getD_cons_succ, (zl_get f l 1 0).2 m (h.1 ▸ hm), add_comm 1]
    exact hf m hm _ _ (h.2 (m + 1) hm) (h.2 m (by omega))

attribute [local irreducible] st lin om ln
variable {k T U : ℕ} {td u tm : ℝ} (hT : td = (T : ℝ) / 2 ^ 48) (hU : u = (U : ℝ) / 2 ^ 48)
include hT hU
theorem lin_ge {kk an x a x0 : ℕ} {X A X0 α : ℝ} (hα : α = an * (1 / 2) ^ k) (hx : X ≤ x) (A0 : 0 ≤ A) (ha : A ≤ a) (h0 : 0 ≤ X0) (hx0 : X0 ≤ x0) :
    α * X + (1 - α) * u * A + (1 - α - kk * (1 / 2) ^ k) * td * X0 ≤ lin k T U kk an x a x0 := by
  have e : lin k T U kk an x a x0 = (an * x * 2 ^ 48 + (2 ^ k - an) * U * a + (2 ^ k - an - kk) * T * x0) / 2 ^ (k + 48) + 1 := by
    simp only [lin, shl_eq, shr_eq, Nat.add_eq, Nat.mul_eq, Nat.sub_eq]; rw [show (♮1 : ℕ) * 2 ^ k = 2 ^ k from one_mul _]
  rw [e]
  refine le_trans ?_ (div_succ_ge _ (by positivity))
  have s1 : (2 : ℝ) ^ k - an ≤ ((2 ^ k - an : ℕ) : ℝ) := by rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add
  have s2 : (2 : ℝ) ^ k - an - kk ≤ ((2 ^ k - an - kk : ℕ) : ℝ) := by rw [sub_sub, sub_le_iff_le_add]; exact_mod_cast (by omega)
  generalize 2 ^ k - an - kk = b at *
  generalize 2 ^ k - an = c at *
  push_cast
  rw [le_div_iff₀ (by positivity)]
  calc _ = an * X * 2 ^ 48 + ((2 : ℝ) ^ k - an) * U * A + ((2 : ℝ) ^ k - an - kk) * T * X0 := by rw [hα, hT, hU, pow_add, one_div, inv_pow]; field_simp
    _ ≤ _ := by gcongr; norm_num
theorem st_ge {kk a0 a1 x a x0 : ℕ} {X A X0 α β Y : ℝ} (hα : α = a0 * (1 / 2) ^ k) (hβ : β = a1 * (1 / 2) ^ k) (hx : X ≤ x) (A0 : 0 ≤ A) (ha : A ≤ a) (h0 : 0 ≤ X0) (hx0 : X0 ≤ x0)
    (hY : Y = α * X + (1 - α) * u * A + (1 - α - kk * (1 / 2) ^ k) * td * X0 + (β - α) * max (X - (u * A + td * X0)) 0) : Y ≤ st k T U kk a0 a1 x a x0 := by
  rw [st, fy_eq', fy_eq', mx_eq, Nat.cast_max, hY]
  rcases le_total (X - (u * A + td * X0)) 0 with h | h
  · rw [max_eq_right h, mul_zero, add_zero]; exact (lin_ge hT hU hα hx A0 ha h0 hx0).trans (le_max_left _ _)
  · rw [max_eq_left h]; exact le_trans (le_of_eq (by ring)) ((lin_ge hT hU hβ hx A0 ha h0 hx0).trans (le_max_right _ _))
omit hT hU in
theorem ln_eq {m : ℕ} (hm : m ≤ k) : lo k m = ln k (k.choose (k / 2)) m * (1 / 2) ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [ln, mn_eq, shl_eq, Nat.sub_eq, Nat.add_sub_cancel_left, show (♮1 : ℕ) * 2 ^ j = 2 ^ j from one_mul _, Nat.cast_min, min_mul_of_nonneg _ _ (by positivity), lo]
  congr 1
  · push_cast; rw [pow_add, mul_left_comm, ← mul_pow]; simp
  · rw [one_div, inv_pow, div_eq_mul_inv]
omit hT in
theorem om_ge (h1 : U ≤ 2 ^ 48) {X : ℝ} {x : ℕ} (hx : X ≤ x) : (1 - u) * X ≤ om U x := by
  rw [om, shr_eq]
  refine le_trans ?_ (div_succ_ge ((2 ^ 48 - U) * x) (d := 2 ^ 48) (by positivity))
  have : (U : ℝ) ≤ 2 ^ 48 := by exact_mod_cast h1
  rw [Nat.cast_mul, Nat.cast_sub h1, hU, mul_div_right_comm]
  push_cast
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx (div_nonneg (by linarith) (by positivity)))
omit hT hU in
theorem mxs (a : ℝ) : max a 0 * 2 ^ 320 = max (a * 2 ^ 320) 0 := by rw [max_mul_of_nonneg _ _ (by positivity), zero_mul]
theorem bit_ge {A X : ℕ → ℝ} (hA : ∀ m ≤ k, 0 ≤ A m) (hX : ∀ m ≤ k, 0 ≤ X m) {m x a x0 : ℕ} (hm : m < k) (hx : X (m + 1) * 2 ^ 320 ≤ x) (ha : A (m + 1) * 2 ^ 320 ≤ a)
    (hx0 : X m * 2 ^ 320 ≤ x0) : bitStep k td u A X (m + 1) * 2 ^ 320 ≤ st k T U k 1 (ln k (k.choose (k / 2)) (m + 1)) x a x0 :=
  st_ge hT hU rfl (ln_eq hm) hx (mul_nonneg (hA (m + 1) hm) (by positivity)) ha (mul_nonneg (hX _ hm.le) (by positivity)) hx0 (by
    rw [bitStep, add_mul, mul_assoc _ (max _ _), mxs]; generalize (2 : ℝ) ^ 320 = S; push_cast; ring_nf)
theorem it_ge (htm : 0 < tm) (g : Bool) (e) (n : ℕ) : ∀ i A Z, Up k (bitsA k td tm u i) A → Up k (bits g k td tm u i) Z → it k (k.choose (k / 2)) T U g n A Z e = true →
    ∃ A Z, Up k (bitsA k td tm u (i + n)) A ∧ Up k (bits g k td tm u (i + n)) Z ∧ e A Z = true := by
  have t0 : 0 ≤ td := by rw [hT]; positivity
  have u0 : 0 ≤ u := by rw [hU]; positivity
  induction n with
  | zero => exact fun i A Z hA hZ h => ⟨A, Z, hA, hZ, h⟩
  | succ n ih =>
    intro i A Z hA hZ h
    have nA := bitsA_nonneg (k := k) t0 htm u0 i
    have hA' : Up k (bitsA k td tm u (i + 1)) _ := hA.zl (fA k (k.choose (k / 2)) T U) le_rfl fun m hm x x0 hx hx0 => by
      rw [fA, fy_eq']; exact bit_ge hT hU nA nA hm hx hx hx0
    rw [it, zp_eq] at h
    rw [add_comm n, ← add_assoc]
    cases g
    · exact ih (i + 1) _ _ hA' (hZ.zl (fZ k (k.choose (k / 2)) T U A) le_rfl fun m hm x x0 hx hx0 => by
        rw [fZ, fy_eq']
        exact bit_ge hT hU nA (bitsZ_nonneg t0 htm u0 i) hm hx (by rw [nth_eq]; exact hA.2 _ hm) hx0) h
    · exact ih (i + 1) _ _ hA' hA' h
theorem top_up (h1 : U ≤ 2 ^ 48) {X : ℕ → ℝ} {l : List ℕ} (hX : ∀ m ≤ k, 0 ≤ X m) (h : Up k X l) : Up k (Top k td u X) (zl (fT k (k.choose (k / 2)) T U) l 1 0) :=
  h.zl _ le_rfl fun m hm x x0 hx hx0 => by
  rw [fT, fy_eq', fy_eq']
  exact st_ge (A := 0) (β := if m + 1 < k then lo k (m + 1) else 0) hT hU rfl (by
    by_cases h : m + 1 < k
    · rw [if_pos h, Nat.blt_eq.mpr h]; exact ln_eq hm
    · rw [if_neg h, Bool.eq_false_iff.2 (mt Nat.blt_eq.mp h)]; simp) (om_ge hU h1 hx) le_rfl (by simp) (mul_nonneg (hX _ hm.le) (by positivity)) hx0 (by
    rw [Top, add_mul, mul_assoc _ (max _ _), mxs]; generalize (2 : ℝ) ^ 320 = S; simp only [show ((♮0 : ℕ) : ℝ) = 0 from Nat.cast_zero]; ring_nf)
omit hT in
theorem fin_alg {a d y : ℝ} {A D Y w : ℕ} (ha : a ≤ A) (hd : d ≤ D) (hy : y ≤ Y) (h : U * U * A + U * D * 2 ^ 49 + Y * 2 ^ 96 ≤ w * 2 ^ 96) : u ^ 2 * a + 2 * u * d + y ≤ w := by
  have u0 : 0 ≤ u := by rw [hU]; positivity
  have e : (U : ℝ) = u * 2 ^ 48 := by rw [hU]; field_simp
  have a1 := mul_le_mul_of_nonneg_left ha (mul_nonneg u0 u0)
  have a2 := mul_le_mul_of_nonneg_left hd u0
  have h := (Nat.cast_le (α := ℝ)).2 h
  push_cast at h
  rw [e] at h
  nlinarith
theorem cube_ge {r tmn v : ℕ} {first : Bool} (h1 : U ≤ 2 ^ 48) (h0 : 0 < tmn) (htm : tm = (tmn : ℝ) / 2 ^ 16) (h : cubeOK r T U tmn first k v = true)
    {m : ℕ} (hm : m < k) (hf : first = true → m + 1 = k) : cubeK true r k td tm u (m + 1) ≤ (v : ℝ) * k.factorial / 2 ^ 320 := by
  have t0 : 0 ≤ td := by rw [hT]; positivity
  have u0 : 0 ≤ u := by rw [hU]; positivity
  have tm0 : 0 < tm := by rw [htm]; positivity
  rw [cubeOK, fy_eq', fy_eq', tab_eq, tab_eq, cho_eq, di] at h
  have hA : Up k (bitsA k td tm u 0) ((List.range k).map fun i => (♮65536 ^. (i +. ♮1) <<. ♮320) /. tmn ^. (i +. ♮1) +. ♮1 +. ♮3 ^. (♮120 +. i)) := ⟨by simp, fun m hm => by
    cases m with
    | zero => simp [bitsA]
    | succ m =>
      rw [List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm, Option.map_some, Option.getD_some, shl_eq, ad _ (_ ^. _), ad _ ♮1, di, po, po, Nat.cast_add _ (_ ^. _)]
      refine le_add_of_le_of_nonneg (le_trans (le_of_eq ?_) (div_succ_ge (65536 ^ (m + 1) * 2 ^ 320) (d := tmn ^ (m + 1)) (by positivity))) (Nat.cast_nonneg _)
      rw [show bitsA k td tm u 0 (m + 1) = tm⁻¹ ^ (m + 1) by simp [bitsA], htm, Nat.cast_mul, Nat.cast_pow 2, Nat.cast_ofNat, inv_div, div_pow]; generalize (2 : ℝ) ^ 320 = S; push_cast; ring⟩
  obtain ⟨A, Z, hA, hZ, h⟩ := it_ge hT hU tm0 (Nat.ble 5 k) _ r 0 _ _ hA (by
    cases Nat.ble 5 k
    · exact ⟨by simp, fun m _ => by simp [bits, bitsZ]⟩
    · exact hA) h
  rw [zero_add] at hA hZ
  rw [zp_eq, zp_eq, zp_eq] at h
  have nA := bitsA_nonneg (k := k) t0 tm0 u0 r
  have nY : ∀ m ≤ k, 0 ≤ inner (Nat.ble 5 k) r k td tm u m := fun m hm => le_min (bits_nonneg _ t0 tm0 u0 r m hm) (nA m hm)
  have hY := (top_up hT hU h1 (Top_nonneg t0 nY) (top_up hT hU h1 nY ⟨hZ.1, fun m hm =>
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hZ.2 m hm)⟩)).2 _ hm
  have hD := (hA.zl (X' := Dop k td u (bitsA k td tm u r)) (fD k (k.choose (k / 2)) T U) (sub_nonpos.2 (mul_nonneg u0 (nA 0 k.zero_le))) fun m hm x x0 hx hx0 => by
    rw [fD, fy_eq', fy_eq']
    exact st_ge (A := 0) hT hU rfl (ln_eq hm) (om_ge hU h1 hx) le_rfl (by simp) (mul_nonneg (nA _ hm.le) (by positivity)) hx0 (by
      rw [Dop, bitStep, sub_mul, add_mul, mul_assoc _ (max _ _), mxs]; generalize (2 : ℝ) ^ 320 = S; simp only [show ((♮1 : ℕ) : ℝ) = 1 from Nat.cast_one]; ring_nf)).2 _ hm
  have hA := hA.2 _ hm
  have h := alln_iff h m hm
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nth_eq, shl_eq, fac_eq, ad, mu] at h
  have hP : (if k = 4 ∧ true = true then para r td tm (m + 1) else 0) * 2 ^ 320 ≤ pN r T tmn k m := by
    unfold pN
    by_cases e : k = 4
    · rw [if_pos e, if_pos ⟨e, rfl⟩]
      refine le_trans (le_of_eq ?_) (div_succ_ge _ (by positivity))
      rw [para, hT, htm, Nat.add_sub_cancel, show 4 - (m + 1) = 3 - m by omega, Nat.cast_mul _ (2 ^ 320), Nat.cast_pow 2 320, Nat.cast_ofNat]
      generalize (2 : ℝ) ^ 320 = S
      simp only [div_pow]; push_cast; field_simp; ring
    · simp [e]
  have h := fin_alg hU hA hD ((add_le_add hY hP).trans_eq (Nat.cast_add _ _).symm) (h.resolve_left fun h => absurd (hf h.1) h.2.ne)
  rw [cubeK, show decide (4 < k ∨ k = 4 ∧ true = false) = Nat.ble 5 k by rw [Bool.eq_iff_iff]; simp; omega, cubeW, le_div_iff₀ (by positivity)]
  generalize (2 : ℝ) ^ 320 = S at *
  push_cast at h
  linarith
omit hT hU in
theorem Tab.weigh {t : Tab} (h : t.ok = true) : 0 < t.tmn ∧ t.U ≤ 2 ^ 48 ∧ WeighH true t.r (t.T / 2 ^ 48) (t.tmn / 2 ^ 16) (t.U / 2 ^ 48) t.first t.w := by
  simp only [Tab.ok, fy_eq', Bool.and_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨ht, h0⟩, h1⟩, hK, h⟩ := h
  refine ⟨h0, h1, rfl, wV_nonneg _ (by positivity) (by positivity), fun k hk => ?_⟩
  rw [Tab.w, wV, if_neg (by omega)]
  split_ifs with hkK
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
    refine Or.inr (Or.inl ⟨hkK.trans hK, fun m h2 h3 h4 => ?_⟩)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h2
    exact cube_ge rfl rfl h1 h0 rfl (alln_iff h k hkK) h3 h4
  have m0 : (0 : ℝ) < t.tmn := by exact_mod_cast h0
  rw [Tab.tail, decide_eq_true_eq, cho_eq] at ht
  generalize t.vl.length = K at *
  rcases ht with ⟨a1, a2⟩ | ⟨a0, a1, a2, a3⟩
  · refine Or.inl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (max_le ?_ ?_) _) (by positivity))
    · rw [one_le_div (by positivity)]; exact_mod_cast a1
    · rw [← add_div]; gcongr; exact_mod_cast a2
  refine Or.inr (Or.inr ⟨K, hK, by omega, fun m hm hf => ?_⟩)
  have i1 : 1 ≤ ((t.tmn : ℝ) / 2 ^ 16)⁻¹ := by rw [inv_div, one_le_div m0]; exact_mod_cast a0
  have l0 := lo_nonneg K (m - (t.r + 2))
  rw [mul_comm]
  by_cases e : t.r + 14 ≤ m
  · refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ _) (pow_le_pow_right₀ i1 hm) (by positivity) (by positivity)
    have b1 : lo K (m - (t.r + 2)) ≤ (1 / 2) ^ 12 := (lo_anti K (show 12 ≤ _ by omega)).trans (min_le_left _ _)
    have b2 := (Nat.cast_le (α := ℝ)).2 a2
    push_cast at b2
    linarith
  · have b2 := (Nat.cast_le (α := ℝ)).2 (a3 (Bool.eq_false_iff.2 fun h => by have := hf h; omega))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ i1 (show K - 13 - t.r + m ≤ k by omega)) (by positivity))
    rw [pow_add _ _ m, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (add_le_add le_rfl (min_le_right _ _))) _).trans ?_) (by positivity)
    rw [inv_div, div_pow _ (t.tmn : ℝ), ← mul_div_assoc (_ ^ _), le_div_iff₀ (by positivity)]
    refine le_of_mul_le_mul_left ?_ (pow_pos (show (0 : ℝ) < 2 ^ 64 * 2 ^ K by positivity) (t.r + 2))
    rw [← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow]
    push_cast at b2
    convert b2 using 3
    all_goals first | (field_simp; ring) | norm_num
end
end KL.Dist
