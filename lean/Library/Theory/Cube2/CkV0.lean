-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/-
Theory/Cube2/CkV0.lean: the tools of the quick certificate checker: forced numerals, tables, and upper bounds as one number (exponent and 64 bits), written with bare recursors for the kernel.
-/
import Theory.Cube2.CkBox

set_option autoImplicit false

namespace Cube2.Ck.V
open Finset HZ Cube Cube.Ck Cube2 Cube2.Ck

noncomputable section

scoped infixl:65 " +. " => Nat.add
scoped infixl:65 " -. " => Nat.sub
scoped infixl:70 " *. " => Nat.mul
scoped infixl:70 " /. " => Nat.div
scoped infixl:70 " %. " => Nat.mod
scoped infixl:75 " ^. " => Nat.pow
scoped infixl:60 " >>. " => Nat.shiftRight
scoped infixl:60 " <<. " => Nat.shiftLeft
scoped macro:max "♮" n:num : term => `(nat_lit $n)

/-- The kernel evaluates x once, then goes on with a literal. -/
def fy {α : Type} (x : ℕ) (k : ℕ → α) : α := Nat.rec (motive := fun _ => α) (k ♮0) (fun n _ => k n) (x +. ♮1)

theorem fy_eq {α : Type} (x : ℕ) (k : ℕ → α) : fy x k = k x := rfl

/-- The same, not marked as a definitional step: simp rewrites with it, and the kernel has nothing to unfold. -/
theorem fy_eq' {α : Type} (x : ℕ) (k : ℕ → α) : fy x k = k x := (rfl)

/-- The list f 0, .., f (n - 1), each entry evaluated. -/
def tab {α : Type} (f : ℕ → ℕ) (n : ℕ) (k : List ℕ → α) : α :=
  Nat.rec (motive := fun _ => List ℕ → α) k (fun i ih acc => fy (f i) fun x => ih (x :: acc)) n []

theorem tab_eq {α : Type} (f : ℕ → ℕ) (n : ℕ) (k : List ℕ → α) : tab f n k = k ((List.range n).map f) := by
  have h : ∀ (n : ℕ) (acc : List ℕ), Nat.rec (motive := fun _ => List ℕ → α) k (fun i ih acc => fy (f i) fun x => ih (x :: acc)) n acc =
      k ((List.range n).map f ++ acc) := by
    intro n
    induction n with
    | zero => intro acc; rfl
    | succ n ih =>
      intro acc
      refine (ih (f n :: acc)).trans ?_
      rw [List.range_succ, List.map_append]
      simp
  unfold tab
  rw [h, List.append_nil]

def mx (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def mn (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

theorem mx_eq (a b : ℕ) : mx a b = max a b := by
  unfold mx
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun h' => by rw [Nat.ble_eq_true_of_le h'] at h; cases h
    simp only [cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [cond_true]
    omega

theorem mn_eq (a b : ℕ) : mn a b = min a b := by
  exact nmin_eq a b

def fac (k : ℕ) : ℕ := Nat.rec ♮1 (fun j ih => ih *. (j +. ♮1)) k

theorem fac_eq (k : ℕ) : fac k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show fac k * (k + 1) = _
    rw [ih, Nat.factorial_succ, mul_comm]

def cho (n k : ℕ) : ℕ := Nat.rec ♮1 (fun j ih => ih *. (n -. j) /. (j +. ♮1)) k

theorem cho_eq (n k : ℕ) : cho n k = n.choose k := by
  induction k with
  | zero => exact (Nat.choose_zero_right n).symm
  | succ k ih =>
    show cho n k * (n - k) / (k + 1) = _
    rw [ih, choose_next]

def nth (l : List ℕ) : ℕ → ℕ := List.rec (fun _ => ♮0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l

theorem nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

/-- Σ l_i (Z / 2^40)^(i + 1), rounded up. -/
def hor (Z : ℕ) (l : List ℕ) : ℕ := List.rec ♮0 (fun b _ ih => ((b +. ih) *. Z >>. ♮40) +. ♮1) l

theorem div_succ_ge (n : ℕ) {d : ℕ} (hd : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  have h : n ≤ (n / d + 1) * d := by
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ n hd).le
  exact_mod_cast h

theorem hor_ge (Z n : ℕ) (f : ℕ → ℕ) :
    ∑ i ∈ range n, (f i : ℝ) * ((Z : ℝ) / 2 ^ 40) ^ (i + 1) ≤ (hor Z ((List.range n).map f) : ℝ) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, sum_range_succ']
    have h1 := ih (f ∘ Nat.succ)
    obtain ⟨H, hH⟩ : ∃ H, H = hor Z ((List.range n).map (f ∘ Nat.succ)) := ⟨_, rfl⟩
    have e : hor Z (f 0 :: (List.range n).map (f ∘ Nat.succ)) = Nat.shiftRight ((f 0 + H) * Z) 40 + 1 := by rw [hH]; rfl
    rw [← hH] at h1
    rw [e, shr_eq]
    have h2 := div_succ_ge ((f 0 + H) * Z) (d := 2 ^ 40) (by positivity)
    refine le_trans ?_ h2
    have hz : (0 : ℝ) ≤ (Z : ℝ) / 2 ^ 40 := by positivity
    have e2 : ((((f 0 + H) * Z : ℕ) : ℝ)) / ((2 ^ 40 : ℕ) : ℝ) = (f 0 + H) * ((Z : ℝ) / 2 ^ 40) := by
      rw [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, mul_div_assoc]
    rw [e2]
    generalize (Z : ℝ) / 2 ^ 40 = z at *
    have e3 : ∑ i ∈ range n, (f (i + 1) : ℝ) * z ^ (i + 1 + 1) = (∑ i ∈ range n, ((f ∘ Nat.succ) i : ℝ) * z ^ (i + 1)) * z := by
      rw [sum_mul]
      refine sum_congr rfl fun i _ => ?_
      simp only [Function.comp, Nat.succ_eq_add_one]
      ring
    rw [e3]
    have h3 := mul_le_mul_of_nonneg_right h1 hz
    simp only [zero_add, pow_one]
    linarith

/-! ## Upper bounds as one number -/

/-- The bias of the exponent. -/
def BB : ℕ := ♮4294967296

/-- d stands for (2^64 + d mod 2^64) 2^(d / 2^64 - BB). -/
def val (d : ℕ) : ℝ := ((2 ^ 64 + d % 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ (((d / 2 ^ 64 : ℕ) : ℤ) - (BB : ℤ))

theorem val_pos (d : ℕ) : 0 < val d := by
  unfold val
  positivity

theorem val_ge (e f : ℕ) : ((2 ^ 64 + f : ℕ) : ℝ) * (2 : ℝ) ^ ((e : ℤ) - BB) ≤ val (e * 2 ^ 64 + f) := by
  unfold val
  have e1 : (e * 2 ^ 64 + f) % 2 ^ 64 = f % 2 ^ 64 := by omega
  have e2 : (e * 2 ^ 64 + f) / 2 ^ 64 = f / 2 ^ 64 + e := by omega
  rw [e1, e2]
  have h : 2 ^ 64 + f ≤ (2 ^ 64 + f % 2 ^ 64) * 2 ^ (f / 2 ^ 64) := by
    have h1 : f / 2 ^ 64 + 1 ≤ 2 ^ (f / 2 ^ 64) := Nat.lt_two_pow_self
    refine le_trans ?_ (Nat.mul_le_mul_left _ h1)
    have h2 := Nat.div_add_mod f (2 ^ 64)
    generalize f / 2 ^ 64 = j at *
    generalize f % 2 ^ 64 = r at *
    generalize 2 ^ 64 = P at *
    rw [← h2]
    nlinarith [Nat.zero_le (r * j)]
  rw [Nat.cast_add (f / 2 ^ 64) e, add_sub_assoc, zpow_add₀ two_ne_zero, zpow_natCast, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans (Nat.cast_le.2 h) (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_pow 2 (f / 2 ^ 64), Nat.cast_ofNat]

theorem val_mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b := by
  have h1 := val_ge (a / 2 ^ 64) (a % 2 ^ 64 + (b - a))
  have e : a / 2 ^ 64 * 2 ^ 64 + (a % 2 ^ 64 + (b - a)) = b := by omega
  rw [e] at h1
  refine le_trans ?_ h1
  unfold val
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact Nat.cast_le.2 (by omega)

def man (d : ℕ) : ℕ := ♮18446744073709551616 +. d %. ♮18446744073709551616

theorem val_man (d : ℕ) : val d = (man d : ℝ) * (2 : ℝ) ^ (((Nat.shiftRight d 64 : ℕ) : ℤ) - BB) := by
  have e : man d = 2 ^ 64 + d % 2 ^ 64 := by
    show 18446744073709551616 + d % 18446744073709551616 = _
    norm_num
  rw [e, shr_eq, val]

/-- At least n 2^(e - s - BB), whatever s is. -/
def mk (n s e : ℕ) : ℕ := (e <<. ♮64) +. ((n >>. s) -. ♮18446744073709551615)

theorem mk_ge (n s e : ℕ) : (n : ℝ) * (2 : ℝ) ^ ((e : ℤ) - s - BB) ≤ val (mk n s e) := by
  have e1 : mk n s e = e * 2 ^ 64 + (n / 2 ^ s - 18446744073709551615) := by
    show Nat.shiftLeft e 64 + (Nat.shiftRight n s - 18446744073709551615) = _
    rw [shl_eq, shr_eq]
  rw [e1]
  refine le_trans ?_ (val_ge _ _)
  have h1 := div_succ_ge n (d := 2 ^ s) (by positivity)
  have h2 : ((n / 2 ^ s + 1 : ℕ) : ℝ) ≤ ((2 ^ 64 + (n / 2 ^ s - 18446744073709551615) : ℕ) : ℝ) := by
    refine Nat.cast_le.2 ?_
    generalize n / 2 ^ s = q
    omega
  have e2 : (n : ℝ) * (2 : ℝ) ^ ((e : ℤ) - s - BB) = (n : ℝ) / ((2 ^ s : ℕ) : ℝ) * (2 : ℝ) ^ ((e : ℤ) - BB) := by
    rw [show (e : ℤ) - s - BB = (e - BB) - s by ring, zpow_sub₀ two_ne_zero ((e : ℤ) - BB), zpow_natCast, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [e2]
  exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)

theorem mk_ge' (n s e : ℕ) {t : ℤ} (ht : t ≤ (e : ℤ) - s - BB) : (n : ℝ) * (2 : ℝ) ^ t ≤ val (mk n s e) :=
  (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ one_le_two ht) (Nat.cast_nonneg n)).trans (mk_ge n s e)

/-- The place of the top bit of x, searched from acc on by the steps l. Nothing is proved of it: it only decides how much is rounded. -/
def lg (l : List ℕ) (x : ℕ) : ℕ → ℕ :=
  List.rec (fun acc => acc) (fun s _ ih acc => fy (acc +. s) fun t => cond (Nat.beq (x >>. t) ♮0) (ih acc) (ih t)) l

def L11 : List ℕ := [♮1024, ♮512, ♮256, ♮128, ♮64, ♮32, ♮16, ♮8, ♮4, ♮2, ♮1]

/-- At least n / 2^k; sharp for n below 2^4095. -/
def nrm (n k : ℕ) : ℕ := fy (lg (♮2048 :: L11) n ♮0) fun s => mk (n <<. ♮64) s (BB +. s -. (k +. ♮64))

theorem nrm_ge (n k : ℕ) : (n : ℝ) / 2 ^ k ≤ val (nrm n k) := by
  unfold nrm
  rw [fy_eq]
  generalize lg _ n _ = s
  refine le_trans (le_of_eq ?_) (mk_ge' (Nat.shiftLeft n 64) s (BB + s - (k + 64)) (t := -((k + 64 : ℕ) : ℤ)) (by omega))
  rw [shl_eq, zpow_neg, zpow_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp

theorem nrm_zero (n : ℕ) : (n : ℝ) ≤ val (nrm n ♮0) :=
  le_trans (le_of_eq (show (n : ℝ) = n / 2 ^ (0 : ℕ) by rw [pow_zero, div_one])) (nrm_ge n ♮0)

/-- At least n / d; sharp for n / d from 2^(64 - k) to 2^(4095 - k). -/
def upk (n d k : ℕ) : ℕ := fy ((n <<. k) /. d +. ♮1) fun q => nrm q k

theorem upk_ge (n k : ℕ) {d : ℕ} (hd : 0 < d) : (n : ℝ) / d ≤ val (upk n d k) := by
  unfold upk
  rw [fy_eq]
  refine le_trans ?_ (nrm_ge _ k)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (div_succ_ge (Nat.shiftLeft n k) hd)
  rw [shl_eq]
  push_cast
  ring

def mul (a b : ℕ) : ℕ :=
  fy a fun a => fy b fun b => fy (man a *. man b) fun m => fy (♮64 +. (m >>. ♮129)) fun s => mk m s ((a >>. ♮64) +. (b >>. ♮64) +. s -. BB)

theorem mul_le {x y : ℝ} {a b : ℕ} (hy0 : 0 ≤ y) (hx : x ≤ val a) (hy : y ≤ val b) : x * y ≤ val (mul a b) := by
  refine (mul_le_mul hx hy hy0 (val_pos a).le).trans ?_
  unfold mul
  simp only [fy_eq']
  generalize Nat.add _ (Nat.shiftRight (Nat.mul (man a) (man b)) _) = s
  rw [val_man a, val_man b]
  refine le_trans (le_of_eq ?_) (mk_ge' (man a * man b) s (Nat.shiftRight a 64 + Nat.shiftRight b 64 + s - BB)
    (t := (((Nat.shiftRight a 64 : ℕ) : ℤ) - BB) + (((Nat.shiftRight b 64 : ℕ) : ℤ) - BB)) (by omega))
  rw [zpow_add₀ two_ne_zero, Nat.cast_mul]
  ring

/-- a^n by one power; sharp for n below 2048. -/
def pw1 (a n : ℕ) : ℕ :=
  fy (man a ^. n <<. ♮64) fun m => fy (lg L11 m (♮64 *. n +. ♮64) -. ♮64) fun s => mk m s (n *. (a >>. ♮64) +. s +. BB -. (n *. BB +. ♮64))

theorem pw1_ge (a n : ℕ) : val a ^ n ≤ val (pw1 a n) := by
  unfold pw1
  simp only [fy_eq']
  generalize Nat.sub (lg _ _ _) _ = s
  rw [val_man a]
  refine le_trans (le_of_eq ?_) (mk_ge' (Nat.shiftLeft (man a ^ n) 64) s (n * Nat.shiftRight a 64 + s + BB - (n * BB + 64))
    (t := (((Nat.shiftRight a 64 : ℕ) : ℤ) - BB) * n - ((64 : ℕ) : ℤ)) ?_)
  · rw [zpow_sub₀ two_ne_zero (_ * _), zpow_mul, zpow_natCast, zpow_natCast, shl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
    generalize ((2 : ℝ) ^ (((Nat.shiftRight a 64 : ℕ) : ℤ) - BB)) ^ n = w
    field_simp
  · have e : (((Nat.shiftRight a 64 : ℕ) : ℤ) - BB) * n = ((n * Nat.shiftRight a 64 : ℕ) : ℤ) - ((n * BB : ℕ) : ℤ) := by
      push_cast
      ring
    rw [e]
    generalize n * Nat.shiftRight a 64 = u
    generalize n * BB = v
    omega

/-- a^n by the digits of n at base 1024; sharp for n below 2^31. -/
def pw (a n : ℕ) : ℕ :=
  fy a fun a => cond (Nat.ble n ♮1024) (pw1 a n) (fy (pw1 a ♮1024) fun a1 => fy (n >>. ♮10) fun n1 => fy (n %. ♮1024) fun n0 =>
    mul (pw1 a n0) (cond (Nat.ble n1 ♮1024) (pw1 a1 n1)
      (fy (pw1 a1 ♮1024) fun a2 => fy (n1 >>. ♮10) fun n2 => fy (n1 %. ♮1024) fun n1' => mul (pw1 a1 n1') (pw1 a2 n2))))

theorem pw_le {x : ℝ} (hx : 0 ≤ x) {a : ℕ} (ha : x ≤ val a) (n : ℕ) : x ^ n ≤ val (pw a n) := by
  have h1 : ∀ {y : ℝ} {b : ℕ}, 0 ≤ y → y ≤ val b → ∀ k, y ^ k ≤ val (pw1 b k) := fun hy hb k =>
    (pow_le_pow_left₀ hy hb k).trans (pw1_ge _ k)
  have hs : ∀ (y : ℝ) (k : ℕ), y ^ k = y ^ (k %. ♮1024) * (y ^ ♮1024) ^ (k >>. ♮10) := fun y k => by
    rw [shr_eq, ← pow_mul, ← pow_add]
    have : k = k % 1024 + 1024 * (k / 2 ^ 10) := by omega
    exact congrArg (y ^ ·) this
  unfold pw
  simp only [fy_eq']
  generalize (♮1024 : ℕ) = c at hs ⊢
  cases Nat.ble n c
  · rw [cond_false, hs x n]
    have hx1 : 0 ≤ x ^ c := pow_nonneg hx _
    have ha1 := h1 hx ha c
    generalize x ^ c = x1 at hx1 ha1 ⊢
    refine mul_le (pow_nonneg hx1 _) (h1 hx ha _) ?_
    cases Nat.ble (Nat.shiftRight n _) c
    · rw [cond_false, hs x1]
      have hx2 : 0 ≤ x1 ^ c := pow_nonneg hx1 _
      exact mul_le (pow_nonneg hx2 _) (h1 hx1 ha1 _) (h1 hx2 (h1 hx1 ha1 c) _)
    · rw [cond_true]
      exact h1 hx1 ha1 _
  · rw [cond_true]
    exact h1 hx ha n

def big (a b : ℕ) : ℕ := fy a fun a => fy b fun b => mx a b

theorem le_big_left (a b : ℕ) : val a ≤ val (big a b) := by
  refine val_mono ?_
  show a ≤ mx a b
  rw [mx_eq]
  exact le_max_left _ _

theorem le_big_right (a b : ℕ) : val b ≤ val (big a b) := by
  refine val_mono ?_
  show b ≤ mx a b
  rw [mx_eq]
  exact le_max_right _ _

/-- val d ≤ um / 2^UE. -/
def leN (d um UE : ℕ) : Bool :=
  fy d fun d => fy ((d >>. ♮64) +. UE) fun e => Nat.ble e (BB +. ♮1000) && Nat.ble ((man d <<. (e -. BB) >>. (BB -. e)) +. ♮1) um

theorem leN_sound {d um UE : ℕ} (h : leN d um UE = true) : val d ≤ (um : ℝ) / 2 ^ UE := by
  unfold leN at h
  simp only [fy_eq', Bool.and_eq_true] at h
  have h2 : Nat.shiftRight (Nat.shiftLeft (man d) (Nat.shiftRight d 64 + UE - BB)) (BB - (Nat.shiftRight d 64 + UE)) + 1 ≤ um :=
    Nat.le_of_ble_eq_true h.2
  rw [val_man]
  generalize Nat.shiftRight d 64 = e at h2 ⊢
  rw [shr_eq, shl_eq] at h2
  have h3 := div_succ_ge (man d * 2 ^ (e + UE - BB)) (d := 2 ^ (BB - (e + UE))) (Nat.two_pow_pos _)
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) (h3.trans (Nat.cast_le.2 h2))
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_natCast,
    ← zpow_add₀ two_ne_zero, ← zpow_sub₀ two_ne_zero]
  have e1 : (e : ℤ) - BB + UE = ((e + UE - BB : ℕ) : ℤ) - ((BB - (e + UE) : ℕ) : ℤ) := by omega
  rw [e1]

/-! ## Binomials -/

/-- (k / n)^k ((n - k) / n)^(n - k) from above. -/
def ent (n k : ℕ) : ℕ := fy (n -. k) fun m => mul (pw (upk k n ♮128) k) (pw (upk m n ♮128) m)

/-- At least 1 / C(n, k). -/
def inv (n k : ℕ) : ℕ := cond (Nat.ble k ♮64) (upk ♮1 (cho n k) ♮2000) (mul (nrm (n +. ♮1) ♮0) (ent n k))

theorem inv_ge {n k : ℕ} (hk : k ≤ n) : 1 / (n.choose k : ℝ) ≤ val (inv n k) := by
  have hC : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  unfold inv
  cases hb : Nat.ble k _
  · rw [cond_false]
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        cases hb
      · exact h
    have hn0 : 0 < n := by omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    unfold ent
    rw [fy_eq]
    obtain ⟨m, hm⟩ : ∃ m, m = n - k := ⟨_, rfl⟩
    have em : Nat.sub n k = m := hm.symm
    have en : Nat.add n ♮1 = n + 1 := rfl
    rw [em, en]
    have hk1 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
    have hm1 : (0 : ℝ) ≤ (m : ℝ) / n := by positivity
    have hx := pw_le hk1 (upk_ge k ♮128 hn0) k
    have hy := pw_le hm1 (upk_ge m ♮128 hn0) m
    have hxy := mul_le (pow_nonneg hm1 m) hx hy
    have hall := mul_le (mul_nonneg (pow_nonneg hk1 k) (pow_nonneg hm1 m)) (nrm_zero (n + 1)) hxy
    refine le_trans ?_ hall
    have he := entropy_nat hk
    rw [← hm] at he
    have he' : (n : ℝ) ^ n ≤ ((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * (k : ℝ) ^ k * (m : ℝ) ^ m) := by exact_mod_cast he
    have e : (n : ℝ) ^ k * (n : ℝ) ^ m = (n : ℝ) ^ n := by rw [← pow_add, hm, Nat.add_sub_cancel' hk]
    have hnn : (0 : ℝ) < (n : ℝ) ^ n := by positivity
    rw [div_le_iff₀ hC, div_pow, div_pow, div_mul_div_comm, e]
    rw [show ((n + 1 : ℕ) : ℝ) * ((k : ℝ) ^ k * (m : ℝ) ^ m / (n : ℝ) ^ n) * (n.choose k : ℝ) =
      (((n + 1 : ℕ) : ℝ) * ((n.choose k : ℝ) * (k : ℝ) ^ k * (m : ℝ) ^ m)) / (n : ℝ) ^ n by ring]
    rw [le_div_iff₀ hnn, one_mul]
    exact he'
  · rw [cond_true, cho_eq]
    refine le_trans (le_of_eq ?_) (upk_ge ♮1 ♮2000 (Nat.choose_pos hk))
    exact congrArg (· / (n.choose k : ℝ)) Nat.cast_one.symm

end

end Cube2.Ck.V
