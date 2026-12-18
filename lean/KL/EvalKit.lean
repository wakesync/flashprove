-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
/- KL/EvalKit.lean: tensors for eval, and the stored forms in which they run. -/
import Mathlib

namespace KL.Eval
open Finset
variable {α β : Type}

/-! **Vectors.** A _vector_ $x$ over a set has a length $n$ and an entry $x_i$ for each $i \in \mathbb{N}$, also for $i \ge n$. The vector $0$ has length $0$ and entries $0$. A _matrix_ is a vector of vectors, and a _cube_ is a vector of matrices. -/
structure Vec (α : Type) where
  size : ℕ
  get : ℕ → α
instance : CoeFun (Vec α) fun _ => ℕ → α := ⟨Vec.get⟩  -- x i is x.get i
instance [Zero α] : Zero (Vec α) := ⟨⟨0, fun _ => 0⟩⟩
abbrev Mat (α : Type) := Vec (Vec α)
abbrev Cube (α : Type) := Vec (Vec (Vec α))

/-! **The vector of a function.** The vector of length $n$ with entries $f(i)$ has three names, which differ only in how they are compiled. -/
def vec (n : ℕ) (f : ℕ → α) : Vec α := ⟨n, f⟩
def rows (n : ℕ) (f : ℕ → α) : Vec α := ⟨n, f⟩
def lazy (n : ℕ) (f : ℕ → α) : Vec α := ⟨n, f⟩

/-! **Recurrences.** A first value and maps $s_0, s_1, \dots$ define the sequence with $x_0$ the first value and $x_{i+1} = s_i(x_i)$. Its _scan_ is the vector of length $n$ with these entries. -/
def walk (first : α) (step : ℕ → α → α) : ℕ → α
  | 0 => first
  | i + 1 => step i (walk first step i)
def scan (n : ℕ) (first : α) (step : ℕ → α → α) : Vec α :=
  ⟨n, walk first step⟩

/-! **Sums and inner products.** These are the sum $\sum_{i < n} f(i)$ in a commutative monoid, and the inner product $\sum_{i < n} x_i w_i$ over $\mathbb{Z}$ and over $\mathbb{Q}$. -/
def total [AddCommMonoid α] (n : ℕ) (f : ℕ → α) : α := ∑ i ∈ range n, f i
def dot (n : ℕ) (x w : ℕ → ℤ) : ℤ := ∑ i ∈ range n, x i * w i
def dotQ (n : ℕ) (x w : ℕ → ℚ) : ℚ := ∑ i ∈ range n, x i * w i

/-! **Stored forms: rows takes a thread for each part, and lazy computes what is read.** -/
@[simp] theorem vec_get (n) (f : ℕ → α) : (vec n f).get = f := rfl
@[simp] theorem vec_size (n) (f : ℕ → α) : (vec n f).size = n := rfl
@[simp] theorem rows_get (n) (f : ℕ → α) : (rows n f).get = f := rfl
@[simp] theorem rows_size (n) (f : ℕ → α) : (rows n f).size = n := rfl
@[simp] theorem lazy_get (n) (f : ℕ → α) : (lazy n f).get = f := rfl
@[simp] theorem scan_zero (n) (x : α) (s) : scan n x s 0 = x := rfl
@[simp] theorem scan_succ (n) (x : α) (s i) : scan n x s (i + 1) = s i (scan n x s i) := rfl
@[simp] theorem zero_get [Zero α] (i) : (0 : Vec α) i = 0 := rfl

@[noinline] def held (n : ℕ) (a : Array α) (f : ℕ → α) : Vec α := ⟨n, fun i => if h : i < a.size then a[i] else f i⟩
theorem held_eq {n} {a : Array α} {f} (h : ∀ i (h : i < a.size), a[i] = f i) : held n a f = ⟨n, f⟩ := by
  unfold held; congr 1; funext i; split; exacts [h .., rfl]
def vecStored (n : ℕ) (f : ℕ → α) : Vec α := held n (Array.ofFn (n := n) fun i => f i) f
@[csimp] theorem vec_stored : @vec = @vecStored := by funext α n f; exact (held_eq (by simp)).symm
def rowsStored (n : ℕ) (f : ℕ → α) : Vec α := let step := n / 256 + 1
  let parts := Array.ofFn (n := (n + step - 1) / step) fun p => Task.spawn fun _ => vec (min step (n - step * p)) fun j => f (step * p + j)
  let parts := parts.map Task.get
  vec n fun i => if h : i / step < parts.size then parts[i / step] (i % step) else f i
@[csimp] theorem rows_stored : @rows = @rowsStored := by
  funext α n f; unfold rows rowsStored vec; dsimp only; congr 1; funext i; split; swap; · rfl
  simp [Task.spawn, Nat.div_add_mod]
def lateStored (n : ℕ) (f : ℕ → α) : Vec α := let a := vec n fun i => Thunk.mk fun _ => f i; ⟨n, fun i => (a i).get⟩
@[csimp] theorem lazy_stored : @lazy = @lateStored := rfl
def scanFrom (step : ℕ → α → α) : ℕ → α → Array α → Array α | 0, _, a => a | k + 1, x, a => let i := a.size; scanFrom step k (if k = 0 then x else step i x) (a.push x)
theorem scanFrom_ok (first : α) (step) (k) (x) (a : Array α) (h : ∀ i (h : i < a.size), a[i] = walk first step i) (e : k ≠ 0 → x = walk first step a.size) :
    ∀ i (h : i < (scanFrom step k x a).size), (scanFrom step k x a)[i] = walk first step i := by
  induction k generalizing x a with
  | zero => exact h
  | succ k ih =>
    refine ih _ _ (fun i hi => ?_) fun z => by simp [z, walk, e]
    rw [Array.getElem_push]; split; · exact h ..
    obtain rfl : i = a.size := by simp at hi; omega
    exact e (by simp)
def scanStored (n : ℕ) (first : α) (step : ℕ → α → α) : Vec α := held n (scanFrom step n first (.mkEmpty n)) (walk first step)
@[csimp] theorem scan_stored : @scan = @scanStored := by funext α n x s; exact (held_eq (scanFrom_ok x s n x (.mkEmpty n) (by simp) fun _ => rfl)).symm
@[specialize] def totalFrom [AddCommMonoid α] (f : ℕ → α) : ℕ → α → α | 0, s => s | n + 1, s => totalFrom f n (s + f n)
theorem totalFrom_eq [AddCommMonoid α] (f : ℕ → α) (n s) : totalFrom f n s = s + ∑ i ∈ range n, f i := by
  induction n generalizing s with | zero => simp [totalFrom] | succ n ih => rw [totalFrom, ih, sum_range_succ]; abel
@[inline] def totalStored [AddCommMonoid α] (n : ℕ) (f : ℕ → α) : α := totalFrom f n 0
@[csimp] theorem total_stored : @total = @totalStored := by funext α _ n f; simp [total, totalStored, totalFrom_eq]
/-- Small products are added in a word. -/
def dotFrom (x w : ℕ → ℤ) : ℕ → Int64 → ℤ → ℤ
  | 0, s, z => s.toInt + z
  | n + 1, s, z => let a := x n; let b := w n
    if (-1073741824 ≤ a ∧ a ≤ 1073741824) ∧ -1073741824 ≤ b ∧ b ≤ 1073741824 then
      if -0x4000000000000000 ≤ s ∧ s ≤ 0x4000000000000000 then dotFrom x w n (s + Int64.ofInt a * Int64.ofInt b) z else dotFrom x w n 0 (z + s.toInt + a * b)
    else dotFrom x w n s (z + a * b)
theorem dotFrom_eq (x w n s z) : dotFrom x w n s z = s.toInt + z + ∑ i ∈ range n, x i * w i := by
  induction n generalizing s z with
  | zero => simp [dotFrom]
  | succ n ih =>
    rw [dotFrom, sum_range_succ]; generalize x n = a, w n = b; split_ifs with h k <;> rw [ih]; rotate_left; · simp; ring
    · ring
    have : |a * b| ≤ 1073741824 * 1073741824 := abs_mul a b ▸ mul_le_mul (abs_le.2 h.1) (abs_le.2 h.2) (abs_nonneg _) (by simp)
    have := abs_le.1 this; simp only [Int64.le_iff_toInt_le] at k; replace k : -0x4000000000000000 ≤ s.toInt ∧ s.toInt ≤ 0x4000000000000000 := k
    rw [Int64.toInt_add, Int64.toInt_mul, Int64.toInt_ofInt_of_le (by omega) (by omega), Int64.toInt_ofInt_of_le (by omega) (by omega),
      Int.bmod_eq_of_le (n := a * b) (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]; ring
def dotStored (n : ℕ) (x w : ℕ → ℤ) : ℤ := dotFrom x w n 0 0
@[csimp] theorem dot_stored : @dot = @dotStored := by funext n x w; simp [dot, dotStored, dotFrom_eq]
theorem signed (a b : ℤ) : a * b = if (a < 0) = (b < 0) then ((a.natAbs * b.natAbs : ℕ) : ℤ) else -(a.natAbs * b.natAbs : ℕ) := by
  push_cast; rcases lt_or_ge a 0 with h | h <;> rcases lt_or_ge b 0 with k | k <;> simp [h, k, not_lt.2, abs_of_neg, abs_of_nonneg]
/-- A guess of the exponent of a power of two, by its rest modulo 67. -/
@[noinline] def guesses : Array (ℕ × ℕ) := .ofFn (n := 67) fun r => let k := (List.range 63).findIdx (2 ^ · % 67 = r); (k, 2 ^ k)
/-- The exponent of a power of two, or else 400. -/
@[inline] def exponent (d : ℕ) : ℕ := let g := guesses.getD (d.toUInt64 % 67).toNat (0, 1); if d = g.2 then g.1 else let k := d.log2; if d = 2 ^ k then k else 400
theorem exponent_ok {d} (h : exponent d < 400) : d = 2 ^ exponent d := by
  have this (r : ℕ) : (guesses.getD r (0, 1)).2 = 2 ^ (guesses.getD r (0, 1)).1 := by unfold guesses Array.getD; split <;> simp
  unfold exponent at *; dsimp only at *; split_ifs at h ⊢ with a b; exacts [a.trans (this _), b, absurd h (lt_irrefl _)]
/-- Products whose denominator is 2 ^ k go to two counts for each k / 8, by their sign; others are added as fractions. -/
def dotQFrom (x w : ℕ → ℚ) : ℕ → Array ℕ → ℚ → Array ℕ × ℚ
  | 0, B, r => (B, r)
  | n + 1, B, r => let a := x n; let b := w n; let k := exponent a.den + exponent b.den
    if k < 400 then dotQFrom x w n (B.modify (2 * (k / 8) + if (a.num < 0) = (b.num < 0) then 0 else 1) (· + a.num.natAbs * b.num.natAbs * (128 >>> (k % 8)))) r
    else dotQFrom x w n B (r + a * b)
def counted (B : Array ℕ) (j : ℕ) : ℚ := (B.getD (2 * j) 0 - B.getD (2 * j + 1) 0) / 2 ^ (8 * j + 7)
theorem dotQFrom_eq (x w n) (B : Array ℕ) (r) (s : B.size = 104) : ∑ j ∈ range 52, counted (dotQFrom x w n B r).1 j + (dotQFrom x w n B r).2 = ∑ j ∈ range 52, counted B j + r + ∑ i ∈ range n, x i * w i := by
  induction n generalizing B r with
  | zero => simp [dotQFrom]
  | succ n ih =>
    rw [dotQFrom, sum_range_succ _ n]; generalize x n = a, w n = b
    split; swap; · rw [ih _ _ s]; ring
    rename_i h; have u := exponent_ok (d := a.den) (by omega); have v := exponent_ok (d := b.den) (by omega); generalize exponent a.den = i, exponent b.den = j at *
    have e : a * b = ((a.num * b.num : ℤ) : ℚ) * 2 ^ (7 - (i + j) % 8) / 2 ^ (8 * ((i + j) / 8) + 7) := by
      rw [show 8 * ((i + j) / 8) + 7 = i + j + (7 - (i + j) % 8) by omega, pow_add, mul_div_mul_right _ _ (by positivity), pow_add]; push_cast
      rw [← div_mul_div_comm, show (2 : ℚ) ^ i = a.den by rw [u]; simp, show (2 : ℚ) ^ j = b.den by rw [v]; simp, Rat.num_div_den, Rat.num_div_den]
    have c (z m : ℕ) (two : z < 2) (q) (l : q < 52) : ∑ y ∈ range 52, counted (B.modify (2 * q + z) (· + m)) y = ∑ y ∈ range 52, counted B y + (if z = 0 then m else -m : ℚ) / 2 ^ (8 * q + 7) := by
      have g (y) (l : y < 104) : (B.modify (2 * q + z) (· + m)).getD y 0 = B.getD y 0 + if y = 2 * q + z then m else 0 := by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getElem?_eq_getElem (s ▸ l), eq_comm (a := y)]; split <;> rfl
      rw [← sub_eq_iff_eq_add', ← sum_sub_distrib, sum_eq_single_of_mem q (mem_range.2 l) fun y o d => by
        have := mem_range.1 o; rw [counted, g _ (by omega), g _ (by omega), if_neg (by omega), if_neg (by omega)]; exact sub_self _]
      rw [counted, counted, g _ (by omega), g _ (by omega)]; interval_cases z <;> simp <;> ring
    rw [ih _ _ (by simpa), c _ _ (by split <;> omega) _ (by omega), e, signed, (show ∀ y < 8, 128 >>> y = 2 ^ (7 - y) by decide) _ (by omega)]; generalize a.num.natAbs * b.num.natAbs = m
    split <;> simp <;> ring
def gather (B : Array ℕ) : (left j last : ℕ) → ℤ → ℚ
  | 0, _, last, z => mkRat z (1 <<< (8 * last + 7))
  | n + 1, j, last, z => let p := B.getD (2 * j) 0; let q := B.getD (2 * j + 1) 0; if p = q then gather B n (j + 1) last z else gather B n (j + 1) j (z <<< (8 * (j - last)) + (p - q))
theorem gather_eq (B n j last z) (h : last ≤ j) : gather B n j last z = z / 2 ^ (8 * last + 7) + ∑ i ∈ range n, counted B (j + i) := by
  induction n generalizing j last z with
  | zero => simp [gather, Rat.mkRat_eq_div, Nat.one_shiftLeft]
  | succ n ih =>
    rw [gather, sum_range_succ', add_zero, counted]; simp only [← add_assoc, add_right_comm j _ 1]; split
    · rw [ih _ _ _ (by omega), ‹B.getD _ _ = _›]; simp
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [ih _ _ _ (by omega), Int.shiftLeft_eq, Nat.add_sub_cancel_left, show 8 * (last + d) + 7 = 8 * last + 7 + 8 * d by ring, pow_add _ _ (8 * d)]; push_cast; field_simp; ring
def dotQStored (n : ℕ) (x w : ℕ → ℚ) : ℚ := let (B, r) := dotQFrom x w n (.replicate 104 0) 0; let s := gather B 52 0 0 0; if r.num = 0 then s else s + r
@[csimp] theorem dotQ_stored : @dotQ = @dotQStored := by
  funext n x w; have := dotQFrom_eq x w n (.replicate 104 0) 0 (by simp)
  rw [sum_eq_zero (f := counted (.replicate 104 0)) fun j _ => by simp [counted, Array.getElem?_replicate]; split_ifs <;> simp] at this
  simp only [dotQStored, gather_eq _ _ _ _ _ le_rfl, Rat.num_eq_zero]; rw [dotQ]; split <;> simp_all

/-! **The matrix and the cube of a function.** These are the $n \times m$ matrix with entries $f(i, j)$ and the $n \times m \times k$ cube with entries $f(i, j, l)$. -/
def mat (n m : ℕ) (f : ℕ → ℕ → α) : Mat α := vec n fun i => vec m (f i)
def cube (n m k : ℕ) (f : ℕ → ℕ → ℕ → α) : Cube α :=
  vec n fun i => mat m k (f i)

/-! **Entries.** -/
@[simp] theorem mat_get (n m) (f : ℕ → ℕ → α) (i) : (mat n m f i).get = f i := rfl
@[simp] theorem cube_get (n m k) (f : ℕ → ℕ → ℕ → α) (i j) : (cube n m k f i j).get = f i j := rfl

end KL.Eval
